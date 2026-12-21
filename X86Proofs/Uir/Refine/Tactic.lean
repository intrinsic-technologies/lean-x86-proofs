import X86Proofs.Uir.Refine.Eval
import X86Proofs.Native.UirRun
import X86Proofs.Uir.Refine.Layout
import X86Proofs.Uir.Refine.Align
import X86Proofs.VM.Refine.Tactic

/-!
# `uir_refine`: a block of a UIR program against a lifted function

`uir_refine` (and `x86_refine`, which it is on such a goal) proves `L.BlockSimulation img label` for
a layout `L` of a `Uir.Program` under `Uir.dialect` (`Uir/Refine/Layout.lean` says how such a
layout is written). It is `x86_refine` (`VM/Refine/Tactic.lean`) with six parts of its own, each
registered with it in an `initialize` block (`VM.Tactic.uirRunners`, `Refine.Tactic.loadReaders`,
`branchClosers`, `valueClosers`, `fieldClosers`, `VM.Tactic.summaryRunners`), so that
`x86_refine` and its engines are otherwise as they were. The closers act only on the goals of a
UIR run (`Active`, which `uirStep` puts in context).

1. **The UIR block** (`uirStep`, registered for `Uir.dialect` in `VM.Tactic.uirRunners`): the
   layout's arguments and memory at the label are read, and the block is run by the evaluator
   (`UirEval.runBlock`, `Uir/Refine/Eval.lean`): pure expressions with `bind`, `ite`, tuples,
   arrays, `rep` and `tab` of literal counts unrolled, `load` and `store` through references on
   the literal memory. Its side conditions (where the UIR would trap) are proved from the atoms'
   facts in context (`sideDischarge`: `omega`, then `bv_omega`); one that is not proved is an
   error that names it. The block's branches are split (`hu`, as propositions: `a < b`, `a = b`).
2. **Loads from arrays of a run-time length** (`listLoad?`, registered in
   `Refine.Tactic.loadReaders`): a load from a store that holds `Uir.ListAt m a w xs` (the atom
   `Atom.list a w xs`) at `a + e`: element `e / (w / 8)` (`xs.getD i 0`), or for bytes and a wider
   load their little-endian word (`leWord`), which is what the evaluator makes of
   `ofBytes false k (slice …)` (and `bswapSpec` of it of `ofBytes true k`).
3. **The branches of the function** that `x86_refine` does not rule out from the UIR's condition
   `hu` by `refine_arith` are tried by `bv_omega` (`branchCloser`, registered in
   `Refine.Tactic.branchClosers`); a condition that holds a conditional value (`select`, `ite`) is
   split one level first, each side by `bv_omega`; and where `omega` does not get past the
   numbers' wrap-around, the remainders the facts bound are dropped first (`bv_omega_bounded`).
4. **The atoms' values** are aligned by value (`Uir/Refine/Align.lean`, registered in
   `Refine.Tactic.valueClosers`): a source-level UIR's value and the compiled one are the same
   sums and exclusive ors grouped and ordered differently, and rotations written the other way.
5. **A list of words after stores into it** (`listFieldCloser`, registered in
   `Refine.Tactic.fieldClosers`): a target's `Atom.list a w (xs.set k v)` (the UIR stored at a run-time
   index) read along the function's stores, from the last: a store at element `k` of its width
   (`Uir.ListAt.memStore_set`, two sets exchanged where the machine stored them in the other order),
   a store apart from the list; the stored words' equations left where they do not close. A list
   written otherwise at the same address (a callee's post, `List.replicate (16#64).toNat
   (rsi.setWidth 8)` against the UIR's fill): the two lists equal by their parts
   (`listFieldEqCloser`).
6. **A callee's summary block** (registered in `VM.Tactic.summaryRunners`): at a call through a
   frame contract (`closeFramedCall`), the UIR callee's block run by the evaluator, so that a call
   by specification (`Op.spec`) has its specification's output on the caller's memory.

Everything else is `x86_refine`'s: the relation unpacked, the function run by its step equations,
its guards, the targets' parameters matched (`closeRel`: the evaluator's values are in the form a
layout is written in, so they match element by element), their atoms and frames closed.

## Calls

**By specification**: the callee's label is the block
`Op.spec f`, and its contract a frame contract whose core is in atoms (`AtomCore`), proved once per
callee. `closeFramedCall` runs the block by the evaluator (6., above) on the caller's memory, at
the caller's references, so caller and callee need not number anything alike; the atom core's
context is solved from the caller's atoms, its post's atoms close the continuation's.

**Through the callee's layout** (`Layout.calls_spec`): the memory is a literal list of objects and
references are literal, so a UIR `call`'s location is the callee's layout's (`Layout.Rel`:
`u.store = Lc.store label p`) only if caller and callee number the objects alike: the callee's objects are the first of the caller's, in the callee's order, and
the callee's layout takes the rest as a parameter (`store p := ⟨some o₀ :: p.rest⟩`). A callee
that takes only words is called from any memory (`store p := p.mem`). What it costs: one callee
cannot be called on two different objects of one caller without two layouts of it (one per
numbering): call it by its specification instead.

The caller's other objects, through the callee: the callee's layout takes them as a parameter
(`store p := ⟨some o₀ :: p.rest⟩`) and gives them back unchanged, its context the caller's list
(`Ctx := List (Option Val)`) and `.fact (p.rest = c)` at each of its labels and in `done`; the
caller's continuation states its own (`.fact (p.rest = [some (.bytes p.bs)])`). A `.fact` that is
an equation of a parameter is substituted when the relation is unpacked (`Refine.Tactic.substFacts`),
so the continuation's store is the literal list a target's is matched against.
-/

namespace X86Proofs.UirRefine

open Lean Meta Elab Tactic
open X86Proofs X86Proofs.CFG X86Proofs.Refine
open X86Proofs.Refine.Tactic (Shared SimpArgs hypsWithHead cached proveArith runOn)

/-- Close `g` with the tactic `tac`, or restore the state: with no error recovery (a tactic that
fails must not leave the goal admitted), the messages of a failed attempt dropped, and a proof
that holds `sorry` refused. -/
def closeBy (g : MVarId) (tac : TacticM Unit) : MetaM Bool := do
  let s ← saveState
  let msgs ← Core.getMessageLog
  let failed : MetaM Bool := do
    s.restore
    Core.setMessageLog msgs
    return false
  try
    let gs ← (Term.withoutErrToSorry (Tactic.run g (Tactic.withoutRecover tac))).run'
    unless gs.isEmpty do return ← failed
    if (← instantiateMVars (mkMVar g)).hasSorry then return ← failed
    return true
  catch _ => failed

/-- `g` with the hypotheses that are not arithmetic cleared: the facts about memory (a region, a
frame, a field, a read-only section, the code's placement, words: `omega` reads none of them), and
the arithmetic ones that are large, or hold a load or a store and are not small (`lossy`: these
`omega` could use).
`omega` and `bv_omega` read every hypothesis (`bv_omega` rewrites each one first), and a block's
context holds its memory's facts over the block's values; what they decide from is the layout's
facts and the branch's conditions. -/
def arithOnly (g : MVarId) : MetaM (MVarId × Bool) := g.withContext do
  let memory (e : Expr) : Bool :=
    e.isConstOf ``Refine.Readable || e.isConstOf ``Refine.Writable ||
    e.isConstOf ``Refine.RamWriteFrame || e.isConstOf ``Refine.Field.holds ||
    e.isConstOf ``X86Proofs.ReadOnlyAt || e.isConstOf ``X86Proofs.VM.FuncCode.Placed ||
    e.isConstOf ``Refine.WordsAt
  let stored (e : Expr) : Bool :=
    e.isConstOf ``X86Proofs.memLoad || e.isConstOf ``X86Proofs.memStore
  let mut drop : Array FVarId := #[]
  let mut lossy := false
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if memory t.getAppFn then
      drop := drop.push d.fvarId
      continue
    unless ← isProp t do continue
    if t.approxDepth > 48 || ((t.find? stored).isSome && t.approxDepth > 12) then
      drop := drop.push d.fvarId
      lossy := true
  return (← g.tryClearMany drop, lossy)

/-- Close `g` by `tac` (`omega`, `bv_omega`) on its arithmetic hypotheses (`arithOnly`); where that
fails and a hypothesis it could have used was cleared, on all of them. -/
def closeArithBy (g : MVarId) (tac : TacticM Unit) : MetaM Bool := do
  let s ← saveState
  let (g', lossy) ← try arithOnly g catch _ => pure (g, true)
  if g' == g then return ← closeBy g tac
  if ← closeBy g' tac then
    if !(← instantiateMVars (mkMVar g)).hasExprMVar then return true
  s.restore
  if lossy then closeBy g tac else return false

/-- The number of elements of a closed list (a table, `RC`), its cells' heads by evaluation. -/
def closedLength? (l : Expr) : MetaM (Option Nat) := Refine.Tactic.closedListLength? l

/-- `g` with the facts `L.length = n` for the closed lists `L` whose lengths its target holds (a
table's bound, `i.toNat < RC.length`), by evaluation: `omega` takes `RC.length` for an unknown. -/
def withClosedLengths (g : MVarId) : MetaM MVarId := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let mut lens : Array Expr := #[]
  let mut todo := #[ty]
  let mut seen : Std.HashSet Expr := {}
  while !todo.isEmpty do
    let e := todo.back!
    todo := todo.pop
    if seen.contains e then continue
    seen := seen.insert e
    if e.isAppOfArity ``List.length 2 && !e.appArg!.hasFVar && !e.appArg!.hasMVar then
      lens := lens.push e
      continue
    match e with
    | .app f a => todo := (todo.push f).push a
    | .mdata _ b => todo := todo.push b
    | _ => pure ()
  let mut g := g
  for e in lens do
    let some n ← closedLength? e.appArg! | continue
    let ty ← mkEq e (mkNatLit n)
    let h ← mkExpectedTypeHint (← mkEqRefl (mkNatLit n)) ty
    let (_, g') ← (← g.assert `hlen ty h).intro1P
    g := g'
  return g

/-- A proof of `p` from the context: an assumption, `omega`, else `bv_omega`; the lengths of
lists the block updated (`List.set`, `++`: an element stored, arrays joined) read first, and those
of closed lists (tables) given by evaluation (`withClosedLengths`). -/
def sideDischarge (p : Expr) : MetaM (Option Expr) := do
  let g ← mkFreshExprSyntheticOpaqueMVar p
  let gl ← withClosedLengths g.mvarId!
  if ← Refine.Rust.timed "uir: side condition" (closeArithBy gl
      (do evalTactic (← `(tactic| first | assumption | omega | (simp only [List.length_set, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_replicate, X86Proofs.Uir.window_length_eq]; first | omega | bv_omega) | bv_omega)))) then
    return some (← instantiateMVars g)
  return none

/-- The block of `lhs = program.runBlock Uir.dialect ⟨label, args, mem⟩` run: its transfer, the
proof of `lhs = transfer`, the counts. With the native engine (`x86_refine.engine "native"`) by the
native evaluator (`Native.uirRun?`, the native tactic `uir_run`); else, and where
that one fails (its message in `X86TAC_DEBUG`'s log), by `UirEval.runBlock`, which also reports
what is the UIR's own fault (a trap, a side condition that is not proved). -/
def runBlock (lhs : Expr) : MetaM (Expr × Expr × UirEval.Stats) := do
  if (← Refine.Rust.enabled) && (← Refine.Rust.native) then
    if let some r ← Native.uirRun? lhs sideDischarge then
      Refine.Rust.debug "  uir: evaluated natively"
      -- `X86TAC_UIR_PARITY`: the Lean evaluator run too, and the two transfers compared (they
      -- are to be the same term), the answer in `X86TAC_DEBUG`'s log
      if (← IO.getEnv "X86TAC_UIR_PARITY").isSome then
        let (t', _, stats') ← UirEval.runBlock lhs sideDischarge
        let (a, b) := (ShareCommon.shareCommon' (r.1, t') : Expr × Expr)
        Refine.Rust.debug s!"  uir: parity with Lean's evaluator: {if a == b then "the same transfer" else "DIFFERENT transfers"}; lemma applications {r.2.2.steps} native, {stats'.steps} Lean"
      return r
    Refine.Rust.debug "  uir: the native evaluator failed; Lean's evaluator runs"
  UirEval.runBlock lhs sideDischarge

/-- The first `Program.runBlock` application in `e`. -/
def findRunBlock? (e : Expr) : Option Expr :=
  e.find? fun s => s.isAppOfArity ``Program.runBlock 9 && !s.hasLooseBVars

/-- `uir_run`: rewrite the goal's `program.runBlock Uir.dialect ⟨label, args, mem⟩` to the transfer
its block makes (`UirEval.runBlock`), the side conditions from the context (`sideDischarge`). A goal
`program.runBlock … = ?t` is closed, `?t` the transfer. -/
elab "uir_run" : tactic => withMainContext do
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  let some lhs := findRunBlock? target | throwError "uir_run: no `Program.runBlock`"
  let t0 ← IO.monoMsNow
  let (t, proof, stats) ← runBlock lhs
  let t1 ← IO.monoMsNow
  trace[uir_eval] "{stats.steps} lemma applications, {stats.sides} side conditions, {t1 - t0} ms"
  if let some (_, l, r) := target.eq? then
    if l == lhs && r.isMVar then
      r.mvarId!.assign t
      g.assign proof
      replaceMainGoal []
      return
  let r ← g.rewrite target proof
  let g' ← g.replaceTargetEq r.eNew r.eqProof
  -- an equation whose sides are now the same is closed
  let closed ← try withReducible g'.refl; pure true catch _ => pure false
  replaceMainGoal (if closed then [] else [g'])

/-! ### Step 2: the UIR block -/

/-- Step 2 of `x86_refine` for `Uir.dialect`: the layout read at the label, the block run by the
evaluator, its branches split with their conditions `hu` as propositions, and each transfer as
what the function must do. -/
def uirStep (ls : SimpArgs) : TacticM Unit := do
  -- the run is marked as a UIR run, for the closers of `Uir/Refine/Align.lean` and `branchCloser`
  Align.shared.modify fun st => { shapes := st.shapes }
  let g ← getMainGoal
  let g ← g.assert `huir (mkConst ``Active) (mkConst ``Active.intro)
  let (_, g) ← g.intro1P
  replaceMainGoal [g]
  Refine.Rust.timed "uir: layout read" (evalTactic (← `(tactic| simp only [refine_layout, $ls,*])))
  withMainContext do
    let g ← getMainGoal
    let ty := (← instantiateMVars (← g.getType)).consumeMData
    unless ty.isAppOf ``X86Proofs.VM.Layout.MatchedBy && ty.isApp do
      throwError "uir_refine: not a `Layout.MatchedBy` goal"
    let lhs := ty.appArg!
    let t0 ← IO.monoMsNow
    let (t, proof, stats) ← Refine.Rust.timed "uir: block evaluated" (runBlock lhs)
    Refine.Rust.debug s!"  uir: evaluated in {(← IO.monoMsNow) - t0} ms: {stats.steps} lemma applications, {stats.sides} side conditions"
    trace[uir_eval] "{stats.steps} lemma applications, {stats.sides} side conditions, {(← IO.monoMsNow) - t0} ms"
    let f := ty.appFn!
    let g' ← Refine.Rust.timed "uir: goal replaced"
      (do g.replaceTargetEq (mkApp f t) (← mkCongrArg f proof))
    replaceMainGoal [g']
  Refine.Rust.timed "uir: matches_ite"
    (do setGoals (← (← getGoals).flatMapM fun g => VM.Tactic.splitTransfer g))
  let hasHu (g : MVarId) : TacticM Bool := g.withContext do
    return ((← getLCtx).findFromUserName? `hu).isSome
  if ← (← getGoals).anyM hasHu then
    Refine.Rust.timed "uir: hu simp" (evalTactic (← `(tactic| (
      all_goals try simp only [BitVec.ult_iff_lt, BitVec.ule_iff_le, beq_iff_eq, bne_iff_ne,
        Bool.not_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, ne_eq, BitVec.not_lt,
        BitVec.not_le, Bool.true_eq_false, Bool.false_eq_true, not_true_eq_false,
        not_false_eq_true] at $(mkIdent `hu):ident))))
  let mut gs := []
  for g in ← getGoals do
    match ← VM.Tactic.matchTransfer g with
    | some (some g') => gs := gs ++ [g']
    | some none => pure ()
    | none =>
      gs := gs ++ (← runOn g (evalTactic (← `(tactic| first
        | exact X86Proofs.VM.Layout.matches_stuck
        | simp only [X86Proofs.VM.Layout.matches_jump, X86Proofs.VM.Layout.matches_call,
            X86Proofs.VM.Layout.matches_returned]))))
  setGoals gs

initialize VM.Tactic.uirRunners.modify (·.insert ``X86Proofs.Uir.dialect uirStep)

/-- A callee's summary block, at a call through its frame contract (`closeFramedCall`): run by the
evaluator, so that a call by specification (`Op.spec`) has its specification's output on the
caller's literal memory. -/
initialize VM.Tactic.summaryRunners.modify (·.insert ``X86Proofs.Uir.dialect fun lhs => do
  let (t, p, _) ← runBlock lhs
  return (t, p))

/-! ### `omega` past the remainders of bit-vector arithmetic -/

/-- A difference of numbers below `m`, as `bitvec_to_nat` writes a bit vector's: `y ≤ x` makes it
the difference. -/
theorem add_sub_mod_of_le {x y m : Nat} (h : y ≤ x) (hx : x < m) : (x + (m - y)) % m = x - y := by
  rw [show x + (m - y) = (x - y) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- The remainders by `2 ^ k` in the goal and its hypotheses, the smallest first. -/
def powerMods (g : MVarId) : MetaM (Array (Expr × Expr)) := g.withContext do
  let mut out : Array (Expr × Expr) := #[]
  let mut todo := #[← instantiateMVars (← g.getType)]
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      if ← isProp d.type then todo := todo.push (← instantiateMVars d.type)
  let mut seen : Std.HashSet Expr := {}
  while !todo.isEmpty do
    let e := todo.back!
    todo := todo.pop
    if seen.contains e then continue
    seen := seen.insert e
    if e.isAppOfArity ``HMod.hMod 6 && (e.getArg! 0).isConstOf ``Nat then
      if let some m := (e.getArg! 5).rawNatLit? <|> (e.getArg! 5).nat? then
        if m != 0 && m &&& (m - 1) == 0 && !(e.getArg! 4).hasLooseBVars then
          out := out.push (e.getArg! 4, e.getArg! 5)
    match e with
    | .app f a => todo := (todo.push f).push a
    | .forallE _ d b _ => todo := (todo.push d).push b
    | .mdata _ b => todo := todo.push b
    | _ => pure ()
  return out.qsort fun a b => a.1.approxDepth < b.1.approxDepth

/-- `bv_omega` where `omega` alone does not finish for the wrap-around of the numbers
(`bitvec_to_nat`'s `(x + y) % 2 ^ 64`, whose quotients have coefficients near `2 ^ 64`, which
`omega` does not eliminate exactly): each remainder by `2 ^ k` whose operand the facts bound below
`2 ^ k` dropped (`Nat.mod_eq_of_lt`), and a subtraction `(x + (2 ^ k - y)) % 2 ^ k` with `y ≤ x`
read as `x - y` (`add_sub_mod_of_le`), each fact by `omega`; then `omega`. -/
def boundedModOmega : TacticM Unit := do
  evalTactic (← `(tactic| try simp only [bitvec_to_nat, Nat.reduceMod, Nat.reducePow,
    Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at *))
  for _ in [0:16] do
    let mods ← powerMods (← getMainGoal)
    let mut progressed := false
    for (t, m) in mods do
      let tS ← Term.exprToSyntax t
      let mS ← Term.exprToSyntax m
      let s ← saveState
      -- each attempt with no error recovery: a failed `omega` must not leave the fact `sorry`
      let attempt (tac : TacticM Unit) : TacticM Bool := do
        try
          Term.withoutErrToSorry (Tactic.withoutRecover tac)
          return true
        catch _ =>
          s.restore
          return false
      if ← attempt (do
          evalTactic (← `(tactic| have hmod : $tS < $mS := by omega))
          evalTactic (← `(tactic| simp only [Nat.mod_eq_of_lt hmod] at *))) then
        progressed := true
        break
      -- `x + (m - y)`
      if t.isAppOfArity ``HAdd.hAdd 6 && (t.getArg! 5).isAppOfArity ``HSub.hSub 6 &&
          (t.getArg! 5).getArg! 4 == m then
        let xS ← Term.exprToSyntax (t.getArg! 4)
        let yS ← Term.exprToSyntax ((t.getArg! 5).getArg! 5)
        if ← attempt (do
            evalTactic (← `(tactic| have hmod : $yS ≤ $xS ∧ $xS < $mS := by omega))
            evalTactic (← `(tactic|
              simp only [X86Proofs.UirRefine.add_sub_mod_of_le hmod.1 hmod.2] at *))) then
          progressed := true
          break
    unless progressed do break
  Term.withoutErrToSorry (Tactic.withoutRecover (evalTactic (← `(tactic| omega))))

/-- The main goal with only the hypotheses that share an atom with its target or with the branch's
conditions (`hc`, the UIR's `hu`), transitively (as `Refine.Tactic.focusedOmega` chooses them):
`boundedModOmega`'s `simp … at *` and its `omega` calls are on these alone. -/
def focusArith : TacticM Unit := do
  let g ← getMainGoal
  let g ← g.withContext do
    let mut atoms : Std.HashSet Expr := {}
    for a in ← Refine.Tactic.arithAtoms (← instantiateMVars (← g.getType)) do
      atoms := atoms.insert a
    let mut facts : Array (FVarId × Array Expr) := #[]
    let mut props : Array FVarId := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      unless ← isProp t do continue
      props := props.push d.fvarId
      let as ← Refine.Tactic.arithAtoms t
      if d.userName == `hc || d.userName == `hu then
        for a in as do atoms := atoms.insert a
      if (Refine.Tactic.arithArgs? t).isSome then facts := facts.push (d.fvarId, as)
    let mut keep : Std.HashSet FVarId := {}
    let mut changed := true
    while changed do
      changed := false
      for (f, as) in facts do
        if keep.contains f || !as.any atoms.contains then continue
        keep := keep.insert f
        changed := true
        for a in as do atoms := atoms.insert a
    g.tryClearMany (props.filter (!keep.contains ·))
  replaceMainGoal [g]

/-- Whether `e` holds a subtraction or a product of bit vectors: a number `bitvec_to_nat` writes
with a wrap-around `omega` may not get past. -/
def wrapsAround (e : Expr) : Bool :=
  (e.find? fun x => (x.isAppOfArity ``HSub.hSub 6 || x.isAppOfArity ``HMul.hMul 6) &&
    (x.getArg! 0).isAppOfArity ``BitVec 1).isSome

/-- `bv_omega_bounded`: `bv_omega`, with the remainders of the numbers' wrap-around dropped where
the facts bound them (`boundedModOmega`). -/
elab "bv_omega_bounded" : tactic => boundedModOmega

/-- A branch of the function that `refine_arith` does not rule out, in a UIR run: `bv_omega`, from
the branch's condition `hc`, the UIR's `hu` and the atoms' facts (a pointer compared with an end
pointer against the UIR's comparison of an index with a length). -/
def branchCloser (_S : Shared) (g : MVarId) : TacticM Bool := g.withContext do
  let active ← (← getLCtx).anyM fun d => return d.type.isConstOf ``Active
  unless active do return false
  if ← Refine.Rust.timed "uir: branch by bv_omega"
      (closeArithBy g (do evalTactic (← `(tactic| bv_omega)))) then
    return true
  -- a condition that is a conditional value (a UIR `select`, `ite`): split, one level, and each
  -- side by `bv_omega`
  for h in [`hu, `hc] do
    let some d := (← getLCtx).findFromUserName? h | continue
    let t ← instantiateMVars d.type
    unless (t.find? fun e => e.isAppOfArity ``ite 5).isSome do continue
    let hI := mkIdent h
    if ← Refine.Rust.timed "uir: branch by a split and bv_omega"
        (closeArithBy g (do evalTactic (← `(tactic| (split at $hI:ident <;> bv_omega))))) then
      return true
  -- numbers that `omega` does not take past their wrap-around (`len - 72 * (i + 1)` against
  -- `72 * (i + 1) < len`, a multiple of 72): the remainders the facts bound dropped first, on the
  -- facts about the conditions' atoms; only where a condition subtracts or multiplies
  let conds ← [`hc, `hu].filterMapM fun h => do
    let some d := (← getLCtx).findFromUserName? h | return none
    return some (← instantiateMVars d.type)
  unless conds.any wrapsAround do return false
  Refine.Rust.timed "uir: branch by bounded remainders and omega"
    (closeArithBy g (do focusArith; boundedModOmega))

initialize Refine.Tactic.branchClosers.modify (·.push branchCloser)

/-- A target's fact, in a UIR run, about the number of an arithmetic result (`72 * ((i + 1).toNat +
1) ≤ len`, where `refine_arith`'s `omega` does not get past the wrap-around): `refine_arith`, else
`bv_omega_bounded` on the facts about its atoms; `none` (the next closers) for anything else, an
equation of values among them. -/
def wrapFactCloser (S : Shared) (g : MVarId) : TacticM (Option Bool) := g.withContext do
  let active ← (← getLCtx).anyM fun d => return d.type.isConstOf ``Active
  unless active do return none
  let ty ← instantiateMVars (← g.getType)
  if let some (α, _, _) := ty.eq? then
    if α.isAppOfArity ``BitVec 1 then return none
  let wraps := (ty.find? fun e =>
    e.isAppOfArity ``BitVec.toNat 2 && (e.appArg!.isAppOfArity ``HAdd.hAdd 6 ||
      e.appArg!.isAppOfArity ``HSub.hSub 6 || e.appArg!.isAppOfArity ``HMul.hMul 6)).isSome
  unless wraps do return none
  -- `refine_arith` first (what the closers after this one would try), the remainders only where
  -- it does not close the fact
  if ← Refine.Tactic.closeArith S g then return some true
  if ← Refine.Rust.timed "uir: fact by bounded remainders and omega"
      (closeArithBy g (do focusArith; boundedModOmega)) then
    return some true
  Refine.Rust.debug s!"  uir: a fact not closed by bounded remainders: {← ppExpr ty}"
  return none

initialize Refine.Tactic.valueClosers.modify (·.push wrapFactCloser)

/-- A target's fact, in a UIR run, about the length of a fill (`(List.replicate n x).length`: a list
the UIR's `memset` stored, its length the place's, which the layout states a fact over): the length
read (`List.length_replicate`), then `refine_arith`. Only in a UIR run: the normal form of
`x86_refine` and of the memory tactics does not read it. `none` for any other goal. -/
def fillLengthCloser (S : Shared) (g : MVarId) : TacticM (Option Bool) := g.withContext do
  let active ← (← getLCtx).anyM fun d => return d.type.isConstOf ``Active
  unless active do return none
  let ty ← instantiateMVars (← g.getType)
  let fill := ty.find? fun e =>
    e.isAppOfArity ``List.length 2 && e.appArg!.isAppOfArity ``List.replicate 3
  if fill.isNone then return none
  let s ← saveState
  match ← Refine.Tactic.tryRun g (evalTactic (← `(tactic| simp only [List.length_replicate]))) with
  | some [] => return some true
  | some [g'] =>
    if ← Refine.Tactic.closeArith S g' then return some true
    s.restore
    return none
  | _ =>
    s.restore
    return none

initialize Refine.Tactic.valueClosers.modify (·.push fillLengthCloser)

/-! ### Loads from a list of words -/

/-- The summands of a 64-bit sum `a + b + c`, from the left. -/
partial def summands (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  if e.isAppOfArity ``HAdd.hAdd 6 then
    (summands e.appFn!.appArg! acc).push e.appArg!
  else acc.push e

def natTy : Expr := mkConst ``Nat
def mkNatAdd' (a b : Expr) : Expr := UirEval.mkNatAdd a b
def bv64 : Expr := mkApp (mkConst ``BitVec) (mkNatLit 64)

/-- `p` with the auxiliary theorems the `omega` tactic hides its proofs in (`_proof_N`, added to
the environment) replaced by their values: a proof that is recorded (`cached`) outlives a
`restore` of the state, which removes them, and must not name them. -/
def inlineAux (p : Expr) : MetaM Expr := do
  let env ← getEnv
  let mut vals : Std.HashMap Name Expr := {}
  for c in p.getUsedConstants do
    unless (c.toString.splitOn "._proof_").length > 1 do continue
    if let some (.thmInfo t) := env.find? c then
      if t.levelParams.isEmpty then vals := vals.insert c t.value
  if vals.isEmpty then return p
  return p.replace fun e => match e with
    | .const n _ => vals[n]?
    | _ => none

/-- A proof of `p` by `bv_omega` (an address equation, a bound), recorded. -/
def proveBv (S : Shared) (p : Expr) : MetaM (Option Expr) :=
  cached S p do
    let g ← mkFreshExprSyntheticOpaqueMVar p
    let gl ← withClosedLengths g.mvarId!
    if ← Refine.Rust.timed "uir: list load: bv_omega" (closeArithBy gl
        (do evalTactic (← `(tactic| first | assumption | omega | bv_omega)))) then
      return some (← inlineAux (← instantiateMVars g))
    return none

/-- A load of `wv` bits at `b` from the store `m` that holds a list of words (`Uir.ListAt m a w xs`,
a hypothesis `(Uir.listField a w xs).holds m`), at `b = a + e₁ + … + eₙ` (`a`'s summands anywhere
among the address's), or at a literal distance from `a` of the same base (`fr.rsp - 21` of a list at
`fr.rsp - 24`, `Refine.Tactic.addrOf`):

* of the list's width: element `i`, where the offset is `w / 8 * i` (a literal multiple, a term
  `x * k`, `k * x` or `x <<< s` with index `x.toNat`, or both): `xs.getD i 0`;
* from bytes, of any width: the little-endian word of the bytes at the offset `e₁.toNat + … + lit`,
  `leWord wv xs off`.

The address's equation and the bound (`i < xs.length`, `off + wv / 8 ≤ xs.length`) are proved by
`omega` or `bv_omega` from the context, recorded. -/
def listLoad? (S : Shared) (m b w : Expr) (wv : Nat) : MetaM (Option (Expr × Expr)) := do
  if wv == 0 || wv % 8 != 0 then return none
  for d in ← hypsWithHead ``Field.holds do
    let t ← instantiateMVars d.type
    unless t.isAppOfArity ``Field.holds 2 && t.getArg! 1 == m do continue
    let F ← whnfR (t.getArg! 0)
    unless F.isAppOfArity ``X86Proofs.Uir.listField 3 do continue
    let (a, ew, xs) := (F.getArg! 0, F.getArg! 1, F.getArg! 2)
    let some ewv := UirEval.natLit? ew | continue
    if ewv == 0 || ewv % 8 != 0 then continue
    let k := ewv / 8
    -- `b = a + rest`: `a`'s summands among `b`'s, in any position (a table at a constant address
    -- is indexed as `i <<< 3 + 0x200098`), a literal by its value
    let ta := summands a
    let mut rest := summands b
    let mut found := true
    for t in ta do
      let tv ← Refine.Sep.bvLit? t
      let mut idx? : Option Nat := none
      for j in [0:rest.size] do
        if rest[j]! == t then
          idx? := some j
          break
        if let some v := tv then
          if (← Refine.Sep.bvLit? rest[j]!) == some v then
            idx? := some j
            break
      match idx? with
      | some j => rest := rest.eraseIdx! j
      | none => found := false
    -- a base less a literal (a list on the stack, at `fr.rsp - 24`, read at `fr.rsp - 21`): the
    -- offset the distance of the two literals from their common base
    unless found do
      let A ← Refine.Tactic.addrOf a
      let B ← Refine.Tactic.addrOf b
      if A.base == B.base then
        rest := #[UirEval.mkBvLit 64 (Refine.Tactic.dist B.val A.val)]
        found := true
    unless found do continue
    let mut lit := 0
    let mut syms : Array Expr := #[]
    for e in rest do
      match ← Refine.Sep.bvLit? e with
      | some n => lit := lit + n
      | none => syms := syms.push e
    let toNat (e : Expr) := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) e
    let withLit (e? : Option Expr) (n : Nat) : Expr := match e? with
      | none => mkNatLit n
      | some e => if n == 0 then e else mkNatAdd' e (mkNatLit n)
    let sumOf (es : Array Expr) : Option Expr :=
      es.foldl (fun acc e => match acc with
        | none => some e
        | some s => some (mkNatAdd' s e)) none
    let elemTy := mkApp (mkConst ``BitVec) ew
    let lenE := UirEval.mkLength elemTy xs
    let ofNat (n : Expr) := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) n
    let addr (off : Expr) : MetaM Expr := mkAppM ``HAdd.hAdd #[a, ofNat off]
    if wv == ewv then
      -- an element: its index
      unless lit % k == 0 do continue
      let mut idx? : Option Expr := none
      let mut ok := true
      for e in syms do
        let x? ← if k == 1 then pure (some e) else Refine.Tactic.scaledBy? e k
        match x? with
        | some x => idx? := some (match idx? with
            | none => toNat x
            | some s => mkNatAdd' s (toNat x))
        | none => ok := false
      unless ok do continue
      let idx := withLit idx? (lit / k)
      let hbTy ← mkEq b (← addr (← mkAppM ``HMul.hMul #[← mkAppM ``HDiv.hDiv #[ew, mkNatLit 8], idx]))
      let some hb ← proveBv S hbTy | continue
      let some hi ← proveBv S (UirEval.mkNatLt idx lenE) | continue
      let v := mkApp4 (mkConst ``List.getD [Level.zero]) elemTy xs idx (UirEval.bvZero ew)
      return some (v, mkAppN (mkConst ``X86Proofs.Uir.ListAt.load) #[m, a, b, ew, xs, idx, d.toExpr, hi, hb])
    else if ewv == 8 then
      -- bytes, a wider load
      let off := withLit (sumOf (syms.map toNat)) lit
      let kb := mkNatLit (wv / 8)
      let hbTy ← mkEq b (← addr off)
      let some hb ← proveBv S hbTy | continue
      let some hin ← proveBv S (UirEval.mkNatLe (mkNatAdd' off kb) lenE) | continue
      let hw ← mkDecideProof (← mkEq (← mkAppM ``HMul.hMul #[mkNatLit 8, kb]) w)
      let v := mkApp3 (mkConst ``X86Proofs.Uir.leWord) w xs off
      return some (v, mkAppN (mkConst ``X86Proofs.Uir.ListAt.load_bytes)
        #[m, a, b, xs, off, kb, w, d.toExpr, hw, hin, hb])
  return none

/-- `listLoad?` natively (`list_load`): the load's value
and the proof built natively on the context's `Uir.listField` hypothesis, the address's equation
from the lemmas of `Uir.ListLoad`, the bound left as an obligation, which is proved here from the
context (`proveBv`, recorded: the loads of one block share theirs); or the reason it does not
read the load. -/
def listLoadNativeCore (S : Shared) (m b w : Expr) : MetaM (Except String (Expr × Expr)) := do
  let some sess ← Refine.Tactic.memSession S | return .error "the native library is not loaded"
  let e ← mkAppM ``X86Proofs.memLoad #[m, b, w]
  let target := NativeMem.answerType e w
  match ← Native.callChecked "list_load" target sess.fvars sess.types sess.services with
  | .error msg => return .error msg
  | .ok (term, obligations) =>
    let mut r := term
    for o in obligations do
      let some h ← proveBv S o
        | return .error s!"list_load: its bound is not proved from the context:\n  {← ppExpr o}"
      r := (mkApp r h).headBeta
    unless r.isAppOfArity ``Subtype.mk 4 do return .error "list_load: not a `Subtype.mk`"
    if Native.native.check.get (← getOptions) then
      Meta.check (r.getArg! 3)
      unless ← isDefEq (← inferType (r.getArg! 3)) (← mkEq e (r.getArg! 2)) do
        throwError "native tactic `list_load`: its term proves{indentExpr (← inferType (r.getArg! 3))}"
    return .ok (r.getArg! 2, r.getArg! 3)

/-- `listLoadNativeCore` under the native engine: `none` where it does not read the load, its
reason in `X86TAC_DEBUG`'s log. -/
def listLoadNative? (S : Shared) (m b w : Expr) : MetaM (Option (Expr × Expr)) := do
  unless S.native do return none
  match ← listLoadNativeCore S m b w with
  | .ok r => return some r
  | .error msg =>
    Refine.Rust.debug s!"  native {msg}"
    return none

/-- A load from a list: natively under the native engine (`listLoadNative?`), else, and where
that does not apply, by `listLoad?`. -/
def listReader (S : Shared) (m b w : Expr) (wv : Nat) : MetaM (Option (Expr × Expr)) := do
  if let some r ← Refine.Rust.timed "uir: list load, natively" (listLoadNative? S m b w) then
    return some r
  listLoad? S m b w wv

initialize Refine.Tactic.loadReaders.modify (·.push listReader)

/-! ### A list of words after stores into it -/

/-- A proof of `p` (a list's bound, a length's) as a side condition is (`sideDischarge`: the
lengths of updated lists read first), recorded. -/
def proveLen (S : Shared) (p : Expr) : MetaM (Option Expr) :=
  cached S p do
    let some h ← sideDischarge p | return none
    return some (← inlineAux h)

/-- A target's `.list a w L` atom (`(Uir.listField a w L).holds m`) that `fieldOn` does not carry:
`L` a list the block stored into (`L₀.set k v`, the UIR's store at a run-time index) and `m` the
function's stores, read from the last: a store of the element's width at element `k`'s address
(`a + ofNat (w / 8 * k)`, by `bv_omega`), its word equal to `v` (`ListAt.memStore_set`); a store
apart from the list's bytes (`Field.memStore`); down to a memory the list is known on (`fieldOn`).
The stored words' equations are closed as values where they close and otherwise left (one per
store, not the whole field after the stores). `none` where this is not the shape. -/
partial def listFieldCloser (S : Shared) (g : MVarId) : TacticM (Option (List MVarId)) :=
    g.withContext do
  let active ← (← getLCtx).anyM fun d => return d.type.isConstOf ``Active
  unless active do return none
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  unless ty.isAppOfArity ``Field.holds 2 do return none
  let F ← whnfR (ty.getArg! 0)
  unless F.isAppOfArity ``X86Proofs.Uir.listField 3 do return none
  let (a, w, L) := (F.getArg! 0, F.getArg! 1, F.getArg! 2)
  let some wv ← (evalNat w).run | return none
  unless wv % 8 == 0 && 0 < wv && wv ≤ 128 do return none
  unless L.isAppOfArity ``List.set 4 do return none
  let s ← saveState
  match ← go a w wv L (ty.getArg! 1) with
  | some (p, gs) =>
    g.assign p
    return some gs
  | none =>
    s.restore
    return none
where
  /-- A proof of `(listField a w L).holds m` and the goals it leaves. -/
  go (a w : Expr) (wv : Nat) (L m : Expr) : TacticM (Option (Expr × List MVarId)) := do
    let F := mkApp3 (mkConst ``X86Proofs.Uir.listField) a w L
    if let some p ← Refine.Tactic.fieldOn S F m then return some (p, [])
    unless m.isAppOfArity ``X86Proofs.memStore 6 do return none
    let (M, b, n, v') := (m.getArg! 2, m.getArg! 3, m.getArg! 4, m.getArg! 5)
    let nv? ← (evalNat n).run
    -- the store at element `k` of `L = L₀.set k v`
    if L.isAppOfArity ``List.set 4 && nv? == some wv then
      let (L₀, k, v) := (L.getArg! 1, L.getArg! 2, L.getArg! 3)
      let s ← saveState
      let elem := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64)
        (← mkAppM ``HMul.hMul #[← mkAppM ``HDiv.hDiv #[w, mkNatLit 8], k])
      let lenE := UirEval.mkLength (UirEval.bitVec w) L₀
      let hits ← do
        let some hb ← proveBv S (← mkEq b (← mkAppM ``HAdd.hAdd #[a, elem])) | pure none
        let some hk ← proveLen S (UirEval.mkNatLt k lenE) | pure none
        let some hlen ← proveLen S (UirEval.mkNatLe
          (← mkAppM ``HMul.hMul #[← mkAppM ``HDiv.hDiv #[w, mkNatLit 8], lenE])
          (mkNatLit (2 ^ 64))) | pure none
        let some (p₀, gs) ← go a w wv L₀ M | pure none
        pure (some (hb, hk, hlen, p₀, gs))
      if let some (hb, hk, hlen, p₀, gs) := hits then
        -- the stored word, as a value: closed where it closes, else left
        let hv ← mkFreshExprSyntheticOpaqueMVar (← mkEq v' v)
        let left ← do
          match ← Refine.Tactic.normGoal S hv.mvarId! with
          | none => pure []
          | some g' => pure (if ← Refine.Tactic.closeValue S g' then [] else [g'])
        let hw := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
        let p := mkAppN (mkConst ``X86Proofs.Uir.ListAt.memStore_set)
          #[M, a, b, w, L₀, k, v, v', p₀, hw, hk, hb, hlen, hv]
        return some (p, gs ++ left)
      s.restore
      -- the store at the element of the set below (`(L₁.set j u).set k v`, the machine's stores in
      -- the other order): the two sets exchanged (`List.set_comm`, `j ≠ k`), then read as above
      if L₀.isAppOfArity ``List.set 4 then
        let (L₁, j, u) := (L₀.getArg! 1, L₀.getArg! 2, L₀.getArg! 3)
        let elemJ := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64)
          (← mkAppM ``HMul.hMul #[← mkAppM ``HDiv.hDiv #[w, mkNatLit 8], j])
        if (← proveBv S (← mkEq b (← mkAppM ``HAdd.hAdd #[a, elemJ]))).isSome then
          if let some hne ← proveLen S (← mkAppM ``Ne #[j, k]) then
            let elemTy := UirEval.bitVec w
            let setE (l i x : Expr) := mkApp4 (mkConst ``List.set [Level.zero]) elemTy l i x
            let L' := setE (setE L₁ k v) j u
            if let some (p', gs) ← go a w wv L' m then
              -- `L = L'`, and the field on `L` from the field on `L'`
              let heq := mkAppN (mkConst ``List.set_comm [Level.zero]) #[elemTy, u, v, j, k, L₁, hne]
              let motive ← withLocalDeclD `l (mkApp (mkConst ``List [Level.zero]) elemTy) fun l => do
                mkLambdaFVars #[l] (mkApp2 (mkConst ``Field.holds)
                  (mkApp3 (mkConst ``X86Proofs.Uir.listField) a w l) m)
              return some (← mkEqMPR (← mkCongrArg motive heq) p', gs)
          s.restore
    -- a store apart from the list's bytes
    let some regs ← Refine.Tactic.fieldReads? F | return none
    let nb ← match nv? with
      | some nv => pure (mkNatLit (nv / 8))
      | none => mkAppM ``HDiv.hDiv #[n, mkNatLit 8]
    let some hm ← Refine.Tactic.readsMissProof? S regs b nb | return none
    let some (p₀, gs) ← go a w wv L M | return none
    return some (mkAppN (mkConst ``Field.memStore) #[F, M, p₀, b, n, v', hm], gs)

initialize Refine.Tactic.fieldClosers.modify (·.push listFieldCloser)

/-! ### A list of words, as a callee's post gives it -/

/-- A proof of `a = b`, values of a type in `Type` (a list's length, an element), by
`Refine.Tactic.closeValue` (the normal form, the alignment, the arithmetic, `rfl` at default
transparency last), or `none` with the state as it was. -/
def valueEq? (S : Shared) (a b : Expr) : TacticM (Option Expr) := do
  if a == b then return some (← mkEqRefl a)
  let s ← saveState
  let g ← mkFreshExprSyntheticOpaqueMVar (← mkEq a b)
  let closed ← do
    match ← Refine.Tactic.normGoal S g.mvarId! with
    | none => pure true
    | some g' => Refine.Tactic.closeValue S g'
  if closed then return some (← instantiateMVars g)
  s.restore
  return none

/-- A proof of `L' = L`, lists of `w`-bit words, structurally: the same term; two fills
(`List.replicate`), their counts and elements; a fill of a literal count and a literal list, or two
literal lists, element by element; each part by `valueEq?`. -/
partial def listEq? (S : Shared) (w L' L : Expr) : TacticM (Option Expr) := do
  let L' ← whnfR (← instantiateMVars L')
  let L ← whnfR (← instantiateMVars L)
  if L' == L then return some (← mkEqRefl L)
  let elemTy := UirEval.bitVec w
  let replicate? (e : Expr) : Option (Expr × Expr) :=
    if e.isAppOfArity ``List.replicate 3 then some (e.getArg! 1, e.getArg! 2) else none
  -- two fills
  if let (some (n', x'), some (n, x)) := (replicate? L', replicate? L) then
    let some hn ← valueEq? S n' n | return none
    let some hx ← valueEq? S x' x | return none
    return some (← mkAppM ``congr #[← mkCongrArg (mkApp (mkConst ``List.replicate [Level.zero]) elemTy) hn, hx])
  -- a fill of a literal count, as its literal list (by evaluation)
  let expand (e : Expr) : MetaM Expr := do
    let some (n, x) := replicate? e | return e
    let some k := (← UirEval.normNat n) |> UirEval.natLit? | return e
    unless k ≤ 4096 do return e
    let lit ← mkListLit elemTy (List.replicate k x)
    unless ← isDefEq lit e do return e
    return lit
  let (L'', L₀) := (← expand L', ← expand L)
  let some xs' ← Refine.Tactic.listElems? L'' | return none
  let some xs ← Refine.Tactic.listElems? L₀ | return none
  unless xs'.size == xs.size do return none
  -- element by element, from the last
  let mut proof ← mkEqRefl (mkApp (mkConst ``List.nil [Level.zero]) elemTy)
  let mut tl' := mkApp (mkConst ``List.nil [Level.zero]) elemTy
  let mut tl := tl'
  for i in (List.range xs.size).reverse do
    let some h ← valueEq? S xs'[i]! xs[i]! | return none
    proof ← mkAppM ``congr #[← mkCongrArg (mkApp (mkConst ``List.cons [Level.zero]) elemTy) h, proof]
    tl' := mkApp3 (mkConst ``List.cons [Level.zero]) elemTy xs'[i]! tl'
    tl := mkApp3 (mkConst ``List.cons [Level.zero]) elemTy xs[i]! tl
  -- `L' = L''` and `L₀ = L` by `rfl` (the expansion), then the elements'
  mkExpectedTypeHint proof (← mkEq L' L)

/-- A target's `.list a w L` atom (`(Uir.listField a w L).holds m`) from a field of the same words at
the same address whose list is written otherwise (a callee's post: `List.replicate (16#64).toNat
(rsi.setWidth 8)` against the UIR's `List.replicate 16 ((0 : BitVec 32).setWidth 8)`), carried to
`m` as any field (`fieldOn`), the two lists proved equal (`listEq?`). `none` where no such field is
known. -/
def listFieldEqCloser (S : Shared) (g : MVarId) : TacticM (Option (List MVarId)) := g.withContext do
  let active ← (← getLCtx).anyM fun d => return d.type.isConstOf ``Active
  unless active do return none
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  unless ty.isAppOfArity ``Field.holds 2 do return none
  let F ← whnfR (ty.getArg! 0)
  unless F.isAppOfArity ``X86Proofs.Uir.listField 3 do return none
  let (a, w, L) := (F.getArg! 0, F.getArg! 1, F.getArg! 2)
  let m := ty.getArg! 1
  for d in (← hypsWithHead ``Field.holds).reverse do
    let t ← instantiateMVars d.type
    unless t.isAppOfArity ``Field.holds 2 do continue
    let F' ← whnfR (t.getArg! 0)
    unless F'.isAppOfArity ``X86Proofs.Uir.listField 3 do continue
    unless ← withReducible (isDefEq (F'.getArg! 0) a <&&> isDefEq (F'.getArg! 1) w) do continue
    let L' := F'.getArg! 2
    if L' == L then continue
    let s ← saveState
    let some h ← Refine.Tactic.fieldOn S (mkApp3 (mkConst ``X86Proofs.Uir.listField) a w L') m
      | s.restore; continue
    let some heq ← listEq? S w L' L | s.restore; continue
    let motive ← withLocalDeclD `l (mkApp (mkConst ``List [Level.zero]) (UirEval.bitVec w)) fun l => do
      mkLambdaFVars #[l] (mkApp2 (mkConst ``Field.holds) (mkApp3 (mkConst ``X86Proofs.Uir.listField) a w l) m)
    g.assign (← mkEqMP (← mkCongrArg motive heq) h)
    return some []
  return none

initialize Refine.Tactic.fieldClosers.modify (·.push listFieldEqCloser)

/-- `native_list_load`: the goal `memLoad m b w = v` with the load read from a list hypothesis of
the context (`(Uir.listField a w xs).holds m`) by the native tactic `list_load` alone, under any
engine: the goal left is `value = v`, closed if the two are the same term. It fails with the
native tactic's reason where that one does not read the load (in `uir_refine`, Lean's `listLoad?`
then does). -/
elab "native_list_load" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let some (_, lhs, rhs) := ty.eq? | throwError "native_list_load: not an equation"
  unless lhs.isAppOfArity ``X86Proofs.memLoad 5 do throwError "native_list_load: not a load"
  Refine.Rust.requireLoaded "native_list_load"
  let S ← Refine.Tactic.Shared.new #[]
  match ← listLoadNativeCore { S with native := true } (lhs.getArg! 2) (lhs.getArg! 3) (lhs.getArg! 4) with
  | .error msg => throwError "native_list_load: {msg}"
  | .ok (v, p) =>
    let g' ← mkFreshExprSyntheticOpaqueMVar (← mkEq v rhs)
    g.assign (← mkEqTrans p g')
    let closed ← try withReducible g'.mvarId!.refl; pure true catch _ => pure false
    replaceMainGoal (if closed then [] else [g'.mvarId!])

end X86Proofs.UirRefine

/-- `uir_refine [lemmas]`: `x86_refine` on a layout of a `Uir.Program` under `Uir.dialect`
(`L.BlockSimulation img label`), the UIR block run by the UIR evaluator, loads from arrays of a
run-time length read, the atoms' values aligned by value (the module doc). `uir_run` is the
evaluator alone, `uir_align` the alignment alone. -/
syntax "uir_refine" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| uir_refine $[[$ls,*]]?) => `(tactic| x86_refine $[[$ls,*]]?)
