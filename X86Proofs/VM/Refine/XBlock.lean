import X86Proofs.VM.Refine.Tactic
import X86Proofs.Refine.FieldCarry

/-!
# `x86_block`: a lifted function's blocks, with no layout

`x86_block [lemmas] using h` runs a lifted function from one of its blocks as `x86_refine` runs it
from a layout's label (`VM/Refine/Tactic.lean`, step 3), with the atoms of a hypothesis
`h : Atom.All code args mem atoms` in place of a layout's: any atoms (a lifted program's
`frameAt b fr` and the user's, say), so that a memory fact a layout cannot state (`readable`,
`mem`, `words`) is carried through a block's stores as the tactic's own are.

**The goal** is at the location `⟨b, args, mem⟩` of `h`, its block `b` a numeral:
- `Ahead F code E ⟨b, args, mem⟩` (`VM/Refine/Layout.lean`), with
  - `E = fun l' => CallTo Q (F.run code l')`: to a call, left as `Q ⟨.fn g, args', mem'⟩ sf`;
  - `E = fun l' => ReturnOf Q (F.run code l')`: to a return, left as `Q o`;
  - `E = fun l' => P' (F.run code l')`, any other predicate of a location's transfer: to the first
    transfer `tr` that leaves the function's blocks (a call, a return, a jump to another function,
    stuck), left as `P' tr` at its block's location (`Ahead.of_step_at`, `VM/Refine/Block.lean`);
  - any other `E`: to a block that calls or returns, `E` left at that block's location
    (`Ahead.of_step_stop`); a layout's `L.Rel code c u` at the block its label starts at;
- or `G t` of a thread `t` that a hypothesis `ht : Thread.enter img f b args mem s = some t` enters
  (with `hF : img.func f = some F`, or `he : img.entry f = some e`, in context), `G` an execution
  (`Thread.Exec img t o`, `∃ o, Thread.Exec img t o ∧ Q o`) or a reach (`Thread.Reaches img t u`,
  `∃ u, Thread.Reaches img t u ∧ Q u`): through `Thread.of_ahead`, to the first transfer that leaves
  the function's blocks, left as `G t'` of the thread `t'` entered at its block (`ht'`), with
  `hfin : t'.cursor.finish (dialect img.code) = tr` (as `Satisfies.call` and
  `Satisfies.callFramed` take it).

**What it does.**
1. `h` unpacked as `x86_refine` unpacks a relation: the location's registers split into variables
   `a0`, `a1`, … (`args_cases`; every hypothesis on them reverted and introduced again, and when
   they are a term, `o.values` say, a hypothesis of their ABI's shape `AbiShape o.values` with
   them, so that `x86_call` finds the widths of the registers passed on), each atom a
   hypothesis `atomN` (`introAtoms`), a register atom substituted (`substRegs`).
2. The function run a block at a time from `b` (`runLifted`: each block by its step equation, its
   guards closed, its branches decided or split), along jumps to its own blocks, at most
   `x86_refine.runDepth` of them, failing at once on a loop with nothing to stop at (unless
   `x86_refine.unroll`); it stops at a call, a return, and the blocks of `(stop := [k, …])`, where
   it leaves `E` at the block's location (`Ahead.here`).
3. Where it stops, the transfer's registers and store (or the location's, for `E` there) become
   `args'` and `mem'`, with `hargs : … = args'` and `hmem : … = mem'` their explicit values, and
   each atom of `h` that still holds there a hypothesis `carriedN` about them (`Readable mem' a n`,
   `args'[r] = v`, `memLoad mem' a w = v`, `F.holds mem'`, …): a register's when the run leaves it,
   a region's through the stores (`Readable.memStore`), a load's when no store overlaps it, a
   field's (`.field F`, `Atom.bytes a bs`) when each store misses its read regions
   (`Refine/Field.lean`). A `fact` atom is in context already.

Goals it cannot close (a guard, a branch where the transfer is not the goal's, a block it cannot
evaluate) are left as `x86_refine` leaves them. A failure restores the state; `set_option
trace.x86_refine true` traces the run.
-/

namespace X86Proofs.VM.Tactic

open Lean Meta Elab Tactic
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.Refine
open X86Proofs.Refine.Tactic (Shared SimpArgs runOn tryClose assignProof introAtoms substRegs
  registerNames normGoal regionAtom? closeWords readOnlyOn fieldOn regVars projReduce traced)

/-- `x86_block`'s configuration, `x86_block (stop := [2, 5])`. -/
structure BlockConfig where
  /-- The blocks of the function to stop at (other than the block it starts at), the goal's
  predicate left at the location there. -/
  stop : List Nat := []

/-- `x86_block`'s configuration from its syntax. -/
declare_config_elab elabBlockConfig BlockConfig

/-- The latest local hypothesis whose type passes the test `p`. -/
def findHyp? (p : Expr → MetaM Bool) : MetaM (Option LocalDecl) := do
  let mut out := none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← p (← instantiateMVars d.type) then out := some d
  return out

/-- A thread's goal `G t`, `t` entered by a hypothesis
`ht : Thread.enter img f b args m s = some t`, as the run goal
`Ahead F img.code (fun l' => Thread.From img f s G l' (F.run img.code l')) ⟨b, args, m⟩`
(`Thread.of_ahead`): `G` an execution or a reach (`Thread.ReachClosed`), `F` from a hypothesis
`img.func f = some F` or `img.entry f = some e`. `none` if no hypothesis enters a thread of the
goal. -/
def threadGoal? (g : MVarId) : TacticM (Option MVarId) := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let some ht ← findHyp? fun t => do
      let_expr Eq _ lhs rhs := t | return false
      let_expr Option.some _ th := rhs | return false
      return lhs.isAppOfArity ``Thread.enter 7 && th.isFVar && ty.containsFVar th.fvarId!
    | return none
  let htTy ← instantiateMVars ht.type
  let some (_, lhs, rhs) := htTy.eq? | return none
  let (img, f, th) := (lhs.getArg! 1, lhs.getArg! 2, rhs.appArg!)
  let isFunc (e : Expr) : MetaM Bool := do
    let some (_, l, _) := e.eq? | return false
    return l.isAppOfArity ``Image.func 3 && (← isDefEq (l.getArg! 1) img) &&
      (← isDefEq (l.getArg! 2) f)
  let hF ← match ← findHyp? isFunc with
    | some d => pure d.toExpr
    | none =>
      let isEntry (e : Expr) : MetaM Bool := do
        let some (_, l, _) := e.eq? | return false
        return l.isAppOfArity ``Image.entry 3 && (← isDefEq (l.getArg! 1) img) &&
          (← isDefEq (l.getArg! 2) f)
      let some d ← findHyp? isEntry
        | throwError "x86_block: the thread `{ht.userName}` enters is of a function with no \
            hypothesis `{img}.func {f} = some F` (or `{img}.entry {f} = some e`)"
      mkAppM ``Image.func_of_entry #[d.toExpr]
  let G := Expr.lam `t (← inferType th) (ty.abstract #[th]) .default
  let backward := [``Thread.ReachClosed.exists_exec, ``Thread.ReachClosed.exists_reaches,
    ``Thread.ReachClosed.exec, ``Thread.ReachClosed.reaches]
  let mut hG? := none
  for lem in backward do
    let hGm ← mkFreshExprMVar (← mkAppM ``Thread.ReachClosed #[img, G])
    if let some [] ← observing? (X86Proofs.Refine.Tactic.applyLemma hGm.mvarId! lem) then
      hG? := some (← instantiateMVars hGm)
      break
  let some hG := hG?
    | throwError "x86_block: a thread's goal is an execution or a reach (`Thread.Exec`, \
        `∃ o, Thread.Exec t o ∧ Q o`, `Thread.Reaches`, `∃ u, Thread.Reaches t u ∧ Q u`), \
        not{indentExpr ty}"
  match ← applyNamed g ``Thread.of_ahead [(`hF, hF), (`hG, hG), (`ht, ht.toExpr)] with
  | [g'] => return some g'
  | _ => throwError "x86_block: `Thread.of_ahead` does not apply"

/-- `x86_block`'s first step: the hypothesis `hName : Atom.All code args mem atoms` at the run
goal's location `⟨b, args, mem⟩` unpacked (the registers split, each atom a hypothesis `atomN`, a
register atom substituted, each recorded for the normal form). Returns the block, the code map and
the atoms (`atoms` as it was). -/
def blockIntro (hName : Name) : TacticM (Nat × Expr × Expr) := do
  let (b, code, atoms, args) ← withMainContext do
    let ty ← instantiateMVars (← getMainTarget)
    let some (_, _, l) := runGoal? ty true
      | throwError "x86_block: not a goal `Ahead F code E ⟨b, args, mem⟩`, nor a thread's \
          entered by a hypothesis `Thread.enter …`{indentExpr ty}"
    let l ← whnfR l
    unless l.isAppOfArity ``CFG.Location.mk 7 do
      throwError "x86_block: the goal's location is not a literal `⟨b, args, mem⟩`{indentExpr l}"
    let some b ← natValue? (← whnfD (l.getArg! 4))
      | throwError "x86_block: the goal's block is not a numeral{indentExpr (l.getArg! 4)}"
    let (args, mem) := (l.getArg! 5, l.getArg! 6)
    let h ← getLocalDeclFromUserName hName
    let hty ← whnfR (← instantiateMVars h.type)
    unless hty.isAppOfArity ``Atom.All 4 do
      throwError "x86_block: `{hName}` is not `Atom.All code args mem atoms`{indentExpr h.type}"
    unless (← isDefEq (hty.getArg! 1) args) && (← isDefEq (hty.getArg! 2) mem) do
      throwError "x86_block: `{hName}` is not at the goal's registers and store{indentExpr hty}"
    return (b, hty.getArg! 0, hty.getArg! 3, args)
  -- the registers as variables
  let args ← instantiateMVars args
  if args.isFVar then splitArgs args.fvarId!
  else if (← Eval.vectorElements? args).isNone then
    -- registers given as a term: a variable for them in the goal, `h` and their ABI's shape
    -- (`hshape : AbiShape o.values`, `x86_call`'s continuation) first
    let g ← getMainGoal
    let hvs ← g.withContext do
      let mut hvs := #[(← getLocalDeclFromUserName hName).fvarId]
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let ty := (← instantiateMVars d.type).consumeMData
        -- by name: `VM/GprWidths.lean` is not imported here
        if ty.isAppOfArity `X86Proofs.VM.AbiShape 2 && ty.getArg! 1 == args then
          hvs := hvs.push d.fvarId
      return hvs
    let (_, g) ← g.revert hvs (preserveOrder := true)
    let (fvs, g) ← g.generalize #[{ expr := args, xName? := `largs }]
    let (_, g) ← g.introNP hvs.size
    replaceMainGoal [g]
    if let some x := fvs[0]? then splitArgs x
  -- the atoms
  let hI := mkIdent hName
  evalTactic (← `(tactic| try dsimp only at $hI:ident))
  evalTactic (← `(tactic| try simp only [refine_layout] at $hI:ident))
  withMainContext do
    let some hd := (← getLCtx).findFromUserName? hName | return
    let names ← introAtoms hd.fvarId "atom"
    substRegs "a" names
    withMainContext (registerNames .rewrite names)
  return (b, code, atoms)

/-- `e` with each read of a literal vector at a literal index (`#v[…][i]`, `Eval.getElem?`) replaced
by the element read, which is not visited. -/
def readLiterals (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    match ← Eval.getElem? e with
    | some e' => return .done e'
    | none => return .continue)

/-- A carried atom's goal: by an assumption, else in the normal form (the stores' addresses read, a
load read through them) a region through the stores (`regionAtom?`), the words, a read-only
section, a field through the stores and frames that miss its read regions (`fieldOn`), or an
equation that is `rfl` or an assumption there. No arithmetic beyond the normal
form's: an atom that a run changes fails fast. The state is restored on a failure. -/
def carryAtom (S : Shared) (g : MVarId) : TacticM Bool := do
  let s ← saveState
  let ok ← try g.withContext do
      if ← tryClose g (evalTactic (← `(tactic| with_reducible assumption))) then return true
      -- a register's atom is of the registers where the run stops, a literal: the register read
      -- off it first, or the normal form is of every register, and `simp` then compares the
      -- two vectors of registers by unfolding their values (a block that loads part of a word an
      -- atom holds ran out of heartbeats here)
      let g ← g.replaceTargetDefEq (← readLiterals (← instantiateMVars (← g.getType)))
      let some g' ← normGoal S g | return true
      g'.withContext do
        let ty := (← instantiateMVars (← g'.getType)).consumeMData
        if ty.isAppOf ``Readable || ty.isAppOf ``Writable then
          return ← assignProof g' (← regionAtom? S ty)
        if ty.isAppOf ``WordsAt then return ← closeWords S g'
        if ty.isAppOfArity ``ReadOnlyAt 3 then
          return ← assignProof g' (← readOnlyOn S (ty.getArg! 0) (ty.getArg! 2))
        if ty.isAppOfArity ``Field.holds 2 then
          return ← assignProof g' (← fieldOn S (ty.getArg! 0) (ty.getArg! 1))
        tryClose g' (evalTactic (← `(tactic|
          first | with_reducible rfl | with_reducible assumption)))
    catch _ => pure false
  unless ok do s.restore
  return ok

/-- The atoms of a list (`atoms`, as `h` gave it) in the layout's normal form, one by one: the
elements of the literal list it reads to (a definition of a part unfolded), up to a tail that is
not one. -/
def atomList (S : Shared) (atoms : Expr) : MetaM (Array Expr) := do
  let r ← Simp.main atoms S.layout.1 (methods := Simp.mkDefaultMethodsCore S.layout.2)
  let mut out := #[]
  let mut e ← instantiateMVars r.1.expr
  repeat
    e ← whnfD e
    let_expr List.cons _ hd tl := e | break
    out := out.push (← whnfR hd)
    e := tl
  return out

/-- The simp set that reads an atom's meaning (`Atom.Holds`) one level, its registers and store as
they are: `stopGoal`'s statements of the atoms carried. -/
def holdsContext : TacticM (Simp.Context × Simp.SimprocsArray) := do
  let r ← mkSimpContext (← `(tactic| simp -failIfUnchanged only [X86Proofs.Refine.holds_reg,
    X86Proofs.Refine.holds_low, X86Proofs.Refine.holds_mem, X86Proofs.Refine.holds_words,
    X86Proofs.Refine.holds_readable, X86Proofs.Refine.holds_writable,
    X86Proofs.Refine.holds_readOnly, X86Proofs.Refine.holds_field])) (eraseLocal := false)
  return (r.ctx, r.simprocs)

/-- What `x86_block` leaves where the run stops (the target `g`, at the registers `A` and the store
`M`): a thread's `Thread.From` introduced (`t'`, `ht'`, `hfin`); each atom of `atoms` (but a
`fact`) that holds at `A` and `M` a hypothesis `carriedN` (`carryAtom`); then `A` and `M`
generalized to `args'` and `mem'`, with `hargs : A = args'` and `hmem : M = mem'`, in the goal, the
carried hypotheses and `hfin`. -/
def stopGoal (S : Shared) (holds : Simp.Context × Simp.SimprocsArray) (code atoms : Expr)
    (g : MVarId) (A M : Expr) : TacticM MVarId := do
  let mut g := g
  let mut hfin? : Option FVarId := none
  if (← instantiateMVars (← g.getType)).consumeMData.isAppOf ``Thread.From then
    let (h, g') ← g.withContext do
      let g ← g.deltaTarget (· == ``Thread.From)
      let (_, g) ← g.introN 2 [`t', `ht']
      let (h, g) ← g.intro `hfin
      g.headBetaType
      return (h, g)
    hfin? := some h
    g := g'
  -- the atoms that still hold, carried
  let carried ← g.withContext do
    let mut out : Array Hypothesis := #[]
    for a in ← atomList S atoms do
      if a.isAppOf ``Atom.fact then continue
      let st ← mkAppM ``Atom.Holds #[code, A, M, a]
      let st := (← Simp.main st holds.1 (methods := Simp.mkDefaultMethodsCore holds.2)).1.expr
      let m ← mkFreshExprSyntheticOpaqueMVar st
      if ← carryAtom S m.mvarId! then
        out := out.push { userName := Name.mkSimple s!"carried{out.size}", type := st,
                          value := ← instantiateMVars m }
    return out
  let (fvs, g') ← g.assertHypotheses carried
  g := g'
  -- the registers and the store generalized, in the goal, the carried hypotheses and `hfin`
  let toRevert := fvs ++ hfin?.toArray
  let (reverted, g') ← g.revert toRevert (preserveOrder := true)
  g := g'
  for (e, x, h) in [(A, `args', `hargs), (M, `mem', `hmem)] do
    let e ← instantiateMVars e
    if e.isFVar then continue
    let found ← g.withContext do
      return (← kabstract (← instantiateMVars (← g.getType)) e).hasLooseBVars
    unless found do continue
    let (_, g') ← g.generalize #[{ expr := e, xName? := x, hName? := h }]
    g := g'
  let (_, g') ← g.introNP reverted.size
  g := g'
  g.withContext do
    g.replaceTargetDefEq (← projReduce (← instantiateMVars (← g.getType)).headBeta)

end X86Proofs.VM.Tactic

/-- `x86_block (stop := [k, …])? [lemmas]? using h`: run a lifted function from the block of the
goal's location, with the atoms of `h : Atom.All code args mem atoms`, to a call, a return or a
block of `stop`, as `x86_refine` runs it from a layout's label; where it stops, the transfer's
registers and store (`args'`, `mem'`, `hargs`, `hmem`) and the atoms that still hold there
(`carriedN`). The goal is an `Ahead` from `⟨b, args, mem⟩`, or an execution or a reach of a thread
entered there (the module doc, `VM/Refine/XBlock.lean`). -/
syntax "x86_block" Lean.Parser.Tactic.optConfig (" [" Lean.Parser.Tactic.simpLemma,* "]")?
  " using " term : tactic

open Lean Elab Tactic Meta X86Proofs.VM.Tactic in
open X86Proofs.Refine.Tactic (traced) in
elab_rules : tactic
  | `(tactic| x86_block $cfg:optConfig $[[$ls,*]]? using $h:term) => do
    let cfg ← elabBlockConfig cfg
    let ls := ls.map (·.getElems) |>.getD #[]
    -- `h` a local hypothesis
    let hName ← withMainContext do
      let e ← Term.elabTerm h none
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      if e.isFVar then return (← e.fvarId!.getDecl).userName
      let n ← mkFreshUserName `h
      let g ← getMainGoal
      let (_, g) ← (← g.assert n (← inferType e) e).intro1P
      replaceMainGoal [g]
      return n
    -- a thread's goal, as a run goal
    withMainContext do
      if (runGoal? (← instantiateMVars (← getMainTarget)) true).isNone then
        if let some g ← threadGoal? (← getMainGoal) then replaceMainGoal [g]
    let (b, code, atoms) ← traced (fun _ => return m!"unpacking the atoms") (blockIntro hName)
    if (← getGoals).isEmpty then return
    let P ← Progress.new m!"{b}" (block := true)
    withProgress P do
      let S ← sharedNew ls
      let holds ← holdsContext
      let R ← Run.new S P cfg.stop.toArray
      let g ← getMainGoal
      let leaves ← traced (fun r => return m!"x86_block from block {b}: " ++ match r with
          | .ok l => m!"{l.targets.length} stops, {l.left.length} goals left"
          | .error _ => m!"failed")
        (runLiftedGoal R g)
      let stops ← R.stopAt.get
      let mut out := []
      for t in leaves.targets do
        match stops[t]? with
        | some (A, M) =>
          P.set m!"carrying the atoms to where the run stops"
          out := out ++ [← stopGoal S holds code atoms t A M]
        | none => out := out ++ [t]
      setGoals (out ++ leaves.left)
