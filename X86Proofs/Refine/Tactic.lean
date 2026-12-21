import X86Proofs.Refine.Lemma.Atom
import X86Proofs.Refine.Lemma.Store
import X86Proofs.Refine.Lemma.Norm
import X86Proofs.Refine.Lemma.Masks
import X86Proofs.Refine.Lemma.Words
import X86Proofs.Refine.Lemma.Placed
import X86Proofs.Refine.Lemma.CopyFill
import X86Proofs.Lift.Generated.Values
import X86Proofs.Refine.Sep.Ram
import X86Proofs.Refine.Rust
import X86Proofs.Native
import X86Proofs.Refine.Lemma.Native
import X86Proofs.Native.Mem
import X86Proofs.Native.Uir
import X86Proofs.Refine.Lemma.Rotate
import X86Proofs.Refine.Lemma.InRegion

/-!
# `x86_refine`'s shared parts: the normal form, the guards, the atoms

`x86_refine [lemmas]` (`VM/Refine/Tactic.lean`) closes, or reduces to what it cannot decide, the
obligation of one UIR label of a layout of a lifted function. This module is what its steps share,
with no layout in them: the record of the side goals proved across the steps (`Shared`), the
hypotheses it introduced (`introduced`: an atom's, a word's, a callee's done atom's equation, a
call's frame), the arithmetic, the regions, the normal form, the guards (`closeGuards`), an atom
and a frame closed (`closeAtom`, `closeAtomsFrame`), the relation's atoms unpacked (`introAtoms`,
`substRegs`), a callee's return unpacked (`introReturn`), and the tactics `refine_arith`,
`store_disch` and `refine_norm`.

**The normal form** (`refine_norm`): the layout read, the step equations' arithmetic folded
(`Lift/Eval.lean`), the `refine_norm` lemmas (flags as comparisons, narrow values, a UIR's vector
reads, bits of a load as a narrower load), the user's `lemmas`, each store's address (`normStores`:
a store chain walked from its innermost store, its values left, each store recorded for the run, so
that a chain is walked once however many goals read it), each load read through the stores and
calls' frames before it in one step (`forwardLoad`, a loop; a narrower load inside a wider store as
the stored value's bits there; a load at a closed address inside a section a `readOnly` atom names
as the section's bytes there, a literal, `readOnlyLoad?`, the atom carried through the stores, each
inside a `writable` region, `readOnlyOn`; a load of words a `WordsAt` hypothesis holds, at a
run-time count or index, as the word, `wordsLoad?`; `simp` itself does not descend into a store, as
deep as its stores are many), and the atoms' and done atoms' equations (the hypotheses `x86_refine`
introduces, recorded by their `FVarId`).

**Words** (`WordsAt mem base w vals`, a layout's `words` atom) at any count. At a literal count,
`introAtoms` gives one equation per word, its address folded (`base + 8`); at another (a buffer of
run-time length, `n` or `p.size % 64`), one fact for every index,
`∀ i (hi : i < n), memLoad mem (base + ofNat (k * i)) w = vals[i]` (`k` the word's bytes). A load at
`base + e` is word `i` once `refine_arith` proves `e = ofNat (k * i)` and `i < n`, `i` read off `e`
(`e.toNat`, the `x.toNat` of `x <<< 2` or `x * 4`, …: `wordIndex?`); a store of a word at a run-time
index is the UIR's `Vector.set` there (`WordsAt.write_set'`; a UIR's `setIfInBounds` and `getD`
below the size are `set` and `getElem` in the normal form, `Refine/Lemma/Words.lean`); a `WordsAt`
goal at a count that is not a literal is closed for every index at once (`closeWordsAll`).
`words_intro` and `words_close` (`Refine/Words.lean`) are the same by hand. A guard is tried as it is first (`closeAccess`: a load's
also inside a `readOnly` section, `readOnlyLoadOk?`), then in the normal form; an atom (after an
assumption) and a frame are closed in it, their stores' addresses read (a pointer reloaded from the
stack).

The run's steps are applied as terms (`applyLemma`), not elaborated: a guard's instance is the
goal's, which a `refine` would synthesize again on the guard and its whole store.

**Side goals.** A load or a store apart from another: two offsets of one base (through sums and
differences) by reflection (`Sep.reflect?`, `Refine/Sep/`, one kernel evaluation); two addresses
inside two regions (the hypotheses of `readable` and
`writable` atoms) by their offsets, once the regions are apart (`RangeApart.of_regions`, the
regions' apartness proved once per pair); else `refine_arith`, which is `bv_omega` on the hypotheses
that share an atom with the goal, transitively. A store apart from its own instruction: from a
placement hypothesis `FuncCode.Placed fc π code` in context (`x86_refine`'s `hplaced`), the
instruction's bytes being code bytes, which the store's `writable` region misses
(`codeApartProof?`, `FuncCode.Placed.rangeApart`), so that no layout states a code range; else as
the other side goals. Every side goal proved is recorded (`Shared.proofs`)
and reused by the steps after it while its free variables are in context, so a load read through
the same stores by a guard and by an atom costs once.

**Closing.** An atom's value or fact last tries `contradiction` and `rfl` at default transparency,
each within `x86_refine.closeHeartbeats` (`closeLast`). A branch is dropped when its condition, in
the normal form, contradicts what is known: without arithmetic first (`decidedFalse?`: decided
false, its negation known, another literal known for the same term), else by `refine_arith`.

**The engines `rust` and `native`** (`set_option x86_refine.engine "native"`, or
`X86_REFINE_ENGINE=native`; `Refine/Rust.lean`). An atom's equation that `rfl` does not close is
aligned part by part (`alignClose`, guided by the native library's fingerprints of every subterm:
congruence, an operation's identity, swapped operands, an associative-commutative chain rearranged
on its skeleton, rotates both ways; only small differing pairs closed on their own, a large
equation left at once rather than given to the whole-equation closers); under `native` the proof
term is built natively first (`bv_align`), with the other steps done there too. Arithmetic is
`refine_arith` as under the default engine. A target's atoms are put in normal form by one `simp`,
and a frame's store inside a region by its offset (`inRegionsByBase?`).

`refine_ext` and `refine_post` are extension points: further closers for guards and atoms, and a
last normalization pass. What `x86_refine` cannot close is left as the goal of the atom or guard.
`set_option trace.x86_refine true` traces the steps with their heartbeats (`traced`).
The user's `lemmas` are correspondence lemmas (pure facts about values) and UIR definitions to
unfold.
-/

/-- How many blocks `x86_refine` runs a function at most from a label: it fails if the run
reaches this limit before its target (`set_option x86_refine.runDepth 80 in`). Each piece of a
block that the lifter cuts counts as a block toward this limit. -/
register_option x86_refine.runDepth : Nat := {
  defValue := 48
  descr := "how many blocks `x86_refine` runs a function at most from a label"
}

/-- Whether a run of `x86_refine` may go through a block of the function a second time before its
target (unroll a loop of the function that no label of the layout cuts), at most
`x86_refine.runDepth` blocks. Off, such a run fails at once, naming the block: the UIR's jump goes to
the wrong label, or the loop needs a label. -/
register_option x86_refine.unroll : Bool := {
  defValue := false
  descr := "let a run of `x86_refine` go through a block of the function again before its \
    target (unroll a loop no label cuts); off, it fails at once"
}

/-- Heartbeats (thousands) one `x86_refine` may take, `0` for what is left of the declaration's
(`maxHeartbeats`). Past them, or past the declaration's, it fails with where it was: the label, the
block and the branches of the function it could not decide. -/
register_option x86_refine.maxHeartbeats : Nat := {
  defValue := 0
  descr := "heartbeats (thousands) one `x86_refine` may take, 0 for the declaration's own"
}

/-- Heartbeats (thousands) one attempt of `refine_arith` may take (inside `x86_refine` too), `0`
for no bound of its own: past them the attempt fails and its goal is left (a branch then is run both
ways), rather than the whole tactic running out of time on one `omega` problem. -/
register_option x86_refine.arithHeartbeats : Nat := {
  defValue := 20000
  descr := "heartbeats (thousands) one attempt of `refine_arith` may take, 0 for no bound"
}

/-- Heartbeats (thousands) one attempt of the final closer's `rfl` at default transparency or
`contradiction` may take (`closeValue`), `0` for no bound of its own: an `rfl` that fails can unfold
a whole store before it does. -/
register_option x86_refine.closeHeartbeats : Nat := {
  defValue := 2000
  descr := "heartbeats (thousands) one attempt of the final closer's default `rfl` or \
    `contradiction` may take, 0 for no bound"
}

/-- Heartbeats (thousands) of `refine_arith`'s first attempt under the engines `rust` and `native`,
on the hypotheses about the goal's own atoms (`focusedOmega`'s `direct`). -/
register_option x86_refine.directArithHeartbeats : Nat := {
  defValue := 5000
  descr := "heartbeats (thousands) of refine_arith's first attempt, on the hypotheses about the \
    goal's own atoms, under the engines rust and native"
}

/-- How many paths a run of `x86_refine` from a label may split into, for one transfer of the UIR
block, `0` for no bound: each branch of the function it cannot decide adds one. Past them it fails
and lists the branches it could not decide, rather than split further. -/
register_option x86_refine.maxPaths : Nat := {
  defValue := 64
  descr := "how many paths a run of `x86_refine` may split into at branches it cannot decide, \
    0 for no bound"
}

/-- `set_option trace.x86_refine true`: each step of `x86_refine` (the relation unpacked, the UIR
block, each block of the function, its guards and branches, each target) with the heartbeats it
took. -/
initialize Lean.registerTraceClass `x86_refine

namespace X86Proofs.Refine

open Lean Meta Elab Tactic
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift Prelude

/-! ### Extension points -/

/-- `refine_ext [lemmas]`: further ways to close a guard or an atom, tried after `x86_refine`'s own;
files add `macro_rules` for it. -/
syntax "refine_ext" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| refine_ext [$_,*]) => `(tactic| fail "refine_ext: no extension applies")

/-- `refine_regions [lemmas]`: further ways to prove that a field's read region lies outside a
call's write frame (`Outside regions b k`, `fieldOn`), tried after `x86_refine`'s arithmetic;
`Refine/FieldCarry.lean` adds `regions` (`Refine/Regions.lean`), which unfolds the definitions
that compute a contract's regions. -/
syntax "refine_regions" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| refine_regions [$_,*]) => `(tactic| fail "refine_regions: no extension applies")

/-- `refine_post [lemmas] (at h)?`: the last pass of `refine_norm`: nothing here; a file adds a
`macro_rules` for it. -/
syntax "refine_post" " [" Lean.Parser.Tactic.simpLemma,* "]" (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| refine_post [$_,*] $[$_]?) => `(tactic| skip)

namespace Tactic

/-! ### Reading atoms

A layout's atoms read at a location whose registers are a literal of variables (`args_cases`): a
register's entry of the literal (`reduceGetElemFin`, `reduceGetElem`), and a value's equation as
its bits'. -/

attribute [refine_layout] reduceGetElemFin reduceGetElem Value.mk.injEq heq_eq_eq true_and
  and_true

/-! ### A user IR's vector store -/

/-- `(xs.set i x h)[j]` for literal `i` and `j`: `x` where they are equal, else `xs[j]`, through
every `set` in one step. A UIR that reads back its own vector store so keeps its values linear,
each written once rather than as its reads through every store before it. -/
simproc [refine_norm] reduceGetElemSet
    (@GetElem.getElem (Vector _ _) Nat _ _ _ (Vector.set _ _ _ _) _ _) := fun e => do
  let_expr GetElem.getElem _ _ _ _ _ xs j hj := e | return .continue
  let some jv ← Eval.indexValue? j | return .continue
  let read (v : Expr) : Expr := mkAppN e.getAppFn (e.getAppArgs.set! 5 v)
  let mut cur := xs
  let mut proof? : Option Expr := none
  repeat
    let_expr Vector.set α n ys i x hi := cur | break
    let some iv ← Eval.indexValue? i | break
    if iv == jv then
      let q ← mkAppOptM ``Vector.getElem_set_self
        #[some α, some n, some ys, some i, some x, some hi]
      let p ← match proof? with | none => pure q | some p => mkEqTrans p q
      return .visit { expr := x, proof? := p }
    let hne ← mkDecideProof (← mkAppM ``Ne #[i, j])
    let q ← mkAppOptM ``Vector.getElem_set_ne
      #[some α, some n, some i, some j, some ys, some x, some hi, some hj, some hne]
    proof? ← match proof? with | none => pure q | some p => mkEqTrans p q
    cur := ys
  match proof? with
  | none => return .continue
  | some p => return .visit { expr := read cur, proof? := p }

/-- `g` with the reads of vector literals at literal indices that the UIR's `cfg_eval` leaves
read off (`Eval.getElem?`), in instance arguments too (a branch's `Decidable` instance on an
unread operand, `instDecidableLeBitVec #v[p][0] 1`, which blocks the `ite` lemmas), a definitional
change. Proofs are not visited: a vector literal's size proof holds the proofs of its elements'
evaluation, a tree that grows exponentially with the stores the UIR reads back (`dsimp`'s rewriting
looks into it, taking time exponential in the block). -/
def readVectors (g : MVarId) : MetaM MVarId := g.withContext do
  let t ← Meta.transform (← instantiateMVars (← g.getType))
    (pre := fun e => do return if ← isProof e then .done e else .continue)
    (post := fun e => do
      return match ← Eval.getElem? e with | some x => .visit x | none => .continue)
  g.replaceTargetDefEq t

/-! ### Helpers -/

/-- Simp arguments, passed on between the steps. -/
abbrev SimpArgs := Array (TSyntax ``Lean.Parser.Tactic.simpLemma)

/-- An identifier as a simp argument. -/
def simpArg (n : Name) : TacticM (TSyntax ``Lean.Parser.Tactic.simpLemma) :=
  `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)

/-- `x` as a node of the trace `x86_refine` (`set_option trace.x86_refine true`): `msg` of its
result, then the heartbeats it took, in thousands as `maxHeartbeats` counts them. With the trace
off, `x` alone. -/
def traced {m : Type → Type} [Monad m] [MonadTrace m] [MonadRef m] [AddMessageContext m]
    [MonadOptions m] [MonadAlwaysExcept Lean.Exception m] [MonadLiftT BaseIO m] {α : Type}
    (msg : Except Lean.Exception α → m MessageData) (x : m α) : m α := do
  unless ← isTracingEnabledFor `x86_refine do return ← x
  let start ← IO.getNumHeartbeats
  let t0 ← IO.monoMsNow
  withTraceNode `x86_refine (fun r => do
    let used := ((← IO.getNumHeartbeats) - start) / 1000
    let ms := (← IO.monoMsNow) - t0
    let md ← msg r
    -- also to `X86TAC_DEBUG`'s file, at once: a run that is killed shows the steps it finished
    let line ← (do return (← md.format).pretty : IO String).toBaseIO
    if let .ok l := line then
      let _ ← (Rust.debug s!"{l} ({used} heartbeats, {ms} ms)").toBaseIO
    return m!"{md} ({used} heartbeats, {ms} ms)") x

/-! ### Lemmas with a repeated variable

`simp` matches a lemma whose left side repeats a variable (`eq_self : (a = a) = True`, which every
`simp only` holds; `ite_self`, `x ^^^ x = 0`, `x - x = 0`, `x &&& x = x`) by assigning the variable
at its first occurrence and unifying the two terms at the second. On a long block these are large
and different (a guard's rest against `.stuck`, the two operands of an `xor`, the UIR's value
against the function's): the assignment checks the whole term, and the unifier compares the two
level by level, unfolding what it can, at every such node.
`fastSelf` takes these lemmas out of a simp set and puts simprocs in their place that apply one
where the two terms are the same term, or are small enough to unify. -/

/-- Whether `a` and `b` are the same term, or small terms that unify, with no metavariable of the
goal assigned (as `simp` matches a lemma: a layout's parameter still to be solved, `?m` in a fact
`?m = n`, is not `n` because the fact would then read `n = n`). -/
def sameFast (a b : Expr) : MetaM Bool := do
  if a == b then return true
  if a.approxDepth > 8 || b.approxDepth > 8 then return false
  withNewMCtxDepth (isDefEq a b)

/-- A step by the lemma `lem` at `args`, its right side read off its statement. -/
def selfStep (lem : Name) (args : Array (Option Expr)) : MetaM Simp.Step := do
  try
    let p ← mkAppOptM lem args
    let some (_, _, rhs) := (← inferType p).eq? | return .continue
    return .visit { expr := rhs, proof? := p }
  catch _ => return .continue

/-- `eq_self` where the sides are the same term (`sameFast`). -/
simproc_decl eqSelfFast (@Eq _ _ _) := fun e => do
  let_expr Eq _ a b := e | return .continue
  if ← sameFast a b then selfStep ``eq_self #[none, a] else return .continue

/-- `ite_self` where the branches are the same term. -/
simproc_decl iteSelfFast (ite _ _ _) := fun e => do
  let_expr ite _ c d a b := e | return .continue
  if ← sameFast a b then selfStep ``ite_self #[none, c, d, a] else return .continue

/-- `xor_self_lit` where the operands are the same term. -/
simproc_decl xorSelfFast (_ ^^^ _) := fun e => do
  let_expr HXor.hXor t _ _ _ a b := e | return .continue
  unless t.isAppOfArity ``BitVec 1 do return .continue
  if ← sameFast a b then selfStep ``xor_self_lit #[none, a] else return .continue

/-- `sub_self_lit` where the operands are the same term. -/
simproc_decl subSelfFast (_ - _) := fun e => do
  let_expr HSub.hSub t _ _ _ a b := e | return .continue
  unless t.isAppOfArity ``BitVec 1 do return .continue
  if ← sameFast a b then selfStep ``sub_self_lit #[none, a] else return .continue

/-- `BitVec.and_self` where the operands are the same term. -/
simproc_decl andSelfFast (_ &&& _) := fun e => do
  let_expr HAnd.hAnd t _ _ _ a b := e | return .continue
  unless t.isAppOfArity ``BitVec 1 do return .continue
  if ← sameFast a b then selfStep ``BitVec.and_self #[none, a] else return .continue

/-- The simp set `(ctx, procs)` with its lemmas of a repeated variable replaced by their simprocs
(`eqSelfFast`, …; `eq_self_iff_true` by `eq_self`'s). -/
def fastSelf (ctx : Simp.Context) (procs : Simp.SimprocsArray) :
    MetaM (Simp.Context × Simp.SimprocsArray) := do
  let table : Array (Name × Name) := #[(``eq_self, ``eqSelfFast), (``eq_self_iff_true, ``eqSelfFast),
    (``ite_self, ``iteSelfFast), (``xor_self_lit, ``xorSelfFast), (``sub_self_lit, ``subSelfFast),
    (``BitVec.and_self, ``andSelfFast)]
  let mut thms := ctx.simpTheorems
  let mut extra : Simp.Simprocs := {}
  let mut added : Array Name := #[]
  for (lem, proc) in table do
    unless thms.any (·.isLemma (.decl lem)) do continue
    thms := thms.map (·.eraseCore (.decl lem))
    unless added.contains proc do
      extra ← extra.add proc true
      added := added.push proc
  if added.isEmpty then return (ctx, procs)
  return (ctx.setSimpTheorems thms, procs.push extra)

/-- Run `tac` on `g` alone, returning the goals it leaves. -/
def runOn (g : MVarId) (tac : TacticM Unit) : TacticM (List MVarId) := do
  let saved ← getGoals
  setGoals [g]
  try
    withoutRecover tac
    getGoals
  finally
    setGoals saved

/-- Run `tac` on `g`; if it fails or leaves goals, restore the state and return `false`. -/
def tryClose (g : MVarId) (tac : TacticM Unit) : TacticM Bool := do
  let s ← saveState
  try
    let gs ← runOn g tac
    if gs.isEmpty then return true
    s.restore
    return false
  catch _ =>
    s.restore
    return false

/-- Run `tac` on `g`; if it fails, restore the state and return `none`. -/
def tryRun (g : MVarId) (tac : TacticM Unit) : TacticM (Option (List MVarId)) := do
  let s ← saveState
  try
    return some (← runOn g tac)
  catch _ =>
    s.restore
    return none

/-- Apply the lemma `n` to the goal `g` by unification with its conclusion, its explicit arguments
left as goals: no elaboration and no instance synthesis (a lifted block's guard is decidable by the
goal's own instance, which a `refine` would synthesize again on the guard and its whole store). -/
def applyLemma (g : MVarId) (n : Name) : MetaM (List MVarId) := g.withContext do
  let f ← mkConstWithFreshMVarLevels n
  let (ms, bis, concl) ← forallMetaTelescope (← inferType f)
  unless ← isDefEq concl (← g.getType) do throwError "x86_refine: `{n}` does not apply"
  g.assign (mkAppN f ms)
  let mut out := []
  for m in ms, bi in bis do
    if bi.isExplicit && !(← m.mvarId!.isAssigned) then
      m.mvarId!.setKind .syntheticOpaque
      out := out ++ [m.mvarId!]
  return out

/-- The conjuncts of the goal `g` as goals (`repeat' refine And.intro ?_ ?_`, without elaborating
`And.intro` against the goal at each of them), tagged as `refine` tags them. -/
partial def splitAnd (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let_expr And a b := ty | return [g]
  let tag ← g.getTag
  let ga ← mkFreshExprSyntheticOpaqueMVar a (tag ++ `refine_1)
  let gb ← mkFreshExprSyntheticOpaqueMVar b (tag ++ `refine_2)
  g.assign (mkApp4 (mkConst ``And.intro) a b ga gb)
  return (← splitAnd ga.mvarId!) ++ (← splitAnd gb.mvarId!)

/-- Assign `g` the proof `p?`, if any; whether it did. -/
def assignProof (g : MVarId) (p? : Option Expr) : MetaM Bool := do
  let some p := p? | return false
  g.assign p
  return true

/-- The conjuncts of a proof of a conjunction, recursively. -/
partial def conjuncts (e : Expr) : MetaM (Array Expr) := do
  let ty ← whnfR (← instantiateMVars (← inferType e))
  if ty.isAppOfArity ``And 2 then
    return (← conjuncts (← mkAppM ``And.left #[e])) ++ (← conjuncts (← mkAppM ``And.right #[e]))
  else return #[e]

/-- The names of the fields of a structure with at least two data fields (a layout's parameters,
result or context), or `none`. -/
def dataFields? (ty : Expr) : MetaM (Option (Array Name)) := do
  let ty ← whnfD ty
  let .const n _ := ty.getAppFn | return none
  let env ← getEnv
  unless isStructure env n do return none
  let fields := getStructureFields env n
  let ctor := getStructureCtor env n
  let mut t ← instantiateForall (← inferType (mkConst ctor.name ty.getAppFn.constLevels!))
    ty.getAppArgs
  let mut data := 0
  for _ in fields do
    let .forallE _ d b _ := t | break
    unless ← isProp d do data := data + 1
    t := b
  if data < 2 then return none
  return some fields

/-- The local hypotheses whose type has head `n`. -/
def hypsWithHead (n : Name) : MetaM (Array LocalDecl) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOf n then out := out.push d
  return out

/-- A fresh name `pre{k}` not in the context. -/
def freshName (pre : String) : MetaM Name := do
  let lctx ← getLCtx
  let mut k := 0
  while (lctx.findFromUserName? (Name.mkSimple s!"{pre}{k}")).isSome do k := k + 1
  return Name.mkSimple s!"{pre}{k}"

/-- The UIR dialect `D` of a layout `L`'s type. -/
def layoutDialect (L : Expr) : MetaM Expr := do
  let ty ← whnfR (← inferType L)
  return ty.getArg! 7

/-- The definitions behind a constant: itself and the constants among the arguments of its value
(a lifted program's `program`, a UIR dialect's `eval`), under the value's leading lambdas (a
dialect that takes arguments, `def dialect (w n) := { eval := eval w n, … }`). -/
def constDefs (e : Expr) : MetaM (Array Name) := do
  let .const n _ := e.getAppFn | return #[]
  let mut names := #[n]
  let some (.defnInfo info) := (← getEnv).find? n | return names
  let mut body := info.value
  while let .lam _ _ b _ := body do body := b
  for arg in body.getAppArgs do
    if let .const m _ := arg.eta.getAppFn then
      if let some (.defnInfo d) := (← getEnv).find? m then
        unless d.type.isSort do names := names.push m
  return names

/-- The variables of a lifted location's `Reg.count` registers, `pre0`, `pre1`, …. -/
def regVars (pre : String) : Array Ident :=
  (List.range Reg.count).toArray.map fun i => mkIdent (Name.mkSimple s!"{pre}{i}")

/-! ### The hypotheses `x86_refine` introduces -/

/-- What a hypothesis `x86_refine` introduced is for: an equation the normal form rewrites with (an
atom's, a word's, a callee's done atom's), or a call's frame, through which a load outside its
regions reads the store before the call. -/
inductive Role where
  | rewrite
  | frame

/-- The hypotheses `x86_refine` introduced (the relation's and a call's return), by their `FVarId`
(unique, so that hypotheses of other goals, and the user's whatever their names, are never mistaken
for them). -/
initialize introduced : IO.Ref (Std.HashMap FVarId Role) ← IO.mkRef {}

/-- Record the hypotheses named `names` (the latest of each name) with `role`. -/
def registerNames (role : Role) (names : Array Name) : MetaM Unit := do
  let lctx ← getLCtx
  let ids := names.filterMap fun n => (lctx.findFromUserName? n).map (·.fvarId)
  introduced.modify fun m => ids.foldl (fun m i => m.insert i role) m

/-! ### The steps' shared state -/

/-- What the steps of one tactic share: the user's lemmas; the simp contexts of `refine_arith`
(the regions' definitions and the lemmas), of `bv_omega` (`bitvec_to_nat`, bit masks as remainders
and quotients by `refine_arith_simp`, `Refine/Lemma/Masks.lean`, signed numbers as unsigned ones by
`toInt_eq_biased`) and of the normal form (without the hypotheses, which
`normContext` adds per context); the side goals proved so far: a proposition's proof and its free
variables, reused while they are in context; and the stores whose addresses are in the normal form
(`normStores`), the same way, for the normal form's current hypotheses. -/
structure Shared where
  lemmas : SimpArgs
  arith : Simp.Context
  arithProcs : Simp.SimprocsArray
  bv : Simp.Context
  bvProcs : Simp.SimprocsArray
  norm : Simp.Context
  normProcs : Simp.SimprocsArray
  layout : Simp.Context × Simp.SimprocsArray
  words : Simp.Context × Simp.SimprocsArray
  resume : Simp.Context × Simp.SimprocsArray
  normCache : IO.Ref (Array FVarId × Option Simp.Context)
  proofs : IO.Ref (Std.HashMap Expr (Expr × Array FVarId))
  stores : IO.Ref (Std.HashMap Expr (Simp.Result × Array FVarId))
  /-- Whether the engine is `rust` or `native` (`X86Proofs/Refine/Rust.lean`): an atom's equation
  aligned by the library's fingerprints, a target's atoms in one normal form, a frame's store
  inside a region by its offset. -/
  engine : Bool := false
  /-- Whether an atom's equation is aligned natively first (`Rust.native`, `bv_align`: the proof
  term built by the native library on the goal's own objects). -/
  native : Bool := false
  /-- The native memory model's session (`X86Proofs/Native/Mem.lean`), once made. -/
  mem : IO.Ref (Option NativeMem.Session)
  /-- The normal form's results so far (`simp`'s cache, of the atoms' shared normal forms,
  `normGoal`'s `reuse`), with the free variables of their proofs: used again while those are in
  context and the normal form's hypotheses are the same (`normContext`). The targets of one block
  (each side of its last branch) hold the same values. -/
  normSimp : IO.Ref (Option (Simp.Cache × Simp.CongrCache × CollectFVars.State))
  /-- The guards closed so far, by their propositions, with the free variables of all their proofs
  (collected as they are recorded: each proof's new subterms visited once): a block's guards are
  met again on each branch of the UIR's block, in a context that differs by the branch's
  condition, and are closed there by the proofs recorded, while those variables are in context. -/
  guards : IO.Ref (Std.HashMap Expr Expr × CollectFVars.State)
  /-- The values of closed addresses (`closedBv?`: a load's from a read-only section) and the
  read-only sections read (`sectionLit?`), by their terms: `Meta`'s own cache of the evaluations is
  dropped at each `restore`, and a block reads a table at dozens of addresses, each for its guard
  and for its load. -/
  closed : IO.Ref (Std.HashMap Expr (Option (Nat × Expr)))
  sections : IO.Ref (Std.HashMap Expr (Option (Nat × Nat × Nat × Nat × Array Nat)))
  /-- A native tactic's obligations that were not proved: not tried again (`closeNativeObligation`). -/
  unproved : IO.Ref (Std.HashSet Expr)
  /-- The proofs recorded in `proofs`, by their terms, with their free variables: a proof that
  holds another (a region carried one more store) has that one's variables without walking it. -/
  byProof : IO.Ref (Std.HashMap Expr (Array FVarId))
  /-- The lengths of functions' code bytes counted so far (`codeLength?`), by term: kept for one
  tactic, never across declarations, since a definition of the same name may be another one
  later in the same process (an edited file). -/
  codeLengths : IO.Ref (Std.HashMap Expr Nat)

/-- A state for one tactic, with the user's `lemmas`. -/
def Shared.new (lemmas : SimpArgs) : TacticM Shared := do
  let arith ← mkSimpContext (← `(tactic| simp -failIfUnchanged only [InRegions, InRegion, Outside,
    RegionsWithin, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
    exists_eq_or_imp, exists_eq_left, $lemmas,*])) (eraseLocal := false)
  let bv ← mkSimpContext (← `(tactic| simp -implicitDefEqProofs -failIfUnchanged only
    [bitvec_to_nat, refine_arith_simp, toInt_eq_biased, decide_eq_true_eq,
      decide_eq_false_iff_not]))
    (eraseLocal := false)
  -- `↓reduceGetElemFin`, `↓reduceGetElem`: a vector literal read at a literal index before its
  -- elements are visited. Where `x86_block` stops the registers are a literal of their values, and
  -- a goal that reads one would otherwise have all of them put in the normal form
  let norm ← mkSimpContext (← `(tactic|
    simp (config := { bitVecOfNat := false, maxSteps := 10000000, failIfUnchanged := false })
      only [refine_layout, refine_norm, Lift.reduceAddOffset, Lift.reduceSubOffset,
    ↓reduceGetElemFin, ↓reduceGetElem,
    Lift.reduceAddNeg, Lift.reduceSubNeg, BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceMul,
    BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceXOr, BitVec.reduceToNat, BitVec.reduceSetWidth,
    BitVec.reduceOfNat, Nat.reduceDiv, ↓reduceIte, BitVec.reduceEq, BitVec.reduceNe,
    add_zero_lit, sub_zero_lit, BitVec.setWidth_eq, Value.get_mk_setWidth,
    Bool.not_true, Bool.not_false, not_true_eq_false, not_false_eq_true, Classical.not_not,
    $lemmas,*])) (eraseLocal := false)
  let layout ← mkSimpContext (← `(tactic| simp -failIfUnchanged only [refine_layout,
    Option.some.injEq, ↓reduceIte, BitVec.reduceEq, BitVec.reduceNe])) (eraseLocal := false)
  let words ← mkSimpContext (← `(tactic|
    simp (config := { bitVecOfNat := false, failIfUnchanged := false }) only [wordAddr,
      Nat.reduceDiv, Nat.reduceMul, Nat.one_mul, BitVec.reduceOfNat, add_zero_lit,
      Lift.reduceAddOffset, Lift.reduceSubOffset, Vector.getElem_mk, List.getElem_toArray,
      List.getElem_cons_zero, List.getElem_cons_succ]))
    (eraseLocal := false)
  let resume ← mkSimpContext (← `(tactic| simp -failIfUnchanged only [StackFrame.resume, cfg_eval,
    refine_layout, decide_eq_true_eq])) (eraseLocal := false)
  let (normCtx, normProcs) ← fastSelf norm.ctx norm.simprocs
  let layout' ← fastSelf layout.ctx layout.simprocs
  -- the native normal form's tables are one tactic's
  if (← Rust.enabled) && (← Rust.native) then
    discard <| Native.rewrite "bv_norm_reset" (mkConst ``True)
  return { lemmas, arith := arith.ctx, arithProcs := arith.simprocs, bv := bv.ctx,
           bvProcs := bv.simprocs, norm := normCtx, normProcs := normProcs,
           layout := layout', words := (words.ctx, words.simprocs),
           resume := (resume.ctx, resume.simprocs), normCache := ← IO.mkRef (#[], none),
           proofs := ← IO.mkRef {}, stores := ← IO.mkRef {}, engine := ← Rust.enabled,
           native := (← Rust.enabled) && (← Rust.native),
           mem := ← IO.mkRef none, normSimp := ← IO.mkRef none, guards := ← IO.mkRef ({}, {}),
           closed := ← IO.mkRef {}, sections := ← IO.mkRef {}, unproved := ← IO.mkRef {},
           byProof := ← IO.mkRef {}, codeLengths := ← IO.mkRef {} }

/-- The proofs recorded (`known`) among the arguments of the application `e`, to `depth` levels of
arguments: where a proof that holds another holds it (a lemma's hypothesis, or that of a lemma
applied to it). -/
partial def knownArgs (known : Std.HashMap Expr (Array FVarId)) (e : Expr) (depth : Nat)
    (acc : Array (Expr × Array FVarId)) : Array (Expr × Array FVarId) := Id.run do
  let mut acc := acc
  for a in e.getAppArgs do
    unless a.hasFVar && a.isApp do continue
    match known[a]? with
    | some fs => acc := acc.push (a, fs)
    | none => if depth > 0 then acc := knownArgs known a (depth - 1) acc
  return acc

/-- The free variables of the proof `p` that decide where it may be used again, for `cached`:
those of `p` outside the terms of `skip` (terms of the proposition it proves, whose variables are
in context wherever the proposition is asked) and outside the proofs already recorded that it is
built from (`knownArgs`, whose variables are added as recorded). So the proof that a region or a
section holds after one more store is read in a few steps: its store, its address and its value
are the proposition's, and the proof for the store before is recorded; walked whole, each of a
block's hundreds of stores costs the size of all the values stored before it. -/
def proofFVars (known : Std.HashMap Expr (Array FVarId)) (skip : Array Expr) (p : Expr) :
    Array FVarId := Id.run do
  let subs := knownArgs known p 3 #[]
  let mut visited : ExprSet := {}
  for e in skip do visited := visited.insert e
  for (e, _) in subs do visited := visited.insert e
  let st := CollectFVars.main p { visitedExpr := visited }
  let mut out := st.fvarIds
  for (_, fs) in subs do
    for f in fs do
      unless out.contains f do out := out.push f
  return out

/-- The stores among a proposition's arguments, with each one's memory, address and value: terms
of the proposition, which `proofFVars` does not walk. -/
def storeTerms (ty : Expr) : Array Expr := Id.run do
  let mut out : Array Expr := #[]
  for a in ty.getAppArgs do
    if a.isAppOfArity ``memStore 6 then
      out := out.push a |>.push (a.getArg! 2) |>.push (a.getArg! 3) |>.push (a.getArg! 5)
  return out

/-- The proof of `ty` recorded, if its free variables are in context; else `prove`'s, recorded
(its free variables by `proofFVars`: those of `ty`'s own stores are in context wherever `ty` is
asked). -/
def cached (S : Shared) (ty : Expr) (prove : MetaM (Option Expr)) : MetaM (Option Expr) := do
  let ty ← instantiateMVars ty
  let lctx ← getLCtx
  if let some (p, fvs) := (← S.proofs.get)[ty]? then
    if fvs.all lctx.contains then return some p
  let some p ← prove | return none
  let p ← instantiateMVars p
  unless p.hasMVar do
    let fvs := proofFVars (← S.byProof.get) (storeTerms ty) p
    S.proofs.modify (·.insert ty (p, fvs))
    S.byProof.modify (·.insert p fvs)
  return some p

/-! ### Arithmetic -/

/-- The argument positions of an arithmetic or logical operation, through which `arithAtoms` looks
for atoms. -/
def arithArgs? (e : Expr) : Option (List Nat) :=
  match e.getAppFn.constName? with
  | some ``HAdd.hAdd | some ``HSub.hSub | some ``HMul.hMul | some ``HDiv.hDiv
  | some ``HMod.hMod | some ``HPow.hPow | some ``HShiftLeft.hShiftLeft | some ``HAnd.hAnd
  | some ``HShiftRight.hShiftRight =>
    some [4, 5]
  -- a value's low bits, or bits from a position (a byte register, `test sil, 1`): about the value
  | some ``BitVec.setWidth => some [2]
  | some ``BitVec.extractLsb' => some [3]
  | some ``LE.le | some ``LT.lt | some ``GE.ge | some ``GT.gt | some ``min | some ``max => some [2, 3]
  | some ``Eq | some ``Ne => some [1, 2]
  | some ``Or | some ``And | some ``Iff => some [0, 1]
  | some ``Not => some [0]
  | some ``BitVec.toNat | some ``BitVec.toInt | some ``BitVec.ofNat | some ``BitVec.msb => some [1]
  | some ``Neg.neg => some [2]
  | some ``Nat.succ => some [0]
  | some ``OfNat.ofNat => some []
  | _ => none

/-- The arithmetic atoms of a term: its maximal subterms that are not arithmetic on numbers or bit
vectors (`c.sp`, `p.n`, a load). -/
partial def arithAtoms (e : Expr) (acc : Array Expr := #[]) : MetaM (Array Expr) := do
  let e := e.consumeMData
  if e.isRawNatLit || e.isSort || e.hasLooseBVars then return acc
  if let .forallE _ d b _ := e then
    if b.hasLooseBVars then return acc
    return ← arithAtoms b (← arithAtoms d acc)
  if let some is := arithArgs? e then
    let args := e.getAppArgs
    let mut acc := acc
    for i in is do
      if let some a := args[i]? then acc ← arithAtoms a acc
    return acc
  if e.isConst || e.isLit then return acc
  return if acc.contains e then acc else acc.push e

/-- `bv_omega` on the hypotheses that share an atom with the goal (or with `extra`), transitively,
the others cleared: a block's context holds facts about every address and value, most of them about
others, and each disjunction among them doubles `omega`'s cases. `direct`: only the hypotheses that
share an atom with the goal itself, and no condition of a branch (`hc`, the UIR's `hu`): a smaller
problem, and a proof that holds in the context of every target of the block, where the transitive
set's proof names the branch's condition whether or not it needs it (so that the normal form's
results, which hold such proofs, are not reused by the block's other target: `Shared.normSimp`). -/
def focusedOmega (S : Shared) (g : MVarId) (extra : Array Expr := #[]) (direct := false) :
    MetaM Bool := do
  let s ← saveState
  try
    g.withContext do
      let mut atoms : Std.HashSet Expr := {}
      for a in ← arithAtoms (← instantiateMVars (← g.getType)) do atoms := atoms.insert a
      for x in extra do
        for a in ← arithAtoms (← instantiateMVars x) do atoms := atoms.insert a
      let mut facts : Array (FVarId × Array Expr) := #[]
      let mut props : Array FVarId := #[]
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let t ← instantiateMVars d.type
        unless ← isProp t do continue
        props := props.push d.fvarId
        if direct && (d.userName == `hc || d.userName == `hu) then continue
        if (arithArgs? t).isSome then facts := facts.push (d.fvarId, ← arithAtoms t)
      let mut keep : Std.HashSet FVarId := {}
      let mut changed := true
      while changed do
        changed := false
        for (f, as) in facts do
          if keep.contains f || !as.any atoms.contains then continue
          keep := keep.insert f
          unless direct do
            changed := true
            for a in as do atoms := atoms.insert a
      let g ← g.tryClearMany (props.filter (!keep.contains ·))
      let kept ← g.withContext do
        return (← getLCtx).foldl (init := #[]) fun acc d =>
          if keep.contains d.fvarId then acc.push d.fvarId else acc
      let (r, _) ← simpGoal g S.bv S.bvProcs (fvarIdsToSimp := kept)
      let some (_, g) := r | return true
      let some g ← g.falseOrByContra | return true
      g.withContext do Omega.omega (← getLocalHyps).toList g {}
      return true
  catch _ =>
    s.restore
    return false

/-- `x` with at most `opt`'s heartbeats of its own (`x86_refine.arithHeartbeats`, by default):
`false`, the state restored, if it runs out of them (the attempt fails, not the tactic). Where what
is left of the declaration's heartbeats is less, `x` runs on those, and running out of them is the
tactic's. -/
def withAttemptBudget (x : MetaM Bool) (opt : Lean.Option Nat := x86_refine.arithHeartbeats) :
    MetaM Bool := do
  let budget := opt.get (← getOptions) * 1000
  if budget == 0 then return ← x
  let c ← readThe Core.Context
  let used := (← IO.getNumHeartbeats) - c.initHeartbeats
  if c.maxHeartbeats != 0 && c.maxHeartbeats - used ≤ budget then return ← x
  let s ← saveState
  tryCatchRuntimeEx
    (withCurrHeartbeats (withTheReader Core.Context ({ · with maxHeartbeats := budget }) x))
    fun ex => do
      unless ex.isMaxHeartbeat do throw ex
      s.restore
      return false

/-- `withAttemptBudget` for a tactic: `x` within `opt`'s heartbeats, `false` (the state restored)
past them. -/
def withAttemptBudgetT (x : TacticM Bool) (opt : Lean.Option Nat := x86_refine.arithHeartbeats) :
    TacticM Bool := do
  let budget := opt.get (← getOptions) * 1000
  if budget == 0 then return ← x
  let c ← readThe Core.Context
  let used := (← IO.getNumHeartbeats) - c.initHeartbeats
  if c.maxHeartbeats != 0 && c.maxHeartbeats - used ≤ budget then return ← x
  let s ← saveState
  tryCatchRuntimeEx
    (withCurrHeartbeats (withTheReader Core.Context ({ · with maxHeartbeats := budget }) x))
    fun ex => do
      unless ex.isMaxHeartbeat do throw ex
      s.restore
      return false

/-- `refine_arith`: the goal's regions unfolded and the user's lemmas rewritten, then
`focusedOmega`, within `x86_refine.arithHeartbeats` (`withAttemptBudget`). Under the engines `rust`
and `native`, first on the hypotheses about the goal's own atoms (`focusedOmega`'s `direct`, within
`x86_refine.directArithHeartbeats`): on a long block the transitive set is most of the context. -/
def closeArithCore (S : Shared) (g : MVarId) (extra : Array Expr := #[]) : MetaM Bool :=
  withAttemptBudget do
  let s ← saveState
  try
    let (r, _) ← simpTarget g S.arith S.arithProcs
    let some g := r | return true
    if S.engine then
      -- first on the hypotheses about the goal's own atoms, without the branches' conditions
      let s1 ← saveState
      if ← Rust.timed "arith: direct omega"
          (withAttemptBudget (focusedOmega S g extra (direct := true))
            (opt := x86_refine.directArithHeartbeats)) then
        return true
      s1.restore
    if ← Rust.timed "arith: focused omega" (focusedOmega S g extra) then return true
    s.restore
    return false
  catch _ =>
    s.restore
    return false

@[inherit_doc closeArithCore]
def closeArith (S : Shared) (g : MVarId) (extra : Array Expr := #[]) : MetaM Bool := do
  unless Rust.timing do return ← closeArithCore S g extra
  -- under `X86TAC_DEBUG`: each arithmetic goal with its time (they are what a slow run is made of)
  let ty ← instantiateMVars (← g.getType)
  let t0 ← IO.monoMsNow
  let r ← closeArithCore S g extra
  let ms := (← IO.monoMsNow) - t0
  if ms ≥ 20 then
    let shown ← g.withContext do
      if ty.approxDepth > 40 then pure "(a large goal)" else
        try pure (((← ppExpr ty).pretty 200).take 300).toString catch _ => pure "?"
    Rust.debug s!"  arith: {ms} ms, {if r then "closed" else "not closed"}: {shown}"
  return r

/-- A proof of the proposition `p` by `closeArith`. -/
def proveArith (S : Shared) (p : Expr) : MetaM (Option Expr) := do
  let g ← mkFreshExprMVar p
  if ← closeArith S g.mvarId! then return some (← instantiateMVars g) else return none

/-- A proof of the closed proposition `p` by evaluation, if it holds. -/
def decideClosed? (p : Expr) : MetaM (Option Expr) := do
  if p.hasFVar || p.hasMVar then return none
  try
    let d ← mkDecide p
    let r ← withAtLeastTransparency .default <| whnf d
    if r.isConstOf ``true then return some (← mkDecideProof p) else return none
  catch _ => return none

/-! ### Addresses and regions -/

open X86Proofs.Refine.Sep (bvLit?)

/-- An address as a base plus a literal offset: `eq : a = base + off` (`addr_self`, `addr_sub`,
`addr_lit`, or `rfl`), and the offset's value. -/
structure Addr where
  base : Expr
  off : Expr
  val : Nat
  eq : Expr

/-- The address `a` as a base plus a literal offset (the base itself, offset 0, if it is not). -/
def addrOf (a : Expr) : MetaM Addr := do
  let a ← instantiateMVars a
  let mk (eq : Expr) (val : Nat) : MetaM Addr := do
    let some (_, _, rhs) := (← inferType eq).eq? | throwError "addrOf"
    return { base := rhs.appFn!.appArg!, off := rhs.appArg!, val, eq }
  if let some k ← bvLit? a then return ← mk (mkApp (mkConst ``addr_lit) a) k
  if a.isAppOfArity ``HAdd.hAdd 6 then
    if let some k ← bvLit? a.appArg! then return ← mk (← mkEqRefl a) k
  if a.isAppOfArity ``HSub.hSub 6 then
    if let some k ← bvLit? a.appArg! then
      return ← mk (mkApp2 (mkConst ``addr_sub) a.appFn!.appArg! a.appArg!) ((2 ^ 64 - k) % 2 ^ 64)
  mk (mkApp (mkConst ``addr_self) a) 0

/-- The distance from offset `y` to offset `x`, modulo `2 ^ 64`. -/
def dist (x y : Nat) : Nat := (x + 2 ^ 64 - y) % 2 ^ 64

/-- A region hypothesis (`Readable mem a len` or `Writable code mem a len`): its proof and type,
the store it is about, its address, its length (and its value, if a literal), and its bound below
4 GiB. -/
structure Region where
  hyp : Expr
  type : Expr
  writable : Bool
  mem : Expr
  addr : Addr
  start : Expr
  lenE : Expr
  len : Option Nat
  low : Expr

/-- The region hypotheses of the context. -/
def regions : MetaM (Array Region) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let (writable, args) :=
      if ty.isAppOfArity ``Writable 4 then (true, ty.getAppArgs.extract 1 4)
      else if ty.isAppOfArity ``Readable 3 then (false, ty.getAppArgs)
      else (false, #[])
    let some mem := args[0]? | continue
    let len ← (evalNat args[2]!).run
    let r ← if writable then mkAppM ``Writable.readable #[d.toExpr] else pure d.toExpr
    out := out.push { hyp := d.toExpr, type := ty, writable, mem, addr := ← addrOf args[1]!,
                      start := args[1]!, lenE := args[2]!, len,
                      low := ← mkAppM ``Readable.low #[r] }
  return out

/-- A region of the address's base that holds the `n` bytes at it (a writable one, if
`writable`). -/
def regionOf? (rs : Array Region) (a : Addr) (n : Nat) (writable := false) : Option Region :=
  rs.find? fun r => (r.writable || !writable) && r.addr.base == a.base &&
    r.len.any (dist a.val r.addr.val + n ≤ ·)

/-- `x + y`, `x ≤ y`, `x.toNat`, `(x - y).toNat`, for the propositions `x86_refine` decides. -/
def mkAdd' (x y : Expr) : MetaM Expr := mkAppM ``HAdd.hAdd #[x, y]
def mkLe' (x y : Expr) : MetaM Expr := mkAppM ``LE.le #[x, y]
def toNatE (x : Expr) : MetaM Expr := mkAppM ``BitVec.toNat #[x]
def subToNat (x y : Expr) : MetaM Expr := do toNatE (← mkAppM ``HSub.hSub #[x, y])

/-- `(a.off - r.off).toNat + n ≤ len`: the address inside the region, by its offset. -/
def insideProp (a : Addr) (r : Region) (n : Expr) : MetaM Expr := do
  mkLe' (← mkAdd' (← subToNat a.off r.addr.off) n) r.lenE

/-- The two regions apart, as numbers: `r.toNat + len₁ ≤ s.toNat ∨ s.toNat + len₂ ≤ r.toNat`. -/
def apartProp (r s : Region) : MetaM Expr := do
  let rn ← toNatE r.start
  let sn ← toNatE s.start
  return mkOr (← mkLe' (← mkAdd' rn r.lenE) sn) (← mkLe' (← mkAdd' sn s.lenE) rn)

/-- The summands of a 64-bit sum `a + b + c`, from the left. -/
partial def addSummands (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  if e.isAppOfArity ``HAdd.hAdd 6 then (addSummands e.appFn!.appArg! acc).push e.appArg!
  else acc.push e

/-- The `n` bytes at `a` inside a region of the context whose start is a part of `a`'s sum
(`a = start + c`, the region's offset 0): `(ha : a = start + c, hr : start = start + 0, the
proposition `(c - 0).toNat + n ≤ len` and its proof by arithmetic, the region)`. For an address
that `regionOf?` does not place (a store at `rcx + 2 i + 1` inside `rcx`'s buffer of run-time
length). -/
def regionAround? (S : Shared) (rs : Array Region) (a n : Expr) :
    MetaM (Option (Expr × Expr × Expr × Expr × Region)) := do
  let ts := addSummands a
  for r in rs do
    let ps := addSummands r.start
    unless ps.size < ts.size && ps == ts.extract 0 ps.size do continue
    -- `a = start + c`, `c` the rest of the sum, by associativity a summand at a time:
    -- `p + t = (start + c) + t = start + (c + t)`
    let mut c := ts[ps.size]!
    let mut ha ← mkEqRefl (← mkAdd' r.start c)
    for t in ts.extract (ps.size + 1) ts.size do
      let f ← withLocalDeclD `x (← inferType a) fun x => do mkLambdaFVars #[x] (← mkAdd' x t)
      ha ← mkEqTrans (← mkCongrArg f ha) (← mkAppM ``BitVec.add_assoc #[r.start, c, t])
      c ← mkAdd' c t
    let hac ← mkExpectedTypeHint ha (← mkEq a (← mkAdd' r.start c))
    let hr ← mkAppM ``addr_self #[r.start]
    let some hr0 := (← inferType hr).eq? | continue
    let inside ← mkLe' (← mkAdd' (← subToNat c hr0.2.2.appArg!) n) r.lenE
    let some hin ← cached S inside (proveArith S inside) | continue
    return some (hac, hr, inside, hin, r)
  return none

/-- A proof of `RangeApart a n b k`: two offsets of one base by reflection (`Sep.reflect?`, which
reads no hypothesis for them); two addresses inside two regions by their offsets, once the regions
are apart (proved once per pair, `cached`); an address that is an offset of a region's start not
known as a literal (`regionAround?`), inside it by arithmetic. -/
def apartProof? (S : Shared) (a n b k : Expr) : MetaM (Option Expr) := do
  let g ← mkFreshExprMVar (mkApp4 (mkConst ``RangeApart) a n b k)
  if ← Sep.reflect? Sep.ramInfo g.mvarId! (context := false) then
    return some (← instantiateMVars g)
  let some nv ← (evalNat n).run | return none
  let fa ← addrOf a
  let fb ← addrOf b
  let some kv ← (evalNat k).run
    | -- `b`'s bytes are of a length that is not a literal (a buffer's `w / 8 * xs.length`, which a
      -- field reads whole): inside a region of that base whose length is not a literal either,
      -- by arithmetic, once per region (recorded); the two regions apart, once per pair; `a`'s
      -- bytes inside theirs by the offsets. So a field is carried through a block's stores with
      -- two arithmetic facts in all, not three per store.
      if fa.base == fb.base then return none
      let rs ← regions
      -- `a`'s region: of its base, of a literal length, by the offsets; else one whose start is
      -- a part of `a`'s sum, by arithmetic
      let around ← match regionOf? rs fa nv with
        | some ra => do
          let inA ← insideProp fa ra n
          pure (some (fa.eq, ra.addr.eq, inA, ← mkDecideProof inA, ra))
        | none => regionAround? S rs a n
      let some (ha, hr, inA, hinA, ra) := around | return none
      for rb in rs do
        unless rb.addr.base == fb.base && rb.len.isNone do continue
        let inB ← insideProp fb rb k
        let some hinB ← cached S inB (proveArith S inB) | continue
        let some hap ← cached S (← apartProp ra rb) do proveArith S (← apartProp ra rb) | continue
        let hin := mkApp4 (mkConst ``And.intro) inA inB hinA hinB
        return some (← mkAppM ``RangeApart.of_regions
          #[ha, hr, fb.eq, rb.addr.eq, ra.low, rb.low, hap, hin])
      return none
  if fa.base == fb.base then return none
  let rs ← regions
  -- each address's region: of its base, of a literal length, by the offsets; else one whose
  -- start is a part of the address's sum, by arithmetic (`regionAround?`)
  let place (x : Expr) (fx : Addr) (len : Nat) (lenE : Expr) :
      MetaM (Option (Expr × Expr × Expr × Expr × Region)) := do
    match regionOf? rs fx len with
    | some r =>
      let p ← insideProp fx r lenE
      return some (fx.eq, r.addr.eq, p, ← mkDecideProof p, r)
    | none => regionAround? S rs x lenE
  let some (ha, hr, inA, hinA, ra) ← place a fa nv n | return none
  let some (hb, hs, inB, hinB, rb) ← place b fb kv k | return none
  let some hap ← cached S (← apartProp ra rb) do proveArith S (← apartProp ra rb) | return none
  let hin := mkApp4 (mkConst ``And.intro) inA inB hinA hinB
  return some (← mkAppM ``RangeApart.of_regions #[ha, hr, hb, hs, ra.low, rb.low, hap, hin])

/-- A proof of a side goal of the normal form (`store_disch`): a closed proposition by evaluation
(a closed comparison that fails it, such as a widening's `64 ≤ 32`, at once), two ranges apart
(`apartProof?`, else as numbers by `refine_arith`), anything else (a load outside a frame's
regions) by `refine_arith`; recorded. -/
def dischargeProp (S : Shared) (p : Expr) : MetaM (Option Expr) := do
  let p ← instantiateMVars p
  if p.hasExprMVar then return none
  cached S p do
    if let some h ← decideClosed? p then return some h
    if !p.hasFVar && (p.isAppOfArity ``LE.le 4 || p.isAppOfArity ``LT.lt 4) then return none
    if p.isAppOfArity ``RangeApart 4 then
      let args := p.getAppArgs
      if let some h ← apartProof? S args[0]! args[1]! args[2]! args[3]! then return some h
      -- as numbers: apart (`RangeApart.of_toNat`), else, when a length is not a positive literal,
      -- one of them empty or apart (a buffer that may be empty and then anywhere, a fact
      -- `n = 0 ∨ …`: `RangeApart.of_toNat_or_empty`)
      let byLemma (lem : Name) : MetaM (Option Expr) := do
        let mut f := mkAppN (mkConst lem) #[args[0]!, args[2]!, args[1]!, args[3]!]
        let mut ty ← inferType f
        for _ in [0:3] do
          let .forallE _ q b _ := ty | return none
          let some h ← cached S q (proveArith S q) | return none
          f := mkApp f h
          ty := b.instantiate1 h
        return some f
      if let some h ← byLemma ``RangeApart.of_toNat then return some h
      let positive (e : Expr) : MetaM Bool := do
        return match ← (evalNat e).run with | some v => v ≠ 0 | none => false
      if (← positive args[1]!) && (← positive args[3]!) then return none
      return ← byLemma ``RangeApart.of_toNat_or_empty
    proveArith S p

/-- `dischargeProp` as `simp`'s discharger. -/
def discharger (S : Shared) : Simp.Discharge := fun e =>
  Rust.timed "norm: side goal" (dischargeProp S e)

/-! ### Regions through stores and frames -/

/-- A frame hypothesis `RamWriteFrame o m _` whose second store is `m`. -/
def frameInto? (m : Expr) : MetaM (Option LocalDecl) := do
  for d in ← hypsWithHead ``RamWriteFrame do
    if (← instantiateMVars d.type).getArg! 1 == m then return some d
  return none

/-- The region `r` on the store `m`, from its hypothesis on an earlier store: through the stores
after it (`Readable.memStore`, `Writable.memStore`) and the frames of calls (`Readable.of_frame`,
…); recorded, so that the guards of a block's stores in order each add one step. -/
partial def regionOn (S : Shared) (r : Region) (m : Expr) : MetaM (Option Expr) := do
  if m == r.mem then return some r.hyp
  let args := r.type.getAppArgs
  let ty := mkAppN r.type.getAppFn (args.set! (if r.writable then 1 else 0) m)
  cached S ty do
    if m.isAppOfArity ``memStore 6 then
      let some h ← regionOn S r (m.getArg! 2) | return none
      let lem := if r.writable then ``Writable.memStore else ``Readable.memStore
      return some (← mkAppM lem #[h, m.getArg! 3, m.getArg! 5])
    if let some hf ← frameInto? m then
      let some h ← regionOn S r ((← instantiateMVars hf.type).getArg! 0) | return none
      let lem := if r.writable then ``Writable.of_frame else ``Readable.of_frame
      return some (← mkAppM lem #[h, hf.toExpr])
    return none

/-- How the `n` bytes at an address lie inside a region on a store: the region's hypothesis carried
to the store (`regionOn`), and the address inside it by its offset from the region's (`hin`,
decided) or, for a region of another base or length, as numbers (`h₁ h₂`, by `refine_arith`). -/
inductive Part where
  | offsets (r : Region) (h : Expr) (a : Addr) (hin : Expr)
  | bounds (r : Region) (h : Expr) (h₁ h₂ : Expr)

/-- The `n` bytes at `a` inside a region (a writable one, if `writable`) on the store `m`: one of
the address's base by the offsets, else any by arithmetic. -/
def partOf? (S : Shared) (m a n : Expr) (writable : Bool) : MetaM (Option Part) := do
  let fa ← addrOf a
  let rs ← regions
  if let some nv ← (evalNat n).run then
    if let some r := regionOf? rs fa nv writable then
      if let some h ← regionOn S r m then
        return some (.offsets r h fa (← mkDecideProof (← insideProp fa r n)))
  let an ← toNatE a
  -- the regions whose length is not a literal first (a buffer of a run-time length, which a
  -- part at a pointer inside it is found in by arithmetic alone); one of a literal length and of
  -- the address's base would have been found by the offsets
  let (same, other) := rs.partition (·.addr.base == fa.base)
  let (lits, terms) := (same ++ other).partition (·.len.isSome)
  for r in terms ++ lits do
    unless r.writable || !writable do continue
    let bn ← toNatE r.start
    let t₁ ← mkLe' bn an
    let some h₁ ← cached S t₁ (proveArith S t₁) | continue
    let t₂ ← mkLe' (← mkAdd' an n) (← mkAdd' bn r.lenE)
    let some h₂ ← cached S t₂ (proveArith S t₂) | continue
    let some h ← regionOn S r m | continue
    return some (.bounds r h h₁ h₂)
  return none

/-- A load's guard `LoadOk m a n` inside a region (`LoadOk.of_offsets`, `LoadOk.of_region`). -/
def loadProof? (S : Shared) (m a n : Expr) : MetaM (Option Expr) := do
  let readable (r : Region) (h : Expr) : MetaM Expr :=
    if r.writable then mkAppM ``Writable.readable #[h] else pure h
  match ← partOf? S m a n false with
  | some (.offsets r h fa hin) =>
    return some (← mkAppM ``LoadOk.of_offsets #[← readable r h, fa.eq, r.addr.eq, hin])
  | some (.bounds r h h₁ h₂) => return some (← mkAppM ``LoadOk.of_region #[← readable r h, h₁, h₂])
  | none => return none

/-! ### A store apart from its instruction, from the placement -/

/-- The number of elements of a list term, read off its constructors (each tail in weak head normal
form): a function's code bytes, a literal list. -/
def listLength? (e : Expr) : MetaM (Option Nat) := do
  let mut cur ← whnfD e
  let mut k := 0
  while true do
    match_expr cur with
    | List.cons _ _ tl =>
      k := k + 1
      cur ← whnfD tl
    | List.nil _ => return some k
    | _ => return none
  return none

/-- The constant a function's code is: `fc` itself, or the field it is of a structure literal
behind a definition (`F.fn.code`, with `F.fn := ⟨name, F.code, …⟩`: `F.code`). -/
partial def codeConst? (fc : Expr) : MetaM (Option Name) := do
  if let .const c [] := fc then return some c
  let .const p _ := fc.getAppFn | return none
  let some info ← getProjectionFnInfo? p | return none
  unless fc.getAppNumArgs == info.numParams + 1 do return none
  let s := fc.appArg!
  let s ← whnfCore ((← unfoldDefinition? s).getD s)
  unless s.isAppOf info.ctorName && s.getAppNumArgs > info.numParams + info.i do return none
  codeConst? (s.getArg! (info.numParams + info.i))

/-- The lifter's count of a function's code bytes: for `fc` the constant `F.code` (or `F.fn.code`,
`codeConst?`), the theorem `F.code_length : F.code.bytes.length = n` the lifter writes next to
it, `n` a numeral. `n` and a proof of `n ≤ fc.bytes.length`, which costs
the kernel nothing: the bytes were counted when the lifted module was checked. Where `fc` is not
the constant itself the proof is under `id` at the statement about `fc`, so that the kernel
unfolds `fc` to the constant once, not at each use. -/
def liftedCodeLength? (fc bytes : Expr) : MetaM (Option (Nat × Expr)) := do
  let some c ← codeConst? fc | return none
  let name := c.appendAfter "_length"
  let some info := (← getEnv).find? name | return none
  unless info.levelParams.isEmpty do return none
  let_expr Eq _ len n := info.type | return none
  let some v := n.nat? | return none
  let_expr List.length _ bs := len | return none
  let_expr X86Proofs.VM.FuncCode.bytes fc' := bs | return none
  unless fc' == mkConst c do return none
  let h := mkApp3 (mkConst ``Nat.le_of_eq) n len
    (mkApp4 (mkConst ``Eq.symm [1]) (mkConst ``Nat) len n (mkConst name))
  if fc == fc' then return some (v, h)
  let ty ← mkLe' n (← mkAppM ``List.length #[bytes])
  return some (v, mkApp2 (mkConst ``id [0]) ty h)

/-- `n ≤ fc.bytes.length`, `n` the length of the function's code bytes (a literal list): `n` and
the proof. From the lifter's theorem `code_length` where there is one (`liftedCodeLength?`: the
kernel counted the bytes once, in the lifted module); else decided by the kernel once per proof
(`cached`: a function whose lifted module states no length, or code written by hand), its
length counted once per tactic (`Shared.codeLengths`). -/
def codeLength? (S : Shared) (fc : Expr) : MetaM (Option (Nat × Expr)) := do
  let fc ← instantiateMVars fc
  let bytes ← mkAppM ``X86Proofs.VM.FuncCode.bytes #[fc]
  if let some r ← liftedCodeLength? fc bytes then return some r
  let n ← match (← S.codeLengths.get)[fc]? with
    | some n => pure n
    | none =>
      let some n ← listLength? bytes | return none
      S.codeLengths.modify (·.insert fc n)
      pure n
  let ty ← mkLe' (mkNatLit n) (← mkAppM ``List.length #[bytes])
  let some h ← cached S ty (some <$> mkDecideProof ty) | return none
  return some (n, h)

/-- `NativeMem.RegionsApart r l₁ s l₂` where one of the two regions lies inside a region of the
context whose length is not a literal (a block of a buffer, at a pointer that is a term, inside the
buffer) that is apart from the other: the block inside the buffer (two bounds) and the buffer apart
from the other region, each by `refine_arith` and recorded. The second is the fact a field over
the buffer is carried through the block's stores by (`apartProof?`), so it is proved once; and
each is far easier than the two regions' apartness at once. -/
def apartThrough? (S : Shared) (ty : Expr) : MetaM (Option Expr) := do
  unless ty.isAppOfArity ``X86Proofs.Refine.NativeMem.RegionsApart 4 do return none
  let (r, l₁, s, l₂) := (ty.getArg! 0, ty.getArg! 1, ty.getArg! 2, ty.getArg! 3)
  let rs := (← regions).filter (·.len.isNone)
  let rn ← toNatE r
  let sn ← toNatE s
  for R in rs do
    let Rn ← toNatE R.start
    -- `(x, l)` inside `R`
    let inside (xn l : Expr) : MetaM (Option (Expr × Expr)) := do
      let t₁ ← mkLe' Rn xn
      let some h₁ ← cached S t₁ (proveArith S t₁) | return none
      let t₂ ← mkLe' (← mkAdd' xn l) (← mkAdd' Rn R.lenE)
      let some h₂ ← cached S t₂ (proveArith S t₂) | return none
      return some (h₁, h₂)
    -- `s`'s region inside `R`, `r`'s apart from `R`
    if let some (h₁, h₂) ← inside sn l₂ then
      let ap := mkOr (← mkLe' (← mkAdd' rn l₁) Rn) (← mkLe' (← mkAdd' Rn R.lenE) rn)
      if let some hap ← cached S ap (proveArith S ap) then
        return some (mkAppN (mkConst ``X86Proofs.Refine.NativeMem.regionsApart_of_inside)
          #[r, l₁, s, l₂, R.start, R.lenE, hap, h₁, h₂])
    -- `r`'s region inside `R`, `s`'s apart from `R`
    if let some (h₁, h₂) ← inside rn l₁ then
      let ap := mkOr (← mkLe' (← mkAdd' sn l₂) Rn) (← mkLe' (← mkAdd' Rn R.lenE) sn)
      if let some hap ← cached S ap (proveArith S ap) then
        let h := mkAppN (mkConst ``X86Proofs.Refine.NativeMem.regionsApart_of_inside)
          #[s, l₂, r, l₁, R.start, R.lenE, hap, h₁, h₂]
        return some (mkAppN (mkConst ``X86Proofs.Refine.NativeMem.regionsApart_symm) #[s, l₂, r, l₁, h])
  return none

/-- An obligation a native memory tactic leaves (two regions apart, `NativeMem.RegionsApart`): an
assumption or `omega` (`NativeMem.closeObligation`), else `refine_arith` on the proposition (a
region at a pointer that is a term, `rsi + (i <<< 7)`, is apart from the stack by bit-vector
arithmetic); recorded, proved or not, so that the loads of a block ask once. -/
def closeNativeObligation (S : Shared) (m : MVarId) : MetaM Bool := m.withContext do
  let ty ← instantiateMVars (← m.getType)
  if (← S.unproved.get).contains ty then return false
  let p? ← cached S ty do
    let g ← mkFreshExprMVar ty
    if ← NativeMem.closeObligation g.mvarId! then return some (← instantiateMVars g)
    if let some p ← apartThrough? S ty then return some p
    let ty' ← whnfR ty
    let some p ← cached S ty' (proveArith S ty') | return none
    return some (← mkExpectedTypeHint p ty)
  match p? with
  | some p =>
    m.assign p
    return true
  | none =>
    S.unproved.modify (·.insert ty)
    return false

/-- The native memory model's session in the current context (`S.native` only): made on first use,
moved to this context after. -/
def memSession (S : Shared) : MetaM (Option NativeMem.Session) := do
  unless S.native do return none
  match ← S.mem.get with
  | some sess =>
    let sess ← sess.inContext
    S.mem.set (some sess)
    return some sess
  | none =>
    -- the code's length, which a store's apartness from its instruction needs: given as a fact,
    -- so that the native guard does not have the kernel count the bytes
    let mut facts := #[]
    for d in ← getLCtx do
      let t := (← instantiateMVars d.type).consumeMData
      if t.isAppOfArity ``X86Proofs.VM.FuncCode.Placed 3 then
        if let some (_, h) ← codeLength? S (t.getArg! 0) then facts := facts.push h
    let sess? ← NativeMem.Session.new (close := closeNativeObligation S) (facts := facts)
    S.mem.set sess?
    return sess?

/-- The address `p` as the base of placement `π` plus a literal `off` (`off` and
`p = π.base + BitVec.ofNat 64 off`): instruction `j`'s address `π.pc fc j`, its offset read off
the code's table (`Placement.pc_eq_base_add`); the base plus a literal, as the normal form writes
an address at a placement that is a variable (`addr_eq_base_add`); a literal at a placement that is
a literal structure (`place_fib := ⟨0x100000, link⟩`), by evaluation. -/
def placedOffset? (π p : Expr) : MetaM (Option (Nat × Expr)) := do
  let p ← instantiateMVars p
  let ofNat (k : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit k)
  if p.isAppOfArity ``X86Proofs.VM.Placement.pc 3 then
    unless ← withReducible (isDefEq (p.getArg! 0) π) do return none
    let get ← mkAppM ``X86Proofs.VM.NatTable.get
      #[← mkAppM ``X86Proofs.VM.FuncCode.offsets #[p.getArg! 1], p.getArg! 2]
    if get.hasFVar || get.hasMVar then return none
    let v ← withDefault (whnf get)
    let some off := v.rawNatLit? <|> (← (evalNat v).run) | return none
    let h ← mkDecideProof (← mkEq get (mkNatLit off))
    return some (off,
      ← mkAppOptM ``X86Proofs.VM.Placement.pc_eq_base_add #[π, none, none, none, h])
  let fa ← addrOf p
  if fa.base.isAppOfArity ``X86Proofs.VM.Placement.base 1 then
    unless ← withReducible (isDefEq fa.base.appArg! π) do return none
    let hc ← mkDecideProof (← mkEq fa.off (ofNat fa.val))
    return some (fa.val, ← mkAppM ``X86Proofs.VM.addr_eq_base_add #[fa.eq, hc])
  let some pv ← bvLit? p | return none
  if π.hasFVar || π.hasMVar then return none
  let v ← withDefault (whnf π)
  let_expr X86Proofs.VM.Placement.mk b _ := v | return none
  let some bv ← bvLit? (← instantiateMVars b) | return none
  let off := (pv + 2 ^ 64 - bv) % 2 ^ 64
  let base ← mkAppM ``X86Proofs.VM.Placement.base #[π]
  return some (off, ← mkDecideProof (← mkEq p (← mkAdd' base (ofNat off))))

/-- `RangeApart a n p k`, a store's bytes apart from its instruction's (the `k` bytes at `p`), from
the store's bytes missing every byte of the code `code` (`notCode`, a writable region's) and a
placement hypothesis `FuncCode.Placed fc π code` (`x86_refine`'s `hplaced`) whose code holds the
instruction's bytes: they are code bytes (`FuncCode.Placed.rangeApart`). -/
def codeApartProof? (S : Shared) (code notCode p k : Expr) : MetaM (Option Expr) := do
  let some kv ← (evalNat k).run | return none
  for d in ← hypsWithHead ``X86Proofs.VM.FuncCode.Placed do
    let ty ← instantiateMVars d.type
    let some c := ty.getAppArgs[2]? | continue
    unless c == code || (← withReducible (isDefEq c code)) do continue
    let some (off, hp) ← placedOffset? (ty.getArg! 1) p | continue
    let some (n, hn) ← codeLength? S (ty.getArg! 0) | continue
    unless off + kv ≤ n do continue
    let hk ← mkDecideProof (← mkLe' (← mkAdd' (mkNatLit off) k) (mkNatLit n))
    return some (← mkAppM ``X86Proofs.VM.FuncCode.Placed.rangeApart
      #[d.toExpr, notCode, hp, hn, hk])
  return none

/-- A store's guard `StoreOk code m a n p k` inside a writable region (`StoreOk.of_offsets`,
`StoreOk.of_region`). The apartness from the instruction: from the function's placement
(`codeApartProof?`: the instruction's bytes are code bytes, which the region misses), else as a
side goal from the facts (a writable region may lie anywhere but on the page-table entries and the
code). -/
def storeProof? (S : Shared) (m a n p k : Expr) : MetaM (Option Expr) := do
  let some part ← partOf? S m a n true | return none
  let (r, w) ← match part with
    | .offsets r h fa hin => pure (r, ← mkAppM ``Writable.of_offsets #[h, fa.eq, r.addr.eq, hin])
    | .bounds r h h₁ h₂ => pure (r, ← mkAppM ``Writable.sub #[h, h₁, h₂])
  let notCode ← mkAppM ``Writable.notCode #[w]
  let hap ← match ← codeApartProof? S (r.type.getArg! 0) notCode p k with
    | some h => pure h
    | none =>
      let some h ← dischargeProp S (← mkAppM ``RangeApart #[a, n, p, k]) | return none
      pure h
  match part with
  | .offsets r h fa hin =>
    return some (← mkAppM ``StoreOk.of_offsets #[h, fa.eq, r.addr.eq, hin, hap])
  | .bounds _ h h₁ h₂ => return some (← mkAppM ``StoreOk.of_region #[h, h₁, h₂, hap])

/-! ### The normal form -/

/-- The patterns of a load (`forwardLoad`) and of a store (`normStores`, `skipStores`), the keys
these simprocs are added under. -/
simproc_decl memLoadKeys (memLoad _ _ _) := fun _ => return .continue
simproc_decl memStoreKeys (memStore _ _ _) := fun _ => return .continue

/-- `h : a = b` for two addresses: the same term, or equal offsets of one base. -/
def sameAddr? (a b : Expr) : MetaM (Option Expr) := do
  if a == b then return some (← mkEqRefl a)
  let fa ← addrOf a
  let fb ← addrOf b
  unless fa.base == fb.base && fa.val == fb.val do return none
  return some (← mkAppM ``addr_eq_of_offsets
    #[fa.eq, fb.eq, ← mkDecideProof (← mkAppM ``Eq #[fa.off, fb.off])])

/-- A call's frame `RamWriteFrame o m _` (recorded, `introduced`) into the store `m`. -/
def callFrameInto? (m : Expr) : MetaM (Option LocalDecl) := do
  let reg ← introduced.get
  for d in ← hypsWithHead ``RamWriteFrame do
    if let some .frame := reg[d.fvarId]? then
      if (← instantiateMVars d.type).getArg! 1 == m then return some d
  return none

/-- A `w`-bit load at `b` inside the `n`-bit store of `v` at `a` (two offsets of one base, `b` the
further by `off` bytes, the load ending inside the store): `off` and `memLoad (memStore m a v) b w
= v.extractLsb' (8 * off) w`. -/
def within? (m a n v b w : Expr) (wv nv : Nat) : MetaM (Option (Nat × Expr)) := do
  let fa ← addrOf a
  let fb ← addrOf b
  unless fa.base == fb.base do return none
  let off := dist fb.val fa.val
  unless off + wv / 8 ≤ nv / 8 do return none
  let offE ← mkAppM ``BitVec.ofNat #[mkNatLit 64, mkNatLit off]
  let hoff ← mkDecideProof (← mkAppM ``Eq #[← mkAppM ``HSub.hSub #[fb.off, fa.off], offE])
  let hb ← mkAppM ``addr_add_of_offsets #[fa.eq, fb.eq, hoff]
  let hw ← mkDecideProof (← mkAppM ``Eq #[← mkAppM ``HMod.hMod #[w, mkNatLit 8], mkNatLit 0])
  let hin ← mkDecideProof (← mkLe' (← mkAdd' (mkNatLit off) (← mkAppM ``HDiv.hDiv #[w, mkNatLit 8]))
    (← mkAppM ``HDiv.hDiv #[n, mkNatLit 8]))
  let h128 ← mkDecideProof (← mkLe' n (mkNatLit 128))
  return some (off, mkAppN (mkConst ``memLoad_memStore_within)
    #[m, a, b, n, v, w, mkNatLit off, hb, hw, hin, h128])

/-! ### Read-only bytes -/

/-- The value of a closed 64-bit term, by evaluation (a load's address at a literal placement,
`π.pc code j + 7 + (π.rel32 code r).signExtend 64`). -/
def closedBv? (e : Expr) : MetaM (Option Nat) := do
  if let some v ← bvLit? e then return some v
  let e ← instantiateMVars e
  if e.hasFVar || e.hasMVar then return none
  try
    let v ← withAtLeastTransparency .default <| whnf (← mkAppM ``BitVec.toNat #[e])
    if let some n := v.rawNatLit? then return some n
    (evalNat v).run
  catch _ => return none

/-- The value of a closed natural-number term, by evaluation. -/
def closedNat? (e : Expr) : MetaM (Option Nat) := do
  let v ← withAtLeastTransparency .default <| whnf (← instantiateMVars e)
  if let some n := v.rawNatLit? then return some n
  (evalNat v).run

/-- A section's address, and its bytes' size, chunk size, base and chunks, as numbers (a literal
`Prelude.Bytes.Chunked`, as `include_chunked_bytes` writes it). -/
def sectionLit? (s : Expr) : MetaM (Option (Nat × Nat × Nat × Nat × Array Nat)) := do
  try
    let some addr ← closedBv? (← mkAppM ``ImageSection.address #[s]) | return none
    let d ← withAtLeastTransparency .default <| whnf (← mkAppM ``ImageSection.bytes #[s])
    let_expr Prelude.Bytes.Chunked.mk size chunkSize chunks base := d | return none
    let some size ← closedNat? size | return none
    let some chunkSize ← closedNat? chunkSize | return none
    let some base ← closedNat? base | return none
    let arr ← whnfD chunks
    let mut l ← match_expr arr with
      | Array.mk _ l => pure l
      | List.toArray _ l => pure l
      | _ => return none
    let mut out := #[]
    repeat
      l ← whnfD l
      let_expr List.cons _ hd tl := l | break
      let some c ← closedNat? hd | return none
      out := out.push c
      l := tl
    return some (addr, size, chunkSize, base, out)
  catch _ => return none

/-- The `n` bytes at `a` inside a writable region on the store `m` (`partOf?`): `Writable code m a
n`. -/
def writablePart? (S : Shared) (m a n : Expr) : MetaM (Option Expr) := do
  match ← partOf? S m a n true with
  | some (.offsets r h fa hin) =>
    return some (← mkAppM ``Writable.of_offsets #[h, fa.eq, r.addr.eq, hin])
  | some (.bounds _ h h₁ h₂) => return some (← mkAppM ``Writable.sub #[h, h₁, h₂])
  | none => return none

/-- `ReadOnlyAt s code m` (a layout's `readOnly s` atom) on the store `m`: a hypothesis on `m`
itself (an atom of the location, a callee's done atom), else on an earlier store, carried through
each store after it, each inside a writable region, which misses the code (`ReadOnlyAt.memStore`);
recorded. -/
partial def readOnlyOn (S : Shared) (s m : Expr) : MetaM (Option Expr) := do
  let mut code? : Option Expr := none
  for d in ← hypsWithHead ``ReadOnlyAt do
    let t ← instantiateMVars d.type
    unless t.getArg! 0 == s do continue
    if t.getArg! 2 == m then return some d.toExpr
    code? := some (t.getArg! 1)
  let some code := code? | return none
  unless m.isAppOfArity ``memStore 6 do return none
  cached S (mkApp3 (mkConst ``ReadOnlyAt) s code m) do
    let (inner, a, n, v) := (m.getArg! 2, m.getArg! 3, m.getArg! 4, m.getArg! 5)
    let some nv ← (evalNat n).run | return none
    let some h ← readOnlyOn S s inner | return none
    let some hw ← writablePart? S inner a (mkNatLit (nv / 8)) | return none
    return some (← mkAppM ``ReadOnlyAt.memStore #[h, v, hw])

/-- `Eq.refl true`: the proof of a `Bool` side condition the kernel evaluates. -/
def reflTrue : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- The value `v` of a closed 64-bit term `e` and a proof of `e = BitVec.ofNat 64 v`, recorded
(`Shared.closed`): a sum's from its terms' (`NativeMem.closed_add`), any other term's by
evaluation (`closedBv?`, the proof by `decide`). A load's address through a relocation is
`pc + len + sext (rel32 …)` at its guard and `literal + sext (rel32 …)` in the normal form: its
terms are evaluated once, here (some milliseconds for a relocation's field) and by the kernel. -/
partial def closedAddr? (S : Shared) (e : Expr) : MetaM (Option (Nat × Expr)) := do
  let e ← instantiateMVars e
  if e.hasFVar || e.hasMVar then return none
  if let some r := (← S.closed.get)[e]? then return r
  let ofNat (v : Nat) := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit v)
  let r ← do
    if e.isAppOfArity ``HAdd.hAdd 6 && (e.getArg! 0).isAppOfArity ``BitVec 1 &&
        (← bvLit? e).isNone then
      let (x, y) := (e.appFn!.appArg!, e.appArg!)
      match ← closedAddr? S x, ← closedAddr? S y with
      | some (xv, hx), some (yv, hy) =>
        let v := (xv + yv) % 2 ^ 64
        pure (some (v, mkAppN (mkConst ``X86Proofs.Refine.NativeMem.closed_add)
          #[x, y, mkNatLit xv, mkNatLit yv, mkNatLit v, hx, hy, reflTrue]))
      | _, _ => pure none
    else
      match ← closedBv? e with
      | some v => pure (some (v, ← mkDecideProof (← mkEq e (ofNat v))))
      | none => pure none
  S.closed.modify (·.insert e r)
  return r

/-- `sectionLit?`, recorded (`Shared.sections`). -/
def sectionOf? (S : Shared) (s : Expr) : MetaM (Option (Nat × Nat × Nat × Nat × Array Nat)) := do
  if s.hasFVar || s.hasMVar then return ← sectionLit? s
  if let some r := (← S.sections.get)[s]? then return r
  let r ← sectionLit? s
  S.sections.modify (·.insert s r)
  return r

/-- A load's guard `LoadOk m a n` inside a section a `readOnly` atom names (its address a closed
term), the atom carried to `m` (`readOnlyOn`): `NativeMem.readOnly_loadOk`, from the address's
value (`closedFact?`), the bounds in one evaluation on numbers. -/
def readOnlyLoadOk? (S : Shared) (m a n : Expr) : MetaM (Option Expr) := do
  let some nv ← (evalNat n).run | return none
  let hyps ← hypsWithHead ``ReadOnlyAt
  if hyps.isEmpty then return none
  let some (av, ha) ← closedAddr? S a | return none
  for d in hyps do
    let t ← instantiateMVars d.type
    let s := t.getArg! 0
    let some (addr, size, chunkSize, _, _) ← sectionOf? S s | continue
    unless addr ≤ av && av + nv ≤ addr + size && nv ≤ chunkSize && av + nv ≤ 2 ^ 32 do continue
    let some h ← readOnlyOn S s m | continue
    return some (mkAppN (mkConst ``X86Proofs.Refine.NativeMem.readOnly_loadOk)
      #[s, t.getArg! 1, m, h, a, mkNatLit av, mkNatLit (av - addr), n, ha, reflTrue])
  return none

/-- The byte at index `i` of chunked bytes (`Prelude.Bytes.Chunked.get?`). -/
def chunkedByte (chunkSize base : Nat) (chunks : Array Nat) (i : Nat) : Nat :=
  let p := base + i
  (chunks.getD (p / chunkSize) 0 >>> (8 * (p % chunkSize))) % 256

/-- A load of `w` bits at `b` from the store `m` inside a section a `readOnly` atom names: its
address a closed term inside the section, the atom carried to `m` (`readOnlyOn`), the value the
section's bytes there, as a literal (`ReadOnlyAt.memLoad`, the bytes compared by the kernel). -/
def readOnlyLoad? (S : Shared) (m b w : Expr) (wv : Nat) : MetaM (Option (Expr × Expr)) := do
  if wv == 0 || wv % 8 != 0 then return none
  let hyps ← hypsWithHead ``ReadOnlyAt
  if hyps.isEmpty then return none
  let some (bv, hb) ← closedAddr? S b | return none
  let mut seen : Array Expr := #[]
  for d in hyps do
    let t ← instantiateMVars d.type
    let s := t.getArg! 0
    if seen.contains s then continue
    seen := seen.push s
    let some (addr, size, chunkSize, base, chunks) ← sectionOf? S s | continue
    unless addr ≤ bv && bv + wv / 8 ≤ addr + size && wv / 8 ≤ chunkSize do continue
    let some h ← readOnlyOn S s m | continue
    let off := bv - addr
    let v := (List.range (wv / 8)).foldl
      (fun acc j => acc + (chunkedByte chunkSize base chunks (off + j) <<< (8 * j))) 0
    -- the literal as the normal form writes one (`OfNat.ofNat`, not `BitVec.ofNat`, which the
    -- normal form turns into a cast)
    let vE := mkApp3 (mkConst ``OfNat.ofNat [Level.zero]) (mkApp (mkConst ``BitVec) w)
      (mkRawNatLit v) (mkApp2 (mkConst ``BitVec.instOfNat) w (mkRawNatLit v))
    -- the section's bytes compared and the bounds checked by the kernel, in one evaluation
    let q := mkAppN (mkConst ``X86Proofs.Refine.NativeMem.readOnly_memLoad)
      #[s, t.getArg! 1, m, h, b, mkNatLit bv, mkNatLit off, w, vE, hb, reflTrue]
    return some (vE, q)
  return none

/-! ### Fields

A `.field F` atom (`Refine/Field.lean`) is carried as a load of its read regions would be read: past
a store whose bytes miss each of them (`RangeApart`, by `dischargeProp`: offsets of one base, two
regions apart, else arithmetic), past a write frame whose regions each lies outside (`Outside`, by
`dischargeProp`, else `refine_regions`). -/

/-- The number of elements of a closed list (a table's), its cells' heads by evaluation. -/
def closedListLength? (l : Expr) : MetaM (Option Nat) := do
  if l.hasFVar || l.hasMVar then return none
  let mut cur := l
  let mut n := 0
  for _ in [0:100000] do
    let c ← withDefault (whnf cur)
    match_expr c with
    | List.nil _ => return some n
    | List.cons _ _ t =>
      n := n + 1
      cur := t
    | _ => return none
  return none

/-- The value of a number term with the lengths of closed lists in it evaluated (`64 / 8 *
RC.length`, a table's bytes, which `evalNat` and `whnf` do not reduce). -/
def evalNatWithLengths? (e : Expr) : MetaM (Option Nat) := do
  let e' ← Meta.transform e (post := fun x => do
    if x.isAppOfArity ``List.length 2 && !x.hasFVar && !x.hasMVar then
      if let some n ← closedListLength? x.appArg! then return .done (mkNatLit n)
    return .continue)
  if e' == e then return none
  (evalNat e').run

/-- The read regions of a field `F` (`Field.reads F` unfolded to a literal list), each as its start,
its size (a literal where it evaluates to one) and, for a region `⟨b.toNat, k⟩`, the address `b`. -/
def fieldReads? (F : Expr) : MetaM (Option (Array (Expr × Expr × Option Expr))) := do
  try
    let mut l ← whnfD (← mkAppM ``Field.reads #[F])
    let mut out := #[]
    repeat
      if l.isAppOfArity ``List.nil 1 then return some out
      unless l.isAppOfArity ``List.cons 3 do return none
      let r ← whnfD (l.getArg! 1)
      unless r.isAppOfArity ``MemoryRegion.mk 2 do return none
      let s ← instantiateMVars (r.getArg! 0)
      let k := r.getArg! 1
      let k ← match ← (evalNat k).run with
        | some v => pure (mkNatLit v)
        | none =>
          match ← closedNat? k with
          | some v => pure (mkNatLit v)
          | none => pure ((← evalNatWithLengths? k).map mkNatLit |>.getD k)
      out := out.push (s, k, if s.isAppOfArity ``BitVec.toNat 2 then some s.appArg! else none)
      l ← whnfD (l.getArg! 2)
    return none
  catch _ => return none

/-- `ReadsMiss reads a n` for the field's read regions `regs` (`fieldReads?`): the `n` bytes at `a`
miss each, `RangeApart` by `dischargeProp`. -/
def readsMissProof? (S : Shared) (regs : Array (Expr × Expr × Option Expr)) (a nE : Expr) :
    MetaM (Option Expr) := do
  let mut p ← mkAppM ``ReadsMiss.nil #[a, nE]
  for (s, k, b?) in regs.reverse do
    let b := b?.getD (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) s)
    let some h ← Rust.timed "field: a store apart from its reads"
      (dischargeProp S (mkApp4 (mkConst ``RangeApart) a nE b k)) | return none
    p ← mkAppM (if b?.isSome then ``ReadsMiss.cons_toNat else ``ReadsMiss.cons) #[h, p]
  return some p

/-- `Outside regions b k`: by `dischargeProp` (`refine_arith`), else by `refine_regions`;
recorded. -/
def outsideProof? (S : Shared) (ty : Expr) : TacticM (Option Expr) := do
  if let some h ← dischargeProp S ty then return some h
  let g ← mkFreshExprSyntheticOpaqueMVar ty
  unless ← tryClose g.mvarId! (evalTactic (← `(tactic| refine_regions [$(S.lemmas),*]))) do
    return none
  let p ← instantiateMVars g
  unless p.hasMVar do
    S.proofs.modify (·.insert ty (p, ((CollectFVars.main p) {}).fvarIds))
  return some p

/-- `ReadsOutside regions reads` for the field's read regions `regs` (`fieldReads?`): each outside
the frame's `regions` (`outsideProof?`), else, of a length that is not a positive literal, empty or
outside them (a list that may be empty, and then anywhere: a fact `n = 0 ∨ …`), by
`dischargeProp`. -/
def readsOutsideProof? (S : Shared) (regs : Array (Expr × Expr × Option Expr)) (regions : Expr) :
    TacticM (Option Expr) := do
  let mut p ← mkAppM ``ReadsOutside.nil #[regions]
  for (s, k, b?) in regs.reverse do
    let b := b?.getD (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) s)
    let out := mkApp3 (mkConst ``Outside) regions b k
    if let some h ← outsideProof? S out then
      p ← mkAppM (if b?.isSome then ``ReadsOutside.cons_toNat else ``ReadsOutside.cons) #[h, p]
      continue
    if let some v ← (evalNat k).run then
      if v ≠ 0 then return none
    let some h ← dischargeProp S (mkOr (← mkEq k (mkNatLit 0)) out) | return none
    p ← mkAppM (if b?.isSome then ``ReadsOutside.cons_toNat_or_empty
      else ``ReadsOutside.cons_or_empty) #[h, p]
  return some p

/-- `F.holds m` (a `.field F` atom) on the store `m`: a hypothesis on `m` itself (an atom of the
location, a callee's done atom), else on an earlier store, carried through each store after it
whose bytes miss the field's read regions (`Field.memStore`; a copy's, `Field.memCopy`: a copy is
opaque, to the kernel too) and each write frame into it (a call's, `RamWriteFrame o m regions`)
whose regions they lie outside (`Field.produce`); recorded. A field is
recognized by its head `Field.holds`: one written as a structure instance reduces to its
proposition, which is then an ordinary fact. -/
partial def fieldOn (S : Shared) (F m : Expr) : TacticM (Option Expr) := do
  let holdsTy (m : Expr) := mkApp2 (mkConst ``Field.holds) F m
  -- a hypothesis on `m`, or the proof recorded
  let known (m : Expr) : TacticM (Option Expr) := do
    for d in ← hypsWithHead ``Field.holds do
      let t ← instantiateMVars d.type
      unless t.isAppOfArity ``Field.holds 2 && t.getArg! 1 == m do continue
      if ← withReducible (isDefEq (t.getArg! 0) F) then return some d.toExpr
    if let some (p, fvs) := (← S.proofs.get)[holdsTy m]? then
      if fvs.all (← getLCtx).contains then return some p
    return none
  if let some p ← known m then return some p
  let some regs ← fieldReads? F | return none
  -- the stores of `m`, down to a memory the field is known on (or one that is not a store): a
  -- loop, and one pass over the proofs for their free variables (a block's stores are hundreds,
  -- and each one's proof holds the ones below it)
  let mut stores : Array (Expr × Expr × Expr × Expr × Expr) := #[]
  let mut cur := m
  let mut base? : Option Expr := none
  repeat
    if !stores.isEmpty then
      if let some p ← known cur then
        base? := some p
        break
    unless cur.isAppOfArity ``memStore 6 do break
    let n := cur.getArg! 4
    let nb ← match ← (evalNat n).run with
      | some nv => pure (mkNatLit (nv / 8))
      | none => mkAppM ``HDiv.hDiv #[n, mkNatLit 8]
    stores := stores.push (cur, cur.getArg! 3, n, nb, cur.getArg! 5)
    cur := cur.getArg! 2
  if !stores.isEmpty then
    let base ← match base? with
      | some p => pure p
      | none =>
        let some p ← fieldOn S F cur | return none
        pure p
    let mut p := base
    let mut inner := cur
    let mut fvs : CollectFVars.State := CollectFVars.main p {}
    for (mem, a, n, nb, v) in stores.reverse do
      let some hm ← readsMissProof? S regs a nb | return none
      -- `Field.memStore F (m := inner) h (a := a) (n := n) v hm`
      p := mkAppN (mkConst ``Field.memStore) #[F, inner, p, a, n, v, hm]
      fvs := CollectFVars.main hm (CollectFVars.main v (CollectFVars.main a fvs))
      S.proofs.modify (·.insert (holdsTy mem) (p, fvs.fvarIds))
      inner := mem
    return some p
  let ty := holdsTy m
  let p? ← do
    if m.isAppOfArity ``Lift.memCopy 4 then
      -- a copy, `memCopy m₀ dst src len`: its `len` bytes at `dst` (a literal where it is one)
      let some h ← fieldOn S F (m.getArg! 0) | pure none
      let len := m.getArg! 3
      let nb := match ← (evalNat len).run with
        | some l => mkNatLit l
        | none => len
      let some hm ← readsMissProof? S regs (m.getArg! 1) nb | pure none
      pure (some (← mkAppM ``Field.memCopy #[F, h, m.getArg! 1, m.getArg! 2, hm]))
    else if let some hf ← frameInto? m then
      let t ← instantiateMVars hf.type
      if t.getArg! 0 == m then pure none else
      let some h ← fieldOn S F (t.getArg! 0) | pure none
      let some ho ← readsOutsideProof? S regs (t.getArg! 2) | pure none
      pure (some (← mkAppM ``Field.produce #[F, h, hf.toExpr, ho]))
    else pure none
  let some p := p? | return none
  let p ← instantiateMVars p
  unless p.hasMVar do
    S.proofs.modify (·.insert ty (p, ((CollectFVars.main p) {}).fvarIds))
  return some p

/-! ### Words at any count and index -/

/-- The value of a literal number or 64-bit vector. -/
def litValue? (e : Expr) : MetaM (Option Nat) := do
  if let some v ← getNatValue? e then return some v
  bvLit? e

/-- `x` of a 64-bit `x * k`, `k * x` or `x <<< s` (`2 ^ s = k`), for the literal `k`. -/
def scaledBy? (e : Expr) (k : Nat) : MetaM (Option Expr) := do
  if e.isAppOfArity ``HMul.hMul 6 then
    let (x, y) := (e.appFn!.appArg!, e.appArg!)
    if (← bvLit? y) == some k then return some x
    if (← bvLit? x) == some k then return some y
  if e.isAppOfArity ``HShiftLeft.hShiftLeft 6 then
    if let some s ← litValue? e.appArg! then
      if 2 ^ s == k then return some e.appFn!.appArg!
  return none

/-- The index `i` of the word of `k` bytes at the address `b`, of words at `base`, and
`hb : b = base + ofNat (k * i)` (`base + ofNat i` for bytes, `k = 1`): `b` is `base`, `base + e`,
or (unless `symbolic`) an offset at a literal distance from `base` of the same base (`addrOf`), and
`i` is the offset `e` over `k`: a literal's value, the `j` of `ofNat (k * j)`, the `x.toNat` of
`x * k`, `k * x` or `x <<< s` (`scaledBy?`), else `e.toNat` (bytes) or `e.toNat / k`; the offset's
equation by evaluation or `refine_arith` (recorded). With `symbolic`, a literal offset is not read:
words at a literal count have an equation of their own per word (`introAtoms`). -/
def wordIndex? (S : Shared) (base b : Expr) (k : Nat) (symbolic : Bool) :
    MetaM (Option (Expr × Expr)) := do
  let hb0? : Option Expr ← do
    if b == base then
      if symbolic then pure none else pure (some (← mkAppM ``addr_self #[b]))
    else if b.isAppOfArity ``HAdd.hAdd 6 && b.appFn!.appArg! == base then
      if symbolic && (← bvLit? b.appArg!).isSome then pure none else pure (some (← mkEqRefl b))
    else if symbolic then pure none
    else
      let fb ← addrOf b
      let fa ← addrOf base
      if fa.base != fb.base then pure none
      else
        let offE := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit (dist fb.val fa.val))
        let hoff ← mkDecideProof (← mkEq (← mkAppM ``HSub.hSub #[fb.off, fa.off]) offE)
        pure (some (← mkAppM ``addr_add_of_offsets #[fa.eq, fb.eq, hoff]))
  let some hb0 := hb0? | return none
  let some (_, _, rhs) := (← instantiateMVars (← inferType hb0)).eq? | return none
  let e := rhs.appArg!
  let lit ← bvLit? e
  if symbolic && lit.isSome then return none
  let i? : Option Expr ← match lit with
    | some v => pure (if v % k == 0 then some (mkNatLit (v / k)) else none)
    | none =>
      if e.isAppOfArity ``BitVec.ofNat 2 then
        let t := e.appArg!
        if k == 1 then pure (some t)
        else if t.isAppOfArity ``HMul.hMul 6 && (← getNatValue? t.appFn!.appArg!) == some k then
          pure (some t.appArg!)
        else pure (some (← mkAppM ``HDiv.hDiv #[t, mkNatLit k]))
      else if let some x ← scaledBy? e k then pure (some (← toNatE x))
      else if k == 1 then pure (some (← toNatE e))
      else pure (some (← mkAppM ``HDiv.hDiv #[← toNatE e, mkNatLit k]))
  let some i := i? | return none
  let off ← if k == 1 then pure i else mkAppM ``HMul.hMul #[mkNatLit k, i]
  let c := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) off
  let heTy ← mkEq e c
  let he? ← if e == c then pure (some (← mkEqRefl e)) else
    match ← decideClosed? heTy with
    | some h => pure (some h)
    | none => cached S heTy (proveArith S heTy)
  let some he := he? | return none
  return some (i, ← mkAppM ``addr_add_congr #[hb0, he])

/-- A load of `wv` bits at `b` from the store `m` that holds words of `wv` bits (a `WordsAt`
hypothesis on `m`, at any count): the word at its index (`wordIndex?`), `vals[i]`, once `i < n`
holds, by evaluation or `refine_arith` (recorded); the value and `memLoad m b w = vals[i]`
(`WordsAt.memLoad_of_eq`). Words at a literal count are read here only at an offset that is not
a literal: their equations per word (`introAtoms`) read the others. -/
def wordsLoad? (S : Shared) (m b : Expr) (wv : Nat) : MetaM (Option (Expr × Expr)) := do
  if wv == 0 || wv % 8 != 0 then return none
  let k := wv / 8
  for d in ← hypsWithHead ``WordsAt do
    let t ← instantiateMVars d.type
    unless t.getAppNumArgs == 5 && t.getArg! 0 == m do continue
    unless (← (evalNat (t.getArg! 2)).run) == some wv do continue
    let nE := t.getArg! 3
    let some (i, hb) ← wordIndex? S (t.getArg! 1) b k nE.nat?.isSome | continue
    let ltTy ← mkAppM ``LT.lt #[i, nE]
    let hi? ← match ← decideClosed? ltTy with
      | some h => pure (some h)
      | none => cached S ltTy (proveArith S ltTy)
    let some hi := hi? | continue
    let hk ← mkDecideProof (← mkEq (← mkAppM ``HDiv.hDiv #[t.getArg! 2, mkNatLit 8]) (mkNatLit k))
    let lem := if k == 1 then ``WordsAt.memLoad_of_eq_one else ``WordsAt.memLoad_of_eq
    let q ← mkAppM lem #[d.toExpr, hi, hk, hb]
    let some (_, _, v) := (← instantiateMVars (← inferType q)).eq? | continue
    return some (v, q)
  return none

/-- Readers of a load from a store that holds no stored value of it, tried after `wordsLoad?`, in
order: `reader S m b w wv`, for the load `memLoad m b w` of `wv` bits, returns its value and a
proof of `memLoad m b w = value`. Another module registers one for its own facts about memory
(`Uir/Refine/Tactic.lean`: a list of words, `Uir.ListAt`) in an `initialize` block. -/
initialize loadReaders :
    IO.Ref (Array (Shared → Expr → Expr → Expr → Nat → MetaM (Option (Expr × Expr)))) ← IO.mkRef #[]

/-- `memLoad m b w` read through the stores of `m`, in one step: each store apart from it skipped
(`memLoad_memStore_of_rangeApart`, the apartness by `dischargeProp`, recorded), and each copy or fill
(`memLoad_memCopy_of_rangeApart`, `memLoad_memFill_of_rangeApart`), each call's frame
whose regions it lies outside (`RamWriteFrame.memLoad_eq`), down to the store that wrote it, whose
value it is (`memLoad_memStore_eq`) or, for a narrower load inside it, whose bits there it is
(`within?`), or to one it cannot pass; there, a load of words a `WordsAt` hypothesis holds of that
store, at a run-time count or index, is the word (`wordsLoad?`). A loop: `simp` would visit the load
again after each store, as deep as the stores are many. Each apartness is a side goal of the two
addresses alone (in the normal form: `simp` visits them first), never of the stored values, recorded
per pair (`dischargeProp`). -/
def forwardLoad (S : Shared) : Simp.Simproc := fun e => do
  unless e.isAppOfArity ``memLoad 5 do return .continue
  let args := e.getAppArgs
  let (b, w) := (args[3]!, args[4]!)
  let some wv ← (evalNat w).run | return .continue
  if let some (v, q) ← Rust.timed "norm: read-only load" (readOnlyLoad? S args[2]! b w wv) then
    return .visit { expr := v, proof? := q }
  let ty ← inferType e
  let load (m : Expr) := mkAppN (mkConst ``memLoad) #[args[0]!, args[1]!, m, b, w]
  let trans (p? : Option Expr) (lhs rhs : Expr) (q : Expr) : Expr := match p? with
    | none => q
    | some p => mkApp6 (mkConst ``Eq.trans [Level.one]) ty e lhs rhs p q
  let mut cur := args[2]!
  let mut proof? : Option Expr := none
  repeat
    if cur.isAppOfArity ``memStore 6 then
      let (m', a, n, v) := (cur.getArg! 2, cur.getArg! 3, cur.getArg! 4, cur.getArg! 5)
      let some nv ← (evalNat n).run | break
      if nv == wv then
        if let some hab ← sameAddr? a b then
          let h8 ← mkDecideProof
            (← mkAppM ``Eq #[← mkAppM ``HMod.hMod #[n, mkNatLit 8], mkNatLit 0])
          let h128 ← mkDecideProof (← mkLe' n (mkNatLit 128))
          let q := mkAppN (mkConst ``memLoad_memStore_eq) #[m', a, b, n, v, hab, h8, h128]
          return .visit { expr := v, proof? := trans proof? (load cur) v q }
      else if wv < nv && nv ≤ 128 && wv % 8 == 0 then
        if let some (off, q) ← within? m' a n v b w wv nv then
          let x := mkApp4 (mkConst ``BitVec.extractLsb') n (mkNatLit (8 * off)) w v
          return .visit { expr := x, proof? := trans proof? (load cur) x q }
      let some hap ← Rust.timed "norm: a store apart from a load (Lean)" (dischargeProp S
          (mkApp4 (mkConst ``RangeApart) a (mkNatLit (nv / 8)) b (mkNatLit (wv / 8)))) | break
      let q := mkAppN (mkConst ``memLoad_memStore_of_rangeApart) #[m', a, b, n, v, w, hap]
      proof? := some (trans proof? (load cur) (load m') q)
      cur := m'
    else if cur.isAppOfArity ``Lift.memCopy 4 || cur.isAppOfArity ``Lift.memFill 5 then
      -- a copy or a fill (irreducible, `Lift/Rep.lean`) apart from the load: skipped by its lemma
      let copy := cur.isAppOfArity ``Lift.memCopy 4
      let (m', dst) := if copy then (cur.getArg! 0, cur.getArg! 1) else (cur.getArg! 1, cur.getArg! 2)
      let bytes ← if copy then pure (cur.getArg! 3) else
        mkAppM ``HDiv.hDiv #[← mkAppM ``HMul.hMul #[cur.getArg! 0, cur.getArg! 4], mkNatLit 8]
      let bytes := match ← (evalNat bytes).run with
        | some nb => mkNatLit nb
        | none => bytes
      let some hap ← dischargeProp S
          (mkApp4 (mkConst ``RangeApart) dst bytes b (mkNatLit (wv / 8))) | break
      let q := if copy then
          mkAppN (mkConst ``Lift.memLoad_memCopy_of_rangeApart)
            #[m', dst, cur.getArg! 2, b, cur.getArg! 3, w, hap]
        else
          mkAppN (mkConst ``Lift.memLoad_memFill_of_rangeApart)
            #[cur.getArg! 0, m', dst, cur.getArg! 3, cur.getArg! 4, b, w, hap]
      proof? := some (trans proof? (load cur) (load m') q)
      cur := m'
    else if let some hf ← callFrameInto? cur then
      let t ← instantiateMVars hf.type
      let (o, regs) := (t.getArg! 0, t.getArg! 2)
      let some hout ← dischargeProp S (mkApp3 (mkConst ``Outside) regs b (mkNatLit (wv / 8)))
        | break
      let q := mkAppN (mkConst ``RamWriteFrame.memLoad_eq) #[o, cur, regs, hf.toExpr, b, w, hout]
      proof? := some (trans proof? (load cur) (load o) q)
      cur := o
    else break
  if let some (v, q) ← Rust.timed "norm: words load" (wordsLoad? S cur b wv) then
    return .visit { expr := v, proof? := trans proof? (load cur) v q }
  for reader in ← loadReaders.get do
    if let some (v, q) ← Rust.timed "norm: a registered reader" (reader S cur b w wv) then
      return .visit { expr := v, proof? := trans proof? (load cur) v q }
  match proof? with
  | none => return .continue
  | some p => return .visit { expr := load cur, proof? := p }

/-- A store is not simplified: `simp` does not descend into it (a block's store is as deep as its
stores are many), and `forwardLoad` reads the loads of it. -/
def skipStores : Simp.Simproc := fun e => return .done { expr := e }

/-- `skipStores` as simprocs. -/
def skipStoresProcs : MetaM Simp.Simprocs := do
  let some keys ← Simp.getSimprocDeclKeys? ``memStoreKeys | throwError "skipStores"
  return ({} : Simp.Simprocs).addCore keys ``memStoreKeys false (.inl skipStores)

/-- In the normal form, a store chain with each store's address simplified, from the innermost
(a pointer reloaded from the stack is read, so that the store is found apart or at an atom's
address), its values left (a load of one is read by `forwardLoad`, then simplified). Each store of
the chain is recorded as it is done (`Shared.stores`, with its proof's free variables), so that a
chain is walked once in a run however many goals read it, and `simp` does not descend into it (as
deep as its stores are many). -/
def normStores (S : Shared) : Simp.Simproc := fun e => do
  unless e.isAppOfArity ``memStore 6 do return .continue
  let lctx ← getLCtx
  let stores ← S.stores.get
  let mut chain : Array Expr := #[]
  let mut cur := e
  let mut r : Simp.Result := { expr := e }
  let mut fvs : Array FVarId := #[]
  repeat
    if let some (c, cfvs) := stores[cur]? then
      if cfvs.all lctx.contains then
        (r, fvs) := (c, cfvs)
        break
    unless cur.isAppOfArity ``memStore 6 do
      r := { expr := cur }
      break
    chain := chain.push cur
    cur := cur.getArg! 2
  for st in chain.reverse do
    let args := st.getAppArgs
    let ra ← Simp.simp args[3]!
    let f := mkApp2 st.getAppFn args[0]! args[1]!
    let rm ← Simp.mkCongrArg f r
    let rs ← Simp.mkCongr rm ra
    r ← Simp.mkCongrFun (← Simp.mkCongrFun rs args[4]!) args[5]!
    let used := ra.proof?.elim {} (CollectFVars.main · {}) |> CollectFVars.main ra.expr
    fvs := used.fvarIds.foldl (fun fvs x => if fvs.contains x then fvs else fvs.push x) fvs
    S.stores.modify (·.insert st (r, fvs))
  return .done r

/-- `g`'s goal (or its hypotheses `hs`, if any) simplified with the simp set `set` (`S.layout`,
`S.words`, `S.resume`: the layout read, the relations unfolded), not descending into stores: the
goal left, or `none` if it closed. -/
def simpShallow (set : Simp.Context × Simp.SimprocsArray) (g : MVarId) (hs : Array FVarId := #[]) :
    MetaM (Option MVarId) := g.withContext do
  let (r, _) ← simpGoal g set.1 (set.2.push (← skipStoresProcs)) (simplifyTarget := hs.isEmpty)
    (fvarIdsToSimp := hs)
  return r.map (·.2)

/-- The bit-vector and store terms the atoms goal `Atom.All code args mem atoms` holds as values:
each register's bits (the arguments of an element of the literal `args`), the store, and the fields
of a parameter structure the atoms are applied to (the UIR's values). -/
def atomValues (ty : Expr) : MetaM (Array Expr) := do
  unless ty.isAppOfArity ``Atom.All 4 do return #[]
  -- a projection of a literal structure (`l.arguments`, `l.store` of the location) is its field
  let field (e : Expr) : MetaM Expr := do
    let .const fn _ := e.getAppFn | return e
    let some info ← getProjectionFnInfo? fn | return e
    unless e.getAppNumArgs == info.numParams + 1 do return e
    let s := e.appArg!
    unless ← isConstructorApp s do return e
    return s.getArg! (info.numParams + info.i)
  let (args, mem, atoms) := (← field (ty.getArg! 1), ← field (ty.getArg! 2), ty.getArg! 3)
  let mut out : Array Expr := #[]
  let mut seen : Std.HashSet Expr := {}
  let mut cands : Array Expr := #[mem]
  for e in (← Eval.vectorElements? args).getD #[] do
    cands := cands ++ e.getAppArgs
  for q in atoms.getAppArgs do
    if (← isConstructorApp q) then cands := cands ++ q.getAppArgs
  for a in cands do
    unless a.isApp && a.hasFVar && !a.hasLooseBVars && !seen.contains a do continue
    let t ← inferType a
    unless t.isConstOf ``Ram || (← whnfR t).isAppOfArity ``BitVec 1 do continue
    seen := seen.insert a
    out := out.push a
  return out

/-- `simpShallow` of the atoms goal `g` (`Atom.All code args mem atoms`) with its values
(`atomValues`) as local variables, put back in the result and its proof. Reading the layout unfolds
the atoms and reads the registers; it rewrites nothing inside a value, but matching a lemma against
`Atom.All code args mem _` assigns `args` and `mem`, each assignment checked over the whole term,
at each of the atoms' steps, and the result is visited again. -/
def simpAtoms (set : Simp.Context × Simp.SimprocsArray) (g : MVarId) : MetaM (Option MVarId) :=
    g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let parts ← atomValues ty.consumeMData
  if parts.isEmpty then return ← simpShallow set g
  let index : Std.HashMap Expr Nat := parts.zipIdx.foldl (fun m (e, i) => m.insert e i) {}
  let types ← parts.mapM inferType
  let r ← withLocalDeclsDND (types.map (`part, ·)) fun fvars => do
    let ty' := ty.replace fun e => index[e]?.map (fvars[·]!)
    let (r, _) ← Lean.Meta.simp ty' set.1 (set.2.push (← skipStoresProcs))
    let back (e : Expr) : MetaM Expr := return (← instantiateMVars e).replaceFVars fvars parts
    return ({ expr := ← back r.expr, proof? := ← r.proof?.mapM back } : Simp.Result)
  if r.expr.isTrue then
    g.assign (← mkOfEqTrue (← r.getProof))
    return none
  return some (← applySimpResultToTarget g ty r)

/-- `refine_norm`'s simp context in the current context: `S.norm` with the recorded equations
(`introduced`); rebuilt, and the stores recorded in the normal form forgotten, when they change. -/
def normContext (S : Shared) : MetaM Simp.Context := do
  let reg ← introduced.get
  let mut hs : Array (LocalDecl × Role) := #[]
  for d in ← getLCtx do
    if let some role := reg[d.fvarId]? then hs := hs.push (d, role)
  let ids := hs.map (·.1.fvarId)
  let (ids', ctx?) ← S.normCache.get
  if let some ctx := ctx? then
    if ids' == ids then return ctx
  let mut extra : SimpTheorems := {}
  for (d, role) in hs do
    match role with
    | .rewrite =>
      let ty ← instantiateMVars d.type
      if ty.isAppOfArity ``Eq 3 then
        extra ← extra.add (.fvar d.fvarId) #[] d.toExpr
        -- a `low` atom of a register the location holds as `⟨n, x⟩`, `Value.get w ⟨n, x⟩ = v`: the
        -- normal form reads the register's low bits as `x.setWidth w` (`Value.get_mk_setWidth`),
        -- so the equation rewrites that term too
        let lhs := ty.getArg! 1
        if lhs.isAppOfArity ``Value.get 2 && lhs.appArg!.isAppOfArity ``Value.mk 2 then
          let (w, n, x) := (lhs.appFn!.appArg!, lhs.appArg!.appFn!.appArg!, lhs.appArg!.appArg!)
          let ty' ← mkEq (mkApp3 (mkConst ``BitVec.setWidth) n w x) (ty.getArg! 2)
          extra ← extra.add (.other (Name.mkNum `x86_refine_low d.index)) #[]
            (← mkExpectedTypeHint d.toExpr ty')
    | .frame => pure ()
  let ctx := S.norm.setSimpTheorems (S.norm.simpTheorems.push extra)
  S.normCache.set (ids, some ctx)
  S.stores.set {}
  S.normSimp.set none
  return ctx

/-- `g` (or its hypothesis `h`) in the normal form, side goals by `dischargeProp`, then
`refine_post`: the goal left, or `none` if it closed. `reuse` (a goal's target): `simp` starts from
the results of the normal forms before it (`Shared.normSimp`) and records its own. -/
def normGoal (S : Shared) (g : MVarId) (h? : Option FVarId := none) (reuse := false) :
    TacticM (Option MVarId) := g.withContext do
  let ctx ← normContext S
  let some loadKeys ← Simp.getSimprocDeclKeys? ``memLoadKeys | throwError "forwardLoad"
  let some storeKeys ← Simp.getSimprocDeclKeys? ``memStoreKeys | throwError "normStores"
  let sess? ← memSession S
  let procs : Simp.Simprocs := ({} : Simp.Simprocs)
    |>.addCore loadKeys ``memLoadKeys true (.inl (fun e => do
        -- natively first: a load read through its stores by the native library
        if let some sess := sess? then
          if let some (v, p) ← Rust.timed "norm: load, natively" (sess.load? e) then
            return .visit { expr := v, proof? := p }
        Rust.timed "norm: load (forwardLoad)" (forwardLoad S e)))
    |>.addCore storeKeys ``memStoreKeys false (.inl (normStores S))
  let t0 ← IO.monoMsNow
  let r ← if reuse && h?.isNone then do
      let lctx ← getLCtx
      let start : Simp.State := match ← S.normSimp.get with
        | some (cache, congrCache, fvs) =>
          if fvs.fvarIds.all lctx.contains then { cache, congrCache } else {}
        | none => {}
      let collected := ((← S.normSimp.get).map (·.2.2)).getD {}
      let target ← instantiateMVars (← g.getType)
      -- natively first: the rules on widths (`bv_norm`), which are most of what a UIR's values on
      -- 64-bit carriers need; `simp` then finds them done
      let (g, target) ← if S.native then
          match ← Rust.timed "normGoal: bv_norm" (Native.rewrite "bv_norm" target) with
          | some (t', p) => pure (← g.replaceTargetEq t' p, t')
          | none => pure (g, target)
        else pure (g, target)
      let (r, st) ← Rust.timed "normGoal: simp (atoms)"
        (simpCore target ctx (S.normProcs.push procs) (discharge? := some (discharger S))
          (s := start))
      -- the free variables of every proof recorded (those visited before are not visited again)
      let collected := st.cache.fold (init := collected) fun c _ r =>
        match r.proof? with | some p => CollectFVars.main p c | none => c
      S.normSimp.set (some (st.cache, st.congrCache, collected))
      if r.expr.isTrue then
        g.assign (← mkOfEqTrue (← r.getProof))
        pure none
      else pure (some ((#[] : Array FVarId), ← applySimpResultToTarget g target r))
    else
      pure (← simpGoal g ctx (S.normProcs.push procs) (discharge? := some (discharger S))
        (simplifyTarget := h?.isNone) (fvarIdsToSimp := h?.toArray)).1
  Rust.debug s!"  normGoal: simp {(← IO.monoMsNow) - t0} ms"
  let some (fvs, g') := r | return none
  let post ← g'.withContext do
    match fvs[0]? with
    | some h => `(tactic| refine_post [$(S.lemmas),*] at $(mkIdent (← h.getUserName)):ident)
    | none => `(tactic| refine_post [$(S.lemmas),*])
  let t1 ← IO.monoMsNow
  let left ← runOn g' (evalTactic post)
  Rust.debug s!"  normGoal: refine_post {(← IO.monoMsNow) - t1} ms"
  match left with
  | [] => return none
  | g'' :: _ => return some g''

/-! ### Unpacking the relation -/

/-- The local `x` (a layout's parameters or result): split into its fields, named after them, if
its type is a structure of two or more; else its type unfolded (`BitVec 64`, not `L.Params l`), so
that lemmas about the type match it. -/
def splitValue (x : Name) : TacticM Unit := withMainContext do
  let some d := (← getLCtx).findFromUserName? x | return
  if let some fields ← dataFields? d.type then
    let ids := fields.map fun f => mkIdent f
    evalTactic (← `(tactic| rcases $(mkIdent x):ident with ⟨$[$ids],*⟩))
  else
    let ty ← whnfD d.type
    unless ty == d.type do
      replaceMainGoal [← (← getMainGoal).replaceLocalDeclDefEq d.fvarId ty]

/-- The words of `e : WordsAt m base w vals` (`t` its type) as one fact for every index, word `i`
at `base + ofNat (k * i)` for `k` the word's bytes (`base + ofNat i` for bytes): what a count that
is not a literal (a buffer of run-time length) becomes (`WordsAt.forall_of`, `forall_of_one`). -/
def wordsForall? (e t : Expr) : MetaM (Option Expr) := do
  let some wv ← (evalNat (t.getArg! 2)).run | return none
  let k := wv / 8
  if wv % 8 != 0 || k == 0 then return none
  let hk ← mkDecideProof (← mkEq (← mkAppM ``HDiv.hDiv #[t.getArg! 2, mkNatLit 8]) (mkNatLit k))
  return some (← mkAppM (if k == 1 then ``WordsAt.forall_of_one else ``WordsAt.forall_of) #[e, hk])

/-- The words of `e : WordsAt m base w vals` (`t` its type) as facts: at a literal count, one
equation per word, `memLoad m (wordAddr base w i) w = vals[i]` (`true`: they are normalized,
`normWords`); at another, one fact for every index (`wordsForall?`, `false`). -/
def wordFacts (e t : Expr) : MetaM (Array Expr × Bool) := do
  let nv := t.getArg! 3
  match (← instantiateMVars nv).nat? with
  | some n =>
    let mut out := #[]
    for i in [0:n] do
      let hi ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit i, nv])
      out := out.push (mkApp2 e (mkNatLit i) hi)
    return (out, true)
  | none => return ((← wordsForall? e t).toArray, false)

/-- The equations per word named `names` (`wordFacts`) normalized: each address as its base plus a
literal offset, folded (`base + 4`, `rsp - 0xac`), each word of a literal vector read. -/
def normWords (names : Array Name) : TacticM Unit := do
  for nm in names do
    let wI := mkIdent nm
    evalTactic (← `(tactic| try simp (config := { bitVecOfNat := false }) only [wordAddr,
      Nat.reduceDiv, Nat.reduceMul, BitVec.reduceOfNat, add_zero_lit, Lift.reduceAddOffset,
      Lift.reduceSubOffset, Fin.getElem_fin, refine_layout] at $wI:ident))

/-- Split the conjunction `hd` into hypotheses `{pre}{k}`: a region also gives its bound below
4 GiB, a `words` atom on a literal count one equation `word{k}` per word, on any other count one
fact `word{k}` for every index, `∀ i (hi : i < n), memLoad m (base + ofNat (k * i)) w = vals[i]`
(`wordFacts`). Returns their names. -/
def introAtoms (hd : FVarId) (pre : String) : TacticM (Array Name) := withMainContext do
  let parts ← conjuncts (mkFVar hd)
  let mut hyps : Array Hypothesis := #[]
  let mut words : Array Hypothesis := #[]
  let mut params : Array Hypothesis := #[]
  let mut k := 0
  for e in parts do
    let t ← instantiateMVars (← inferType e)
    if t.isConstOf ``True then continue
    let add (hyps : Array Hypothesis) (e : Expr) (k : Nat) : MetaM (Array Hypothesis × Nat) := do
      let et ← inferType e
      let nm := Name.mkSimple s!"{pre}{k}"
      return (hyps.push { userName := nm, type := et, value := e }, k + 1)
    (hyps, k) ← add hyps e k
    if t.isAppOf ``Writable || t.isAppOf ``Readable then
      let r ← if t.isAppOf ``Writable then mkAppM ``Writable.readable #[e] else pure e
      (hyps, k) ← add hyps (← mkAppM ``Readable.low #[r]) k
    if t.isAppOf ``WordsAt then
      let (facts, perWord) ← wordFacts e t
      for v in facts do
        let nm := Name.mkSimple s!"word{words.size + params.size}"
        let h := { userName := nm, type := ← inferType v, value := v }
        if perWord then words := words.push h else params := params.push h
  let g ← getMainGoal
  let (_, g) ← g.assertHypotheses (hyps ++ words ++ params)
  let g ← g.clear hd
  replaceMainGoal [g]
  normWords (words.map (·.userName))
  return hyps.map (·.userName) ++ words.map (·.userName) ++ params.map (·.userName)

/-- Substitute each hypothesis `x = v` among `hyps` whose `x` is a local variable named
`{pre}{k}` (a lifted register). A second atom of a register substituted so (a frame's and a core's,
`Layout.withFrame`) is then an equation of the two values, `⟨w, a⟩ = ⟨w, b⟩`: it becomes `a = b`,
and a local variable among them (a parameter) is substituted. -/
def substRegs (pre : String) (hyps : Array Name) : TacticM Unit := do
  for h in hyps do
    withMainContext do
      let some d := (← getLCtx).findFromUserName? h | return
      let ty ← instantiateMVars d.type
      let some (_, lhs, _) := ty.eq? | return
      let .fvar x := lhs | return
      let some xd := (← getLCtx).find? x | return
      unless xd.userName.toString.startsWith pre do return
      try
        let g ← getMainGoal
        let (_, g) ← substCore g d.fvarId (symm := false) (tryToSkip := true)
        replaceMainGoal [g]
      catch _ => pure ()
  for h in hyps do
    withMainContext do
      let some d := (← getLCtx).findFromUserName? h | return
      let some (_, lhs, rhs) := (← instantiateMVars d.type).eq? | return
      unless lhs.isAppOfArity ``Value.mk 2 && rhs.isAppOfArity ``Value.mk 2 do return
      let hI := mkIdent h
      try
        evalTactic (← `(tactic| replace $hI:ident := Value.eq_bits $hI:ident))
        evalTactic (← `(tactic| first | subst $hI:ident | skip))
      catch _ => pure ()

/-- Substitute each hypothesis among `hyps` (a layout's `.fact`) that is an equation `x = t` of a local
variable `x` that is not a register (`{pre}{k}`) nor occurs in `t`: a parameter the layout fixes by
a fact (`.fact (p.rest = [some …])`, the caller's other objects at a call's continuation; `.fact
(p.len = p.dst.length)`), so that the location's values hold `t` and a target's are matched
against it. -/
def substFacts (pre : String) (hyps : Array Name) : TacticM Unit := do
  for h in hyps do
    withMainContext do
      let some d := (← getLCtx).findFromUserName? h | return
      let some (_, lhs, rhs) := (← instantiateMVars d.type).eq? | return
      let .fvar x := lhs | return
      let some xd := (← getLCtx).find? x | return
      if xd.userName.toString.startsWith pre || rhs.containsFVar x then return
      -- a proposition's variable only (not a proof, not a type)
      if ← isProp xd.type then return
      try
        let g ← getMainGoal
        let (_, g) ← substCore g d.fvarId (symm := false) (tryToSkip := true)
        replaceMainGoal [g]
      catch _ => pure ()

/-! ### Guards -/

/-- Close an access's guard: a load or a store inside a region (`loadProof?`, `storeProof?`). -/
def closeAccess (S : Shared) (g : MVarId) : TacticM Bool := g.withContext do
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  if ty.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return true
  let a := ty.getAppArgs
  if ty.isAppOfArity ``LoadOk 3 then
    -- an address that is a closed term is in no region of the context but one at a literal
    -- address: the read-only sections first (inside a region, it is found there after; every
    -- region tried by arithmetic for it fails, slowly)
    let closed := !a[1]!.hasFVar && !a[1]!.hasMVar
    if closed then
      if ← assignProof g (← Rust.timed "guard: read-only load" (readOnlyLoadOk? S a[0]! a[1]! a[2]!)) then
        return true
    if ← assignProof g (← Rust.timed "guard: load in a region" (loadProof? S a[0]! a[1]! a[2]!)) then
      return true
    if closed then return false
    return ← assignProof g (← Rust.timed "guard: read-only load" (readOnlyLoadOk? S a[0]! a[1]! a[2]!))
  if ty.isAppOfArity ``StoreOk 6 then
    return ← assignProof g (← Rust.timed "guard: store in a region"
      (storeProof? S a[1]! a[2]! a[3]! a[4]! a[5]!))
  return false

/-- Close one guard of a lifted block: an access (`closeAccess`), else in the normal form (an
address loaded from memory read) an access, or the condition by an assumption, evaluation,
`refine_arith` or an extension. -/
def closeGuardCore (S : Shared) (g : MVarId) : TacticM Bool := g.withContext do
  let t0 ← IO.monoMsNow
  -- an address that is itself loaded from memory (a pointer kept on the stack) is read through
  -- the stores only in the normal form: before it, the attempt fails, and on a long block's
  -- memory term slowly
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  let addr? := if ty.isAppOfArity ``LoadOk 3 then some (ty.getArg! 1)
    else if ty.isAppOfArity ``StoreOk 6 then some (ty.getArg! 2) else none
  let loaded := addr?.any fun a => (a.find? (·.isAppOf ``memLoad)).isSome
  -- natively first: the region carried through the stores, the offsets compared natively
  if addr?.isSome then
    if let some sess ← Rust.timed "guard: session" (memSession S) then
      if let some p ← Rust.timed "guard: native" (sess.guard? ty) then
        g.assign p
        return true
  if !loaded then
    if ← closeAccess S g then return true
  let t1 ← IO.monoMsNow
  let s ← saveState
  let some g' ← normGoal S g | return true
  Rust.debug s!"  guard: first access attempt {t1 - t0} ms, normal form {(← IO.monoMsNow) - t1} ms"
  let closed ← g'.withContext do
    let step (name : String) (x : TacticM Bool) : TacticM Bool :=
      traced (fun r => return m!"guard, {name}: " ++ match r with
        | .ok true => m!"closed" | .ok false => m!"failed" | .error _ => m!"error") x
    if (← IO.getEnv "X86TAC_DEBUG").isSome then
      let ty ← instantiateMVars (← g'.getType)
      let hyps := (← getLCtx).foldl (init := 0) fun n d => if d.isImplementationDetail then n else n + 1
      Rust.debug s!"  guard in normal form ({hyps} hypotheses): {((← ppExpr ty).pretty 200).take 400}"
    if ← step "access" (closeAccess S g') then return true
    if ← step "assumption" (tryClose g' (evalTactic (← `(tactic| with_reducible assumption)))) then
      return true
    if ← step "decide" (do assignProof g' (← decideClosed? (← instantiateMVars (← g'.getType)))) then
      return true
    if ← step "refine_arith" (closeArith S g') then return true
    tryClose g' (evalTactic (← `(tactic| refine_ext [$(S.lemmas),*])))
  unless closed do s.restore
  return closed

/-- `closeGuardCore`, the guards closed recorded (`Shared.guards`): a guard met again (on the
UIR's other branch) is closed by the proof recorded, while the free variables of the proofs
recorded are in context. -/
def closeGuard (S : Shared) (g : MVarId) : TacticM Bool := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let (table, fvs) ← S.guards.get
  unless table.isEmpty do
    let lctx ← getLCtx
    if fvs.fvarIds.all lctx.contains then
      if let some p := table[ty]? then
        g.assign p
        return true
    else
      -- another context (a variable of the proofs recorded is not in it): the record starts anew
      S.guards.set ({}, {})
  unless ← closeGuardCore S g do return false
  let p ← instantiateMVars (mkMVar g)
  unless p.hasMVar do
    S.guards.modify fun (table, fvs) => (table.insert ty p, CollectFVars.main p fvs)
  return true

/-- Split a guard's conjunction and close each part; returns the parts left. -/
def closeGuards (S : Shared) (g : MVarId) : TacticM (List MVarId) := do
  let gs ← Rust.timed "guards: conjunction split" (splitAnd g)
  let mut left := []
  for g' in gs do
    unless ← Rust.timed "guards: closeGuard" (closeGuard S g') do left := left ++ [g']
  return left

/-! ### Closing the targets -/

/-- Match two vectors (or outputs) element by element, assigning the metavariables of the second (a
layout's parameters), each UIR value as it is. -/
partial def matchLiterals (a b : Expr) : MetaM Bool := do
  let a ← whnfR a
  let b ← whnfR b
  if a.isAppOfArity ``Output.mk 5 && b.isAppOfArity ``Output.mk 5 then
    return ← matchLiterals (a.getArg! 2) (b.getArg! 2) <&&>
      isDefEq (a.getArg! 3) (b.getArg! 3) <&&> isDefEq a.appArg! b.appArg!
  if let some xs ← Eval.vectorElements? a then
    if let some ys ← Eval.vectorElements? b then
      unless xs.size == ys.size do return false
      for x in xs, y in ys do
        unless ← isDefEq x y do return false
      return true
  isDefEq a b

/-- `g` by `contradiction` (contradictory hypotheses: `p` and `¬p`, `x ≠ x`, two constructors
equal, a closed hypothesis that evaluates to false), then by `rfl` at default transparency (a cast
`↑n` of a UIR's numeral and the lifted side's literal), each within `x86_refine.closeHeartbeats`:
what `closeValue` tries last. -/
def closeLast (g : MVarId) : MetaM Bool := do
  let attempt (x : MetaM Unit) : MetaM Bool :=
    withAttemptBudget (opt := x86_refine.closeHeartbeats) do
      let s ← saveState
      try
        x
        return true
      catch _ =>
        s.restore
        return false
  let contra : MetaM Unit := do
    unless ← g.contradictionCore {} do throwError "contradiction"
  traced (fun r => return m!"the last closers: " ++ match r with
      | .ok true => m!"closed"
      | .ok false => m!"failed"
      | .error _ => m!"failed") do
    if ← attempt contra then return true
    attempt (withTransparency .default g.applyRfl)

/-! ### Equations closed where their sides differ (the engines `rust` and `native`)

An atom's equation `lhs = rhs` that `rfl` does not close usually differs in a few small places: the
UIR wrote an operation another way (`b * 1` for `b`, `x ^^^ y` for `y ^^^ x`, a rotate left for a
rotate right). The search's last closers (`ac_rfl`, `refine_arith`, `rfl` at default transparency)
work on the whole equation, and on a long block's values (thousands of shared nodes) they run out
of time and memory. `alignClose` aligns the two sides instead (`align`): equal subterms are
`Eq.refl`, an application whose head and implicit arguments agree is proved argument by argument
(`congrArg`), and only the smallest subterms that differ are closed on their own (`leafProof`), by
the closers, on small terms; where a part cannot be closed, its parent is tried whole. The native
library's fingerprints say which pairs to try: two subterms whose values differ on a random input
are not equal, and are not tried. -/

/-- What aligning two terms found: each pair of subterms tried, its proof (`none`: not closed). -/
structure AlignState where
  memo : Std.HashMap (Expr × Expr) (Option Expr) := {}
  leaves : Nat := 0
  /-- The fingerprints of the two sides' subterms (`Rust.fingerprints`): a pair whose differ is
  not equal, and is not tried. -/
  fps : Std.HashMap Expr UInt64 := {}

/-- Whether the fingerprints of `a` and `b` differ (both known). -/
def AlignState.differ (st : AlignState) (a b : Expr) : Bool :=
  match st.fps[a.consumeMData]?, st.fps[b.consumeMData]? with
  | some u, some v => u != v
  | _, _ => false

/-- Whether `e` has a bitwise operation (`^^^`, `&&&`, `|||`, `~~~`, a shift or a rotate). -/
def bitwise (e : Expr) : Bool :=
  (e.find? fun x => match x.getAppFn.constName? with
    | some n => n ∈ [``HXor.hXor, ``HAnd.hAnd, ``HOr.hOr, ``Complement.complement,
        ``HShiftLeft.hShiftLeft, ``HShiftRight.hShiftRight, ``BitVec.rotateLeft,
        ``BitVec.rotateRight, ``BitVec.sshiftRight]
    | none => false).isSome

/-- The lemma `lem` (an equation) instantiated so that its left side is `lhs`; `none` if it does
not unify. -/
def lemmaAt (lem : Name) (lhs : Expr) : MetaM (Option Expr) := do
  let c ← mkConstWithFreshMVarLevels lem
  let (ms, _, ty) ← forallMetaTelescope (← inferType c)
  let some (_, l, _) := ty.eq? | return none
  -- instances unfolded: a lemma's `1#w` is the literal `1` of `BitVec w`
  unless ← withTransparency .instances (isDefEq l lhs) do return none
  return some (← instantiateMVars (mkAppN c ms))

/-- `e` as `x op k` or `k op x` with `k` the operation's identity (`x * 1`, `x + 0`, `x ^^^ 0`,
`x ||| 0`, `x - 0`): `x` and the lemma that drops `k`. -/
def identityOf? (e : Expr) : MetaM (Option (Expr × Name)) := do
  unless e.getAppNumArgs == 6 do return none
  let some n := e.getAppFn.constName? | return none
  let (x, y) := (e.getArg! 4, e.getArg! 5)
  let lit (t : Expr) : MetaM (Option Nat) := do
    return (← getBitVecValue? (← instantiateMVars t)).map (·.2.toNat)
  let (r, l) := (← lit y, ← lit x)
  match n with
  | ``HMul.hMul => return if r == some 1 then some (x, ``BitVec.mul_one)
      else if l == some 1 then some (y, ``BitVec.one_mul) else none
  | ``HAdd.hAdd => return if r == some 0 then some (x, ``BitVec.add_zero)
      else if l == some 0 then some (y, ``BitVec.zero_add) else none
  | ``HXor.hXor => return if r == some 0 then some (x, ``BitVec.xor_zero)
      else if l == some 0 then some (y, ``BitVec.zero_xor) else none
  | ``HOr.hOr => return if r == some 0 then some (x, ``BitVec.or_zero)
      else if l == some 0 then some (y, ``BitVec.zero_or) else none
  | ``HSub.hSub => return if r == some 0 then some (x, ``BitVec.sub_zero) else none
  | _ => return none

/-- Whether `e`, unfolded into a tree (its shared parts counted each time they occur, as the
closers see it: `ac_rfl` and `simp` do not keep sharing), has more than `cap` nodes. -/
def largerThan (e : Expr) (cap : Nat) : Bool := Id.run do
  let mut n := 0
  let mut todo := #[e]
  while h : todo.size > 0 do
    let x := todo.back
    todo := todo.pop
    n := n + 1
    if n > cap then return true
    match x with
    | .app f a => todo := (todo.push f).push a
    | .mdata _ b | .proj _ _ b => todo := todo.push b
    | .lam _ t b _ | .forallE _ t b _ => todo := (todo.push t).push b
    | _ => pure ()
  return false

/-- A proof of `a = b` for two small terms that differ (`align`'s leaves): `ac_rfl`, `refine_arith`
and `rfl` at default transparency, each on budget. -/
def leafProof (S : Shared) (a b : Expr) : StateT AlignState TacticM (Option Expr) := do
  if (← get).differ a b then return none
  -- the closers on large terms are what run out of time and memory: a large pair is not tried
  -- (its parent may be)
  if largerThan a 4000 || largerThan b 4000 then
    trace[x86_refine] "a part not tried, too large: {a.getAppFn} vs {b.getAppFn}"
    return none
  let eq ← mkEq a b
  modify fun st => { st with leaves := st.leaves + 1 }
  let g := (← mkFreshExprMVar eq).mvarId!
  let step (name : String) (x : TacticM Bool) : TacticM Bool :=
    traced (fun r => return m!"part, {name}: " ++ match r with
      | .ok true => m!"closed" | .ok false => m!"failed" | .error _ => m!"error") x
  let closed ← do
    if ← step "ac_rfl" (withAttemptBudgetT (opt := x86_refine.closeHeartbeats)
        (tryClose g (evalTactic (← `(tactic| with_reducible ac_rfl))))) then pure true
    -- `omega` reads no bitwise operation, and `bv_omega`'s rewriting of a rotate into shifts
    -- names its operand twice, doubling the term at each nested rotate
    else if bitwise a || bitwise b then pure false
    else if ← step "refine_arith" (closeArith S g) then pure true
    else step "rfl" <| withAttemptBudget (opt := x86_refine.closeHeartbeats) do
      let s ← saveState
      try
        withTransparency .default g.applyRfl
        return true
      catch _ =>
        s.restore
        return false
  if closed then return some (← instantiateMVars (mkMVar g)) else return none

/-- Whether an argument's position is one `align` goes into: an explicit argument that is not a
proof. -/
def alignArgs (f : Expr) (n : Nat) : MetaM (Array Bool) := do
  let ty ← inferType f
  forallBoundedTelescope ty n fun xs _ => xs.mapM fun x => do
    let bi ← x.fvarId!.getBinderInfo
    return bi.isExplicit && !(← isProof x)

/-- A proof of `a = b` (`alignClose`): equal terms by `Eq.refl`, two applications of one head
argument by argument (`mkCongr`), their implicit arguments equal, else the pair whole by
`leafProof`; a pair whose parts cannot be closed is tried whole. Memoized on the pair: the values
are DAGs. -/
partial def align (S : Shared) (a b : Expr) : StateT AlignState TacticM (Option Expr) := do
  if a == b then return some (← mkEqRefl a)
  if let some r := (← get).memo[(a, b)]? then return r
  -- different values on a random sample: not equal, not tried
  if (← get).differ a b then return none
  let a' ← whnfR a
  let b' ← whnfR b
  let r ← do
    if a' == b' then pure (some (← mkEqRefl a))
    else
      let fa := a'.getAppFn
      let fb := b'.getAppFn
      let na := a'.getAppNumArgs
      let byParts : StateT AlignState TacticM (Option Expr) := do
        unless fa.isConst && fa == fb && na == b'.getAppNumArgs && na > 0 do return none
        let xs := a'.getAppArgs
        let ys := b'.getAppArgs
        let descend ← alignArgs fa na
        -- the positions it does not go into must agree
        for i in [0:na] do
          unless descend[i]! || xs[i]! == ys[i]! do
            unless ← withReducible (isDefEq xs[i]! ys[i]!) do return none
        let mut p ← mkEqRefl (mkAppN fa (xs.extract 0 0))
        let mut f := fa
        for i in [0:na] do
          let (x, y) := (xs[i]!, ys[i]!)
          if !descend[i]! || x == y then
            p ← mkCongrFun p x
          else
            let some q ← align S x y | return none
            p ← mkCongr p q
          f := mkApp f x
        return some p
      -- a commutative operation's operands the other way: `a op b = c op d` from `a = d`,
      -- `b = c` and `op`'s commutativity
      let swapped : StateT AlignState TacticM (Option Expr) := do
        unless fa.isConst && fa == fb && na == 6 && b'.getAppNumArgs == 6 do return none
        let comm? := match fa.constName! with
          | ``HXor.hXor => some ``BitVec.xor_comm | ``HAdd.hAdd => some ``BitVec.add_comm
          | ``HAnd.hAnd => some ``BitVec.and_comm | ``HOr.hOr => some ``BitVec.or_comm
          | ``HMul.hMul => some ``BitVec.mul_comm | _ => none
        let some comm := comm? | return none
        unless (← whnfR (← inferType a')).isAppOf ``BitVec do return none
        let (x, y) := (a'.getArg! 4, a'.getArg! 5)
        let (c, d) := (b'.getArg! 4, b'.getArg! 5)
        let some p1 ← align S x d | return none
        let some p2 ← align S y c | return none
        let h ← mkCongr (← mkCongrArg (a'.appFn!.appFn!) p1) p2
        return some (← mkEqTrans h (← mkAppM comm #[d, c]))
      -- a chain of one associative and commutative operation (`^^^`, `+`, `&&&`, `|||`) grouped or
      -- ordered differently: its operands matched by fingerprint and aligned, then the chain
      -- rearranged by `ac_rfl`, whose atoms are then the same terms on both sides
      let acChain : StateT AlignState TacticM (Option Expr) := do
        unless fa.isConst && fa == fb && na == 6 && b'.getAppNumArgs == 6 do return none
        unless fa.constName! ∈ [``HXor.hXor, ``HAdd.hAdd, ``HAnd.hAnd, ``HOr.hOr] do return none
        let ty ← inferType a'
        unless (← whnfR ty).isAppOf ``BitVec do return none
        let opOf (e : Expr) : MetaM (Option (Expr × Expr)) := do
          let e ← whnfR e
          if e.isAppOfArity fa.constName! 6 && e.getAppFn == fa &&
              (← isDefEq (← inferType e) ty) then return some (e.getArg! 4, e.getArg! 5)
          return none
        let rec flatten (e : Expr) (fuel : Nat) : MetaM (Array Expr) := do
          match fuel, ← opOf e with
          | fuel + 1, some (x, y) => return (← flatten x fuel) ++ (← flatten y fuel)
          | _, _ => return #[e]
        let xs ← flatten a' 64
        let ys ← flatten b' 64
        unless xs.size == ys.size && xs.size > 2 do return none
        let st ← get
        -- operands paired by fingerprint
        let mut used : Array Bool := Array.replicate ys.size false
        let mut pairs : Array (Expr × Expr) := #[]
        let mut perm : Array Nat := #[]
        for x in xs do
          let some fx := st.fps[x.consumeMData]? | return none
          let mut found := none
          for j in [0:ys.size] do
            if used[j]! then continue
            if st.fps[ys[j]!.consumeMData]? == some fx then
              found := some j
              break
          let some j := found | return none
          used := used.set! j true
          pairs := pairs.push (x, ys[j]!)
          perm := perm.push j
        -- each pair aligned, then `b'` written with `a'`'s grouping and `b`'s operands
        for (x, y) in pairs do
          let some _ ← align S x y | return none
        let rec rebuild (e : Expr) (k : Nat) (fuel : Nat) : MetaM (Expr × Nat) := do
          match fuel, ← opOf e with
          | fuel + 1, some (x, y) =>
            let (x', k) ← rebuild x k fuel
            let (y', k) ← rebuild y k fuel
            return (mkApp2 (← whnfR e).appFn!.appFn! x' y', k)
          | _, _ => return (pairs[k]!.2, k + 1)
        let (mid, _) ← rebuild a' 0 64
        let some p1 ← align S a mid | return none
        -- `mid = b` on the chains' skeletons: each operand of `b` a variable, `ac_rfl` on the small
        -- equation, the proof applied to the operands (on the terms themselves, `ac_rfl` compares
        -- large operands and runs out of memory)
        let rec skeleton (e : Expr) (leaf : Nat → Expr) (k : Nat) (fuel : Nat) :
            MetaM (Expr × Nat) := do
          match fuel, ← opOf e with
          | fuel + 1, some (x, y) =>
            let (x', k) ← skeleton x leaf k fuel
            let (y', k) ← skeleton y leaf k fuel
            return (mkApp2 (← whnfR e).appFn!.appFn! x' y', k)
          | _, _ => return (leaf k, k + 1)
        let p2? ← withLocalDeclsDND (ys.map fun _ => (`op, ty)) fun zs => do
          let (sm, _) ← skeleton a' (fun k => zs[perm[k]!]!) 0 64
          let (sb, _) ← skeleton b' (fun k => zs[k]!) 0 64
          let g := (← mkFreshExprMVar (← mkEq sm sb)).mvarId!
          unless ← withAttemptBudgetT (opt := x86_refine.closeHeartbeats)
              (tryClose g (evalTactic (← `(tactic| with_reducible ac_rfl)))) do return none
          let pf ← instantiateMVars (mkMVar g)
          return some (← mkLambdaFVars zs pf)
        let some p2 := p2? | return none
        let p2 := (mkAppN p2 ys).headBeta
        return some (← mkEqTrans p1 (← mkExpectedTypeHint p2 (← mkEq mid b)))
      -- a rotate left by `k` against a rotate right by `w - k` (or the converse)
      let rotate : StateT AlignState TacticM (Option Expr) := do
        unless fa.isConst && fb.isConst && na == 3 && b'.getAppNumArgs == 3 do return none
        let (ln, rn) := (fa.constName!, fb.constName!)
        let lem? := if ln == ``BitVec.rotateLeft && rn == ``BitVec.rotateRight then
            some ``X86Proofs.Refine.rotateLeft_eq_rotateRight
          else if ln == ``BitVec.rotateRight && rn == ``BitVec.rotateLeft then
            some ``X86Proofs.Refine.rotateRight_eq_rotateLeft
          else none
        let some lem := lem? | return none
        let some w ← getNatValue? (← instantiateMVars (a'.getArg! 0)) | return none
        let some k ← getNatValue? (← instantiateMVars (a'.getArg! 2)) | return none
        let some j ← getNatValue? (← instantiateMVars (b'.getArg! 2)) | return none
        unless 0 < k && k < w && k + j == w do return none
        let some p ← align S (a'.getArg! 1) (b'.getArg! 1) | return none
        let h1 ← mkCongrFun (← mkCongrArg (mkApp fa (a'.getArg! 0)) p) (a'.getArg! 2)
        let h0 ← mkDecideProof (← mkLt (mkNatLit 0) (a'.getArg! 2))
        let hk ← mkDecideProof (← mkLt (a'.getArg! 2) (a'.getArg! 0))
        let h2 ← mkAppM lem #[b'.getArg! 1, a'.getArg! 2, h0, hk]
        return some (← mkEqTrans h1 h2)
      -- an operation's identity on one side (`x * 1`, `x + 0`): dropped by its lemma
      let identity : StateT AlignState TacticM (Option Expr) := do
        if let some (x, lem) ← identityOf? b' then
          if let some q ← lemmaAt lem b' then
            if let some p ← align S a x then
              return some (← mkEqTrans p (← mkEqSymm q))
        if let some (x, lem) ← identityOf? a' then
          if let some q ← lemmaAt lem a' then
            if let some p ← align S x b then
              return some (← mkEqTrans q p)
        return none
      match ← (try byParts catch _ => pure none) with
      | some p => pure (some p)
      | none =>
        match ← (try identity catch _ => pure none) with
        | some p => pure (some p)
        | none =>
        match ← (try swapped catch _ => pure none) with
        | some p => pure (some p)
        | none =>
          match ← (try acChain catch _ => pure none) with
          | some p => pure (some p)
          | none =>
            match ← (try rotate catch _ => pure none) with
            | some p => pure (some p)
            | none => leafProof S a b
  modify fun st => { st with memo := st.memo.insert (a, b) r }
  return r

/-- `g : lhs = rhs` by `align`: `some true` if closed, `none` if not. -/
def alignClose (S : Shared) (g : MVarId) : TacticM (Option Bool) := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let some (_, lhs, rhs) := ty.eq? | return none
  let fps ← Rust.fingerprints #[lhs, rhs]
  let (p?, st) ← (align S lhs rhs).run { fps }
  trace[x86_refine] "aligned: {st.leaves} parts closed on their own"
  match p? with
  | some p =>
    g.assign p
    return some true
  | none => return none

/-- Closers of an atom's equation of values `lhs = rhs` in the normal form, tried after reducible
`rfl` and before the engine's alignment, in order: `some true`, closed; `some false`, left as it is
(the closers after it, which work on the whole equation, are not tried); `none`, not its own.
Another module registers one for the values its evaluator makes (`Uir/Refine/Align.lean`). -/
initialize valueClosers : IO.Ref (Array (Shared → MVarId → TacticM (Option Bool))) ← IO.mkRef #[]

/-- Closers of a `.field F` atom that `fieldOn` does not carry, tried after it: each is given the goal
`F.holds m` in the normal form and returns the goals it leaves (an equation of a stored value and
the field's, say), or `none` where it does not apply (the state as it was). Another module
registers one (`Uir/Refine/Tactic.lean`: a list of words after stores into its elements). -/
initialize fieldClosers : IO.Ref (Array (Shared → MVarId → TacticM (Option (List MVarId)))) ←
  IO.mkRef #[]

/-- Closers of a branch's contradiction, tried after `refine_arith`: each is given the goal `False`
with the branch's condition `hc` and the UIR's `hu` in context, and returns whether it closed it.
Another module registers one (`Uir/Refine/Tactic.lean`: `bv_omega`). -/
initialize branchClosers : IO.Ref (Array (Shared → MVarId → TacticM Bool)) ← IO.mkRef #[]

/-- An equation of values, or a fact: by `rfl`, `ac_rfl`, an assumption (each at reducible
transparency: the terms hold whole stores), evaluation, or `refine_arith`; then, as the `final`
closer of a goal (an atom, a word), `contradiction` and `rfl` at default transparency, each with a
budget (`closeLast`). A goal that a later step tries another way (a word along a store) is not
`final`. -/
def closeValue (S : Shared) (g : MVarId) (final := true) : TacticM Bool := do
  let step (name : String) (x : TacticM Bool) : TacticM Bool :=
    traced (fun r => return m!"{name}: " ++ match r with
      | .ok true => m!"closed" | .ok false => m!"failed" | .error _ => m!"error") x
  if ← Rust.timed "atom: rfl" (step "rfl" (tryClose g (evalTactic (← `(tactic| with_reducible rfl))))) then return true
  for closer in ← valueClosers.get do
    match ← Rust.timed "atom: a registered closer" (closer S g) with
    | some true => return true
    | some false => return false
    | none => pure ()
  -- the engines `rust` and `native`: the equation aligned part by part
  if S.engine then
    let ty ← instantiateMVars (← g.getType)
    if ty.isAppOfArity ``Eq 3 then
      -- natively first: the same alignment, the proof term built natively (`bv_align`)
      if S.native then
        if ← Rust.timed "atom: aligned natively" (step "aligned natively" (Native.run "bv_align" g (unfold := true))) then return true
      match ← step "aligned" (do return (← alignClose S g) == some true) with
      | true => return true
      | false =>
        -- not closed part by part: the whole-equation closers are what run out of time and
        -- memory on large values
        if let some (_, l, r) := ty.eq? then
          if largerThan l 20000 || largerThan r 20000 then
            trace[x86_refine] "a large equation not closed part by part, left"
            return false
  if ← Rust.timed "value: ac_rfl" (step "ac_rfl" (tryClose g (evalTactic (← `(tactic| with_reducible ac_rfl))))) then
    return true
  if ← step "assumption" (tryClose g (evalTactic (← `(tactic| with_reducible assumption)))) then
    return true
  if ← step "decide" (do assignProof g (← decideClosed? (← instantiateMVars (← g.getType))))
    then return true
  if ← Rust.timed "value: refine_arith" (step "refine_arith" (closeArith S g)) then return true
  if final then Rust.timed "value: closeLast" (g.withContext (closeLast g)) else return false

/-- A `WordsAt` goal at a count that is not a literal, as one goal for every index: for `i < n`,
word `i`'s load at `base + ofNat (k * i)` (`WordsAt.of_forall`, `of_forall_one`): that fact by an
assumption (`words_intro`'s), else in the normal form (read through the stores apart from it, then
as the words of a hypothesis, `wordsLoad?`), closed as a value. -/
def closeWordsAll (S : Shared) (g : MVarId) : TacticM Bool := g.withContext do
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  unless ty.isAppOfArity ``WordsAt 5 do return false
  let args := ty.getAppArgs
  let some wv ← (evalNat args[2]!).run | return false
  let k := wv / 8
  if wv % 8 != 0 || k == 0 then return false
  let s ← saveState
  let hk ← mkDecideProof (← mkEq (← mkAppM ``HDiv.hDiv #[args[2]!, mkNatLit 8]) (mkNatLit k))
  let f := if k == 1 then mkAppN (mkConst ``WordsAt.of_forall_one) (args.push hk)
    else mkAppN (mkConst ``WordsAt.of_forall) (args ++ #[mkNatLit k, hk])
  let .forallE _ hTy _ _ ← whnfR (← inferType f) | return false
  let h ← mkFreshExprSyntheticOpaqueMVar hTy
  g.assign (mkApp f h)
  if ← tryClose h.mvarId! (evalTactic (← `(tactic| with_reducible assumption))) then return true
  let (_, g1) ← h.mvarId!.introN 2 [`i, `hi]
  let closed ← do
    let some g2 ← normGoal S g1 | pure true
    closeValue S g2
  unless closed do s.restore
  return closed

/-- A `WordsAt` goal word by word: one goal per word, built as a term (`WordsAt.of_from`,
`from_succ`; a case split on the index would substitute it through the whole goal, whose stored
values are as large as their loads through the stores before them), its load in the normal form.
At a count that is not a literal, one goal for every index (`closeWordsAll`). With `left?`, a word
that does not close is put there, its load in the normal form (an equation of values, for the
alignment or the user), and the others are closed: a target's words are then left a word at a
time, not as the whole `WordsAt` of the stores. -/
def closeWordsEach (S : Shared) (g : MVarId) (left? : Option (IO.Ref (List MVarId)) := none) :
    TacticM Bool := g.withContext do
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  unless ty.isAppOfArity ``WordsAt 5 do return false
  let args := ty.getAppArgs
  let some n := (← instantiateMVars args[3]!).nat? | closeWordsAll S g
  if n == 0 || n > 64 then return false
  let s ← saveState
  let mut proof := mkAppN (mkConst ``WordsAt.from_end) args
  let mut words := #[]
  for k in (List.range n).reverse do
    let hk ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit k, args[3]!])
    let f := mkAppN (mkConst ``WordsAt.from_succ) (args ++ #[mkNatLit k, hk])
    let w ← mkFreshExprSyntheticOpaqueMVar (← inferType f).bindingDomain!
    words := words.push w.mvarId!
    proof := mkApp2 f w proof
  g.assign (mkAppN (mkConst ``WordsAt.of_from) (args.push proof))
  let mut open_ := []
  for w in words.reverse do
    let (closed, w') ← do
      let some w ← simpShallow S.words w | pure (true, w)
      let some w ← normGoal S w | pure (true, w)
      pure (← closeValue S w, w)
    unless closed do
      if left?.isNone then
        s.restore
        return false
      open_ := open_ ++ [w']
  if let some r := left? then r.modify (· ++ open_)
  return true

/-- A `WordsAt` goal after stores, from the hypothesis on the words before them: along the stores
from the last, `WordsAt.write_set'` where the UIR value is a `Vector.set` of the stored word (at a
literal or a run-time index: its address as `base + ofNat (k * j)` and its bound by
`refine_arith`; a UIR's `setIfInBounds` below the size is a `set` in the normal form),
`WordsAt.write_apart` where the store is apart; through a frame where the words lie outside its
regions; else word by word (`closeWordsEach`). Once a step's own goals are closed, the words before
it are not tried another way: if they fail, so does each step after them, and only the first
(`top`) tries its words one by one again (a later store may have written the word that failed). -/
partial def closeWords (S : Shared) (g : MVarId) (top := true)
    (left? : Option (IO.Ref (List MVarId)) := none) : TacticM Bool := g.withContext do
  if ← tryClose g (evalTactic (← `(tactic| with_reducible assumption))) then return true
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  unless ty.isAppOf ``WordsAt do return false
  let st := ty.getArg! 0
  let vals := ty.appArg!
  -- the words before a step whose own goals closed: they or, at the top, the words one by one
  let before (s : Tactic.SavedState) (g1 : MVarId) : TacticM Bool := do
    if ← closeWords S g1 (top := false) then return true
    s.restore
    if top then closeWordsEach S g left? else return false
  if st.isAppOfArity ``memStore 6 then
    -- a store of a word: of the words' width (else the lemma's unification unfolds `WordsAt`)
    let word ← do
      let some sw ← (evalNat (st.getArg! 4)).run | pure false
      pure ((← (evalNat (ty.getArg! 2)).run) == some sw)
    if word && vals.isAppOf ``Vector.set then
      let s ← saveState
      if let some gs ← tryRun g (evalTactic (← `(tactic|
          refine WordsAt.write_set' ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) ?_))) then
        -- the index's bound, a goal where only the unfolded `set`'s proofs held it (at a run-time
        -- index, by `refine_arith`)
        let gs ← match gs with
          | [g1, gj, g2, g3, g4] =>
            if ← tryClose gj (evalTactic (← `(tactic| first | decide | omega))) <||>
                gj.withContext (closeArith S gj) then
              pure [g1, g2, g3, g4]
            else pure gs
          | gs => pure gs
        match gs with
        | [g1, g2, g3, g4] =>
          let g2s := (← simpShallow S.words g2).toList
          let g3s := (← normGoal S g3).toList
          if ← (g2s ++ g3s).allM (closeValue S · (final := false)) <&&>
              closeValue S g4 (final := false) then
            return ← before s g1
          s.restore
        | _ => s.restore
    let s ← saveState
    if let some gs ← tryRun g (evalTactic (← `(tactic| refine WordsAt.write_apart ?_ _ _ ?_))) then
      match gs with
      | [g1, g2] =>
        if ← g2.withContext do assignProof g2 (← dischargeProp S (← g2.getType)) then
          return ← before s g1
        s.restore
      | _ => s.restore
  else if let some hf ← frameInto? st then
    let hfs ← Term.exprToSyntax hf.toExpr
    let s ← saveState
    if let some gs ← tryRun g (evalTactic (← `(tactic|
        refine WordsAt.of_frame ?_ $hfs (by decide) ?_))) then
      match gs with
      | [g1, g2] =>
        if ← closeValue S g2 (final := false) then return ← before s g1
        s.restore
      | _ => s.restore
  closeWordsEach S g (if top then left? else none)

/-- A `Readable` or `Writable` atom: a part of a region of the context, carried through the stores
and frames since (`partOf?`). -/
def regionAtom? (S : Shared) (ty : Expr) : MetaM (Option Expr) := do
  let (writable, m, a, n) ←
    if ty.isAppOfArity ``Writable 4 then pure (true, ty.getArg! 1, ty.getArg! 2, ty.getArg! 3)
    else if ty.isAppOfArity ``Readable 3 then pure (false, ty.getArg! 0, ty.getArg! 1, ty.getArg! 2)
    else return none
  let readable (r : Region) (h : Expr) : MetaM Expr :=
    if r.writable && !writable then mkAppM ``Writable.readable #[h] else pure h
  match ← partOf? S m a n writable with
  | some (.offsets r h fa hin) =>
    let lem := if writable then ``Writable.of_offsets else ``Readable.of_offsets
    return some (← mkAppM lem #[← readable r h, fa.eq, r.addr.eq, hin])
  | some (.bounds r h h₁ h₂) =>
    let lem := if writable then ``Writable.sub else ``Readable.sub
    return some (← mkAppM lem #[← readable r h, h₁, h₂])
  | none => return none

/-- Close one atom of a target: an assumption; else in the normal form (the stores' addresses read)
a region, the words along the stores, read-only bytes, a field (`fieldOn`), a value or a fact. -/
def closeAtom (S : Shared) (g : MVarId) (normed := false) : TacticM (List MVarId) := g.withContext do
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  if ty.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return []
  if ← Rust.timed "atom: assumption" (tryClose g (evalTactic (← `(tactic| with_reducible assumption)))) then return []
  -- `normed`: the atoms were put in the normal form together (`closeAtomsFrame`)
  let normal : TacticM (Option MVarId) :=
    if normed then pure (some g) else
      traced (fun r => return m!"normal form: " ++ match r with
          | .ok none => m!"closed" | .ok (some _) => m!"done" | .error _ => m!"error")
        (normGoal S g)
  let some g' ← normal | return []
  let ty := (← instantiateMVars (← g'.getType)).consumeMData
  let ext : TacticM Bool := tryClose g' (evalTactic (← `(tactic| refine_ext [$(S.lemmas),*])))
  if ty.isAppOf ``Readable || ty.isAppOf ``Writable then
    return if ← (do assignProof g' (← Rust.timed "atom: region" (regionAtom? S ty))) <||> ext then []
      else [g']
  if ty.isAppOf ``WordsAt then
    -- a hypothesis on the same memory that is the atom up to unfolding (a callee's entry atom
    -- over a projection of the caller's value, held since the caller's own entry as `WordsAt` or
    -- as `Atom.Holds … (.words …)`, which is `WordsAt` by `rfl`): tried before the words are
    -- closed or left one by one
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let dty ← instantiateMVars d.type
      let mem? :=
        if dty.isAppOfArity ``WordsAt 5 then some (dty.getArg! 0)
        else if dty.isAppOfArity ``Atom.Holds 4 && (dty.getArg! 3).isAppOf ``Atom.words then
          some (dty.getArg! 2)
        else none
      unless mem? == some (ty.getArg! 0) do continue
      let s ← saveState
      let same : Bool ← try withDefault (isDefEq dty ty) catch _ => pure false
      if same then
        g'.assign d.toExpr
        return []
      s.restore
    -- the words that do not close, each left as its own equation (`closeWordsEach`'s `left?`)
    let left ← IO.mkRef []
    if ← Rust.timed "atom: words" (closeWords S g' (left? := some left)) then return ← left.get
    return if ← ext then [] else [g']
  if ty.isAppOfArity ``ReadOnlyAt 3 then
    return if ← (do assignProof g' (← Rust.timed "atom: read-only section"
        (readOnlyOn S (ty.getArg! 0) (ty.getArg! 2)))) <||> ext then []
      else [g']
  if ty.isAppOfArity ``Field.holds 2 then
    if ← (do assignProof g' (← Rust.timed "atom: field" (fieldOn S (ty.getArg! 0) (ty.getArg! 1)))) then
      return []
    for closer in ← fieldClosers.get do
      if let some gs ← Rust.timed "atom: field, a registered closer" (closer S g') then return gs
    return if ← ext then [] else [g']
  return if ← Rust.timed "atom: value" (closeValue S g') <||> ext then [] else [g']

/-- The elements of a literal list term (`[x, y]`, each tail in weak head normal form). -/
def listElems? (e : Expr) : MetaM (Option (Array Expr)) := do
  let mut cur ← whnfR (← instantiateMVars e)
  let mut out := #[]
  repeat
    match_expr cur with
    | List.cons _ hd tl =>
      out := out.push hd
      cur ← whnfR tl
    | List.nil _ => return some out
    | _ => return none
  return none

/-- `x ∈ xs` for the element at index `i` of the literal list `xs` (`List.Mem.head`,
`List.Mem.tail`). -/
partial def memAt (xs : Expr) (i : Nat) : MetaM Expr := do
  let xs ← whnfR xs
  let_expr List.cons α hd tl := xs | throwError "memAt"
  if i == 0 then return mkApp3 (mkConst ``List.Mem.head [Level.zero]) α hd tl
  let h ← memAt tl (i - 1)
  let x ← match_expr (← inferType h) with
    | List.Mem _ x _ => pure x
    | _ => throwError "memAt"
  return mkApp5 (mkConst ``List.Mem.tail [Level.zero]) α x hd tl h

/-- `InRegions regions a n` without arithmetic: `a` at a literal offset from the start of a
region hypothesis (`Readable`, `Writable`) with the same base, its bytes inside the region's
length, and the region one of `regions` as written (`⟨start.toNat, len⟩`):
`InRegion.of_base` from the region's bound below 4 GiB. -/
def inRegionsByBase? (regionsE a n : Expr) : MetaM (Option Expr) := do
  let some nv ← (evalNat n).run | return none
  let some elems ← listElems? regionsE | return none
  let fa ← addrOf a
  for r in ← regions do
    unless r.addr.base == fa.base do continue
    let some len := r.len | continue
    let d := dist fa.val r.addr.val
    unless d + nv ≤ len do continue
    let target ← mkAppM ``MemoryRegion.mk #[← toNatE r.start, r.lenE]
    let mut idx? : Option Nat := none
    for i in [0:elems.size] do
      if ← withReducible (isDefEq elems[i]! target) then
        idx? := some i
        break
    let some i := idx? | continue
    let offE := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit d)
    let hoff ← mkDecideProof (← mkEq (← mkAppM ``HSub.hSub #[fa.off, r.addr.off]) offE)
    let ha ← mkAppM ``addr_add_of_offsets #[r.addr.eq, fa.eq, hoff]
    let hk ← mkDecideProof (← mkLe' (← mkAdd' (← toNatE offE) n) r.lenE)
    let hin ← mkAppM ``InRegion.of_base #[r.low, ha, hk]
    let hmem ← memAt regionsE i
    return some (← mkAppM ``InRegions.of_mem_inRegion #[hmem, hin])
  return none

/-- A frame `RamWriteFrame o m regions`: each store of `m` inside the regions
(`RamWriteFrame.memStore`), a call's frame inside them (`RamWriteFrame.trans`), down to the frame
hypothesis or `o` itself; each inclusion a side goal (`refine_arith`, recorded). -/
partial def frameProof? (S : Shared) (o m regions : Expr) : MetaM (Option Expr) := do
  if o == m then return some (← mkAppM ``RamWriteFrame.refl #[o, regions])
  for d in ← hypsWithHead ``RamWriteFrame do
    let t ← instantiateMVars d.type
    if t.getArg! 1 == m then
      if ← withReducible (isDefEq t (← mkAppM ``RamWriteFrame #[o, m, regions])) then
        return some d.toExpr
  if m.isAppOfArity ``memStore 6 then
    let some h ← frameProof? S o (m.getArg! 2) regions | return none
    let n := m.getArg! 4
    let inTy ← mkAppM ``InRegions #[regions, m.getArg! 3, ← mkAppM ``HDiv.hDiv #[n, mkNatLit 8]]
    let some hin ← cached S inTy (do
        -- with the engines `rust` and `native`: by the store's offset in a region, else by
        -- arithmetic
        if S.engine then
          if let some nb ← (evalNat n).run then
            if let some h ← inRegionsByBase? regions (m.getArg! 3) (mkNatLit (nb / 8)) then
              return some (← mkExpectedTypeHint h inTy)
        proveArith S inTy) | return none
    return some (← mkAppM ``RamWriteFrame.memStore #[h, m.getArg! 5, hin])
  if let some hf ← frameInto? m then
    let t ← instantiateMVars hf.type
    let some h ← frameProof? S o (t.getArg! 0) regions | return none
    let wTy ← mkAppM ``RegionsWithin #[t.getArg! 2, regions]
    let some hw ← cached S wTy (proveArith S wTy) | return none
    return some (← mkAppM ``RamWriteFrame.trans #[h, hf.toExpr, hw])
  return none

/-- Close a frame goal `RamWriteFrame o m regions` (`frameProof?`), its stores' addresses in the
normal form (`normStores`); the goal left, if any. -/
def closeFrame (S : Shared) (g : MVarId) : TacticM (List MVarId) := do
  let some g ← normGoal S g | return []
  g.withContext do
    let ty := (← instantiateMVars (← g.getType)).consumeMData
    if ty.isAppOfArity ``RamWriteFrame 3 then
      -- natively first: one lemma per store, its region by offsets
      if let some sess ← memSession S then
        if let some p ← sess.frame? ty then
          g.assign p
          return []
      if ← assignProof g (← frameProof? S (ty.getArg! 0) (ty.getArg! 1) (ty.getArg! 2)) then
        return []
    return [g]

/-- The frame goal of a relation, its layout read, closed (`closeFrame`); the goals left. -/
def closeFrameOf (S : Shared) (gf : MVarId) : TacticM (List MVarId) := do
  let some gf ← Rust.timed "frame: layout read (simpShallow)" (simpShallow S.layout gf) | return []
  traced (fun r => return m!"the frame: " ++ match r with
      | .ok [] => m!"closed"
      | .ok gs => m!"{gs.length} left"
      | .error _ => m!"failed")
    (closeFrame S gf)

/-- A target's atoms whose list depends on a condition the layout's reading does not decide (`if
status = 0 then [.mem …] else []`, the status a parameter known by a fact `status = 1 ∨ status =
2`): the condition, or its negation, proved from the context (`dischargeProp`, `refine_arith`)
and the `if` replaced by its branch (`if_pos`, `if_neg`), a few at most. -/
def decideAtomConds (S : Shared) (g : MVarId) : MetaM MVarId := g.withContext do
  let mut g := g
  for _ in [0:8] do
    let ty ← instantiateMVars (← g.getType)
    -- an `if` whose value is a list of atoms (not one inside a value: a `cmov`'s)
    let some e := ty.find? fun e => e.isAppOfArity ``ite 5 && (e.getArg! 1).hasFVar &&
        (e.getArg! 0).isAppOfArity ``List 1 && (e.getArg! 0).appArg!.isConstOf ``Atom
      | return g
    let (α, c, inst, t, f) := (e.getArg! 0, e.getArg! 1, e.getArg! 2, e.getArg! 3, e.getArg! 4)
    let lvls := e.getAppFn.constLevels!
    let eq? ← do
      if let some h ← dischargeProp S (mkNot c) then
        pure (some (mkAppN (mkConst ``if_neg lvls) #[c, inst, h, α, t, f]))
      else if let some h ← dischargeProp S c then
        pure (some (mkAppN (mkConst ``if_pos lvls) #[c, inst, h, α, t, f]))
      else pure none
    let some eq := eq? | return g
    let r ← g.rewrite ty eq
    g ← g.replaceTargetEq r.eNew r.eqProof
  return g

/-- Close the atoms goal `Atom.All code args mem atoms` and the frame goal of a relation; returns
the goals left. -/
def closeAtomsFrame (S : Shared) (ga gf : MVarId) : TacticM (List MVarId) := do
  let mut left := []
  let ga? ← Rust.timed "atoms: layout read" (simpAtoms S.layout ga)
  let ga? ← match ga? with
    | some ga => some <$> Rust.timed "atoms: conditions decided" (decideAtomConds S ga)
    | none => pure none
  if let some ga := ga? then
    -- with the engines `rust` and `native`, the atoms in one normal form, one `simp` whose cache
    -- they share (the values of a long block share most of their terms; one `simp` per atom
    -- normalizes them again)
    -- natively: the UIR's abbreviations unfolded first, so that a side written with them and one
    -- written without are the same term (else `simp`'s matching of a lemma with a repeated
    -- variable compares two large terms equal only up to unfolding, level by level, which can
    -- hang on a long block)
    let ga ← Rust.timed "atoms: unfoldReducible" do
      if S.native then
        ga.replaceTargetDefEq (← Native.unfoldReducible (← instantiateMVars (← ga.getType)))
      else pure ga
    let ga? ← if S.engine then
        traced (fun r => return m!"the atoms' normal form: " ++ match r with
          | .ok none => m!"closed" | .ok (some _) => m!"done" | .error _ => m!"error")
          (normGoal S ga (reuse := true))
      else pure (some ga)
    let some ga := ga? | return left ++ (← Rust.timed "phase: frame" (closeFrameOf S gf))
    let mut k : Nat := 0
    let gs ← Rust.timed "atoms: conjunction split" (splitAnd ga)
    -- natively, the atoms that are equations of values aligned together first: one call reads
    -- the terms they share once
    if S.native && ga?.isSome then
      let eqs ← gs.toArray.filterM fun g' => do
        let ty ← instantiateMVars (← g'.getType)
        let some (α, _, _) := ty.eq? | return false
        return α.isAppOfArity ``BitVec 1
      Rust.timed "atoms: aligned natively, together" (Native.alignAll eqs)
    for g' in gs do
      if ← g'.isAssigned then
        Rust.debug s!"atom {k}: closed (aligned natively)"
        k := k + 1
        continue
      left := left ++ (← traced (fun r => return m!"atom {k}: " ++ match r with
          | .ok [] => m!"closed"
          | .ok gs => m!"{gs.length} left"
          | .error _ => m!"failed")
        (do
          -- natively, the shared normal form is the atom's: not normalized again; an atom that
          -- does not close so is tried again with its own normal form
          if S.native && ga?.isSome then
            let s ← saveState
            let left ← closeAtom S g' (normed := true)
            if left.isEmpty then return left
            s.restore
          closeAtom S g'))
      k := k + 1
  return left ++ (← Rust.timed "phase: frame" (closeFrameOf S gf))

/-- `e` with each projection of a structure instance (`{ sp := x, … }.sp`) reduced to its field. -/
def projReduce (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    let .const fn _ := e.getAppFn | return .continue
    let some info ← getProjectionFnInfo? fn | return .continue
    if info.fromClass then return .continue
    let args := e.getAppArgs
    let some x := args[info.numParams]? | return .continue
    let x ← whnfR (← instantiateMVars x)
    unless x.isAppOf info.ctorName do return .continue
    let some f := x.getAppArgs[info.numParams + info.i]? | return .continue
    return .visit (mkAppN f (args.extract (info.numParams + 1) args.size)))

/-- Each field of `x` (a structure of metavariables, `mvarsOf`) left unassigned assigned `c`'s,
through nested structures; a field of a structure that `c`'s is not (a callee's context of its own
beside the caller's `Unit`) is skipped, so that the fields before and after it are still
assigned. -/
partial def inherit (x c : Expr) : MetaM Unit := do
  let x ← instantiateMVars x
  let .const cn _ := x.getAppFn | return
  let some (.ctorInfo ci) := (← getEnv).find? cn | return
  unless isStructure (← getEnv) ci.induct do return
  let fields := getStructureFields (← getEnv) ci.induct
  let args := x.getAppArgs
  let np := args.size - fields.size
  for i in [0:fields.size] do
    let y ← instantiateMVars args[np + i]!
    let some cy ← (try some <$> mkAppM (ci.induct ++ fields[i]!) #[c] catch _ => pure none)
      | continue
    if y.isMVar then
      let _ ← isDefEq y cy
    else
      inherit y cy

/-- Unpack a callee's return `hret : L.RetRel code c' uo lo` in the goal
`_ ∧ L.Rel code c (resume) (resume)`: the returned registers become variables `q0`, `q1`, …, its
result its fields, its done atoms hypotheses `doneN` (register atoms substituted), its frame
`hframeN`; each recorded (`introduced`). -/
def introReturn (S : Shared) : TacticM Unit := do
  let qs := regVars "q"
  let hf ← withMainContext (freshName "hframe")
  let (hfI, rI, hdoneI, lvalsI, lmemI, rflI) := (mkIdent hf, mkIdent `r, mkIdent `hdone,
    mkIdent `lvals, mkIdent (← withMainContext (freshName "rmem")), mkIdent `rfl)
  let htagI := mkIdent `htag
  evalTactic (← `(tactic| (
    intro uo lo hret hacc
    clear hacc
    obtain ⟨$htagI:ident, hres, $hfI:ident⟩ := hret
    obtain ⟨$rI:ident, $rflI:ident, $hdoneI:ident⟩ := hres
    obtain ⟨$lvalsI:ident, ltag, $lmemI:ident⟩ := lo
    dsimp only at $htagI:ident $hdoneI:ident $hfI:ident)))
  withMainContext do
    let hs ← [`htag, hf].mapM fun n => return (← getLocalDeclFromUserName n).fvarId
    replaceMainGoal (← simpShallow S.layout (← getMainGoal) hs.toArray).toList
  evalTactic (← `(tactic| (
    subst $htagI:ident
    revert $hdoneI:ident
    refine args_cases (fun $[$qs]* => ?_) $lvalsI:ident
    clear $lvalsI:ident
    intro $hdoneI:ident)))
  splitValue `r
  withMainContext do
    let h ← getLocalDeclFromUserName `hdone
    replaceMainGoal (← simpShallow S.layout (← getMainGoal) #[h.fvarId]).toList
  withMainContext (registerNames .frame #[hf])
  withMainContext do
    let some hd := (← getLCtx).findFromUserName? `hdone | return
    let names ← introAtoms hd.fvarId "done"
    substRegs "q" names
    withMainContext (registerNames .rewrite names)

/-! ### Runs -/

/-- How many blocks a run takes at most: the option `x86_refine.runDepth` (default 48). -/
def runDepth (o : Options) : Nat := x86_refine.runDepth.get o

/-- What a run leaves: targets to close, and goals left. -/
structure Leaves where
  targets : List MVarId := []
  left : List MVarId := []

instance : Append Leaves := ⟨fun a b => ⟨a.targets ++ b.targets, a.left ++ b.left⟩⟩

/-- Whether `e` is a closed term. -/
def isClosed (e : Expr) : Bool := !e.hasFVar && !e.hasMVar

/-- Whether `e` is a literal: a number, an integer, a bit vector or a `Bool`. -/
def isLiteral (e : Expr) : MetaM Bool := do
  if e.isConstOf ``Bool.true || e.isConstOf ``Bool.false then return true
  return (← getNatValue? e).isSome || (← getIntValue? e).isSome || (← getBitVecValue? e).isSome

/-- A proof of `False` from `h : x = l₁` and `h' : x' = l₂` (either side of each), where the two
share a side and the other two are literals that evaluation tells apart (`5 = 3` is false). -/
def literalClash? (h h' : Expr) (p p' : Expr) : MetaM (Option Expr) := do
  let some (_, x, y) := p.eq? | return none
  let some (_, x', y') := p'.eq? | return none
  -- `h₁ : s = o₁` and `h₂ : s = o₂` for the shared side `s`
  let pick : Option (Expr × Expr × Bool × Bool) :=
    if x == x' then some (y, y', false, false) else if x == y' then some (y, x', false, true)
    else if y == x' then some (x, y', true, false) else if y == y' then some (x, x', true, true)
    else none
  let some (o₁, o₂, flip₁, flip₂) := pick | return none
  unless (← isLiteral o₁) && (← isLiteral o₂) do return none
  let some hne ← decideClosed? (mkNot (← mkEq o₁ o₂)) | return none
  let h₁ ← if flip₁ then mkEqSymm h else pure h
  let h₂ ← if flip₂ then mkEqSymm h' else pure h'
  return some (mkApp hne (← mkEqTrans (← mkEqSymm h₁) h₂))

/-- `q` of a negation `¬q`, or `a = b` of `a ≠ b`. -/
def negated? (t : Expr) : Option Expr :=
  match t.not? with
  | some q => some q
  | none => if t.isAppOfArity ``Ne 3 then
      some (mkAppN (mkConst ``Eq t.getAppFn.constLevels!) t.getAppArgs) else none

/-- A proof of `False` from a branch's condition `hc` (in the normal form) without arithmetic: a
closed condition that evaluates to false; a hypothesis that is its negation (or, for `hc : ¬p`, a
hypothesis `p`); an equation of a term with a literal where a hypothesis gives the term another
literal (a switch's `x = 2` where `x = 1` is known), decided by evaluation (`literalClash?`). -/
def decidedFalse? (hc : LocalDecl) : MetaM (Option Expr) := do
  let p := (← instantiateMVars hc.type).cleanupAnnotations
  if isClosed p then
    if let some h ← decideClosed? (mkNot p) then return some (mkApp h hc.toExpr)
  let neg? := negated? p
  for d in ← getLCtx do
    if d.isImplementationDetail || d.fvarId == hc.fvarId then continue
    let t := (← instantiateMVars d.type).cleanupAnnotations
    if let some q := neg? then
      if t == q then return some (mkApp hc.toExpr d.toExpr)
    if let some q := negated? t then
      if q == p then return some (mkApp d.toExpr hc.toExpr)
    if let some h ← literalClash? hc.toExpr d.toExpr p t then return some h
  return none

/-- Normalize a lifted branch's condition `hc` and close the branch if it contradicts what is
known: without arithmetic (`decidedFalse?`: a condition decided false, its negation known, another
literal known for the same term), else by `refine_arith` from `hc`. The branch's goal, or `none` if
it closed. -/
def branchContradicts (S : Shared) (g : MVarId) : TacticM (Option MVarId) := g.withContext do
  let some hc := (← getLCtx).findFromUserName? `hc | return some g
  let some g ← normGoal S g hc.fvarId | return none
  let s ← saveState
  let closed ← g.withContext do
    let some hc := (← getLCtx).findFromUserName? `hc | return false
    if let some h ← decidedFalse? hc then
      g.assign (← mkFalseElim (← g.getType) h)
      return true
    closeArith S (← g.exfalso) #[← instantiateMVars hc.type]
  if closed then return none
  s.restore
  for closer in ← branchClosers.get do
    let g' ← g.exfalso
    if ← Rust.timed "branch: a registered closer" (closer S g') then return none
    s.restore
  return some g

end Tactic

open Tactic

/-! ### The tactics -/

/-- `refine_arith [lemmas]`: an arithmetic goal on addresses and values (a guard's bounds, a
region's inclusion, a branch's contradiction): the regions' definitions and `lemmas` rewritten in
the goal, then bit vectors read as numbers (bit masks by a literal as remainders and quotients,
`refine_arith_simp`) and `omega`, on the hypotheses that share an atom with the goal
(`focusedOmega`). -/
syntax (name := refineArith) "refine_arith" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| refine_arith $[[$ls,*]]?) => do
    let S ← Shared.new (ls.map (·.getElems) |>.getD #[])
    let g ← getMainGoal
    unless ← g.withContext (closeArith S g) do throwError "refine_arith: failed"
    replaceMainGoal []

/-- The state `store_disch` keeps for the declaration it runs in (`Shared`, by the declaration's
name): as `simp`'s discharger it runs once per side goal, and the apartness of one store and one
load comes up again in each goal that reads the load, so what it proves is recorded across its
calls (reused only while the proof's free variables are in context, `cached`). -/
initialize storeDischState : IO.Ref (Option (Name × Shared)) ← IO.mkRef none

/-- `store_disch`: a side goal of `store_norm`: a closed fact by evaluation, two ranges apart (two
offsets of one base by evaluation, two addresses inside two regions that are apart, else as
numbers), anything else (a load outside a frame's regions) by `refine_arith`; each recorded for the
declaration (`storeDischState`). -/
elab "store_disch" : tactic => do
  let key := (← Term.getDeclName?).getD .anonymous
  let S ← match ← storeDischState.get with
    | some (k, S) => if k == key then pure S else Shared.new #[]
    | none => Shared.new #[]
  storeDischState.set (some (key, S))
  let g ← getMainGoal
  let some p ← g.withContext do dischargeProp S (← g.getType)
    | throwError "store_disch: failed"
  g.assign p
  replaceMainGoal []

/-- `refine_norm [lemmas] (at h)?`, the lemmas optional: the normal form `x86_refine` compares the
levels' values in: the layout read, the step equations' arithmetic folded (`Lift/Eval.lean`),
`refine_norm`, the user's `lemmas`, loads after stores and frames resolved (`store_norm`, side
goals as `store_disch`) and rewritten with the equations `x86_refine` introduced. -/
syntax "refine_norm" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (" at " ident)? : tactic

elab_rules : tactic
  | `(tactic| refine_norm $[[$ls,*]]? $[at $h]?) => withMainContext do
    let S ← Shared.new (ls.map (·.getElems) |>.getD #[])
    let h? ← h.mapM fun h => return (← getLocalDeclFromUserName h.getId).fvarId
    replaceMainGoal (← normGoal S (← getMainGoal) h?).toList

namespace Tactic

-- After the tactics, which read literals with `Sep.bvLit?` (opened above): declared earlier in
-- this namespace, this name would take precedence over it.
/-- The value of a 64-bit literal. -/
def bvLit? (e : Expr) : MetaM (Option Nat) := do
  let some ⟨n, v⟩ ← getBitVecValue? e | return none
  return if n == 64 then some v.toNat else none

end Tactic

end X86Proofs.Refine
