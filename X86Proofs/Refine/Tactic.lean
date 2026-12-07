import X86Proofs.Refine.Lemma.Atom
import X86Proofs.Refine.Lemma.Store
import X86Proofs.Refine.Lemma.Norm
import X86Proofs.Refine.Lemma.Masks
import X86Proofs.Refine.Lemma.Words
import X86Proofs.Refine.Lemma.Placed
import X86Proofs.Refine.Lemma.CopyFill
import X86Proofs.Lift.Generated.Values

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

**Side goals.** A load or a store apart from another: two offsets of one base by evaluation
(`RangeApart.of_offsets`); two addresses inside two regions (the hypotheses of `readable` and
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

`refine_ext` and `refine_post` are extension points: further closers for guards and atoms, and a
last normalization pass. What `x86_refine` cannot close is left as the goal of the atom or guard.
`set_option trace.x86_refine true` traces the steps with their heartbeats (`traced`).
The user's `lemmas` are correspondence lemmas (pure facts about values) and UIR definitions to
unfold.
-/

/-- How many blocks `x86_refine` runs a function at most from a label before it leaves the run as a
goal (`set_option x86_refine.runDepth 80 in`). A long block cut into pieces
(`tools/lift/cfg.py`, `split_blocks`) is as many blocks: Sha2's compression loops are 37 and 33. -/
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
  withTraceNode `x86_refine (fun r => do
    let used := ((← IO.getNumHeartbeats) - start) / 1000
    return m!"{← msg r} ({used} heartbeats)") x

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

/-- A state for one tactic, with the user's `lemmas`. -/
def Shared.new (lemmas : SimpArgs) : TacticM Shared := do
  let arith ← mkSimpContext (← `(tactic| simp -failIfUnchanged only [InRegions, InRegion, Outside,
    RegionsWithin, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
    exists_eq_or_imp, exists_eq_left, $lemmas,*])) (eraseLocal := false)
  let bv ← mkSimpContext (← `(tactic| simp -implicitDefEqProofs -failIfUnchanged only
    [bitvec_to_nat, refine_arith_simp, toInt_eq_biased, decide_eq_true_eq,
      decide_eq_false_iff_not]))
    (eraseLocal := false)
  let norm ← mkSimpContext (← `(tactic|
    simp (config := { bitVecOfNat := false, maxSteps := 10000000, failIfUnchanged := false })
      only [refine_layout, refine_norm, Lift.reduceAddOffset, Lift.reduceSubOffset,
    Lift.reduceAddNeg, Lift.reduceSubNeg, BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceMul,
    BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceXOr, BitVec.reduceToNat, BitVec.reduceSetWidth,
    BitVec.reduceOfNat, Nat.reduceDiv,
    add_zero_lit, sub_zero_lit, BitVec.setWidth_eq, Value.get_mk_setWidth,
    Bool.not_true, Bool.not_false, not_true_eq_false, not_false_eq_true, Classical.not_not,
    $lemmas,*])) (eraseLocal := false)
  let layout ← mkSimpContext (← `(tactic| simp -failIfUnchanged only [refine_layout,
    Option.some.injEq])) (eraseLocal := false)
  let words ← mkSimpContext (← `(tactic|
    simp (config := { bitVecOfNat := false, failIfUnchanged := false }) only [wordAddr,
      Nat.reduceDiv, Nat.reduceMul, Nat.one_mul, BitVec.reduceOfNat, add_zero_lit,
      Lift.reduceAddOffset, Lift.reduceSubOffset]))
    (eraseLocal := false)
  let resume ← mkSimpContext (← `(tactic| simp -failIfUnchanged only [StackFrame.resume, cfg_eval,
    refine_layout, decide_eq_true_eq])) (eraseLocal := false)
  return { lemmas, arith := arith.ctx, arithProcs := arith.simprocs, bv := bv.ctx,
           bvProcs := bv.simprocs, norm := norm.ctx, normProcs := norm.simprocs,
           layout := (layout.ctx, layout.simprocs), words := (words.ctx, words.simprocs),
           resume := (resume.ctx, resume.simprocs), normCache := ← IO.mkRef (#[], none),
           proofs := ← IO.mkRef {}, stores := ← IO.mkRef {} }

/-- The proof of `ty` recorded, if its free variables are in context; else `prove`'s, recorded. -/
def cached (S : Shared) (ty : Expr) (prove : MetaM (Option Expr)) : MetaM (Option Expr) := do
  let ty ← instantiateMVars ty
  let lctx ← getLCtx
  if let some (p, fvs) := (← S.proofs.get)[ty]? then
    if fvs.all lctx.contains then return some p
  let some p ← prove | return none
  let p ← instantiateMVars p
  unless p.hasMVar do
    let fvs := ((CollectFVars.main p) {}).fvarIds
    S.proofs.modify (·.insert ty (p, fvs))
  return some p

/-! ### Arithmetic -/

/-- The argument positions of an arithmetic or logical operation, through which `arithAtoms` looks
for atoms. -/
def arithArgs? (e : Expr) : Option (List Nat) :=
  match e.getAppFn.constName? with
  | some ``HAdd.hAdd | some ``HSub.hSub | some ``HMul.hMul | some ``HDiv.hDiv
  | some ``HMod.hMod | some ``HPow.hPow | some ``HShiftLeft.hShiftLeft | some ``HAnd.hAnd =>
    some [4, 5]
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
others, and each disjunction among them doubles `omega`'s cases. -/
def focusedOmega (S : Shared) (g : MVarId) (extra : Array Expr := #[]) : MetaM Bool := do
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
        if (arithArgs? t).isSome then facts := facts.push (d.fvarId, ← arithAtoms t)
      let mut keep : Std.HashSet FVarId := {}
      let mut changed := true
      while changed do
        changed := false
        for (f, as) in facts do
          if keep.contains f || !as.any atoms.contains then continue
          keep := keep.insert f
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

/-- `refine_arith`: the goal's regions unfolded and the user's lemmas rewritten, then
`focusedOmega`, within `x86_refine.arithHeartbeats` (`withAttemptBudget`). -/
def closeArith (S : Shared) (g : MVarId) (extra : Array Expr := #[]) : MetaM Bool :=
  withAttemptBudget do
  let s ← saveState
  try
    let (r, _) ← simpTarget g S.arith S.arithProcs
    let some g := r | return true
    if ← focusedOmega S g extra then return true
    s.restore
    return false
  catch _ =>
    s.restore
    return false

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

/-- The value of a 64-bit literal. -/
def bvLit? (e : Expr) : MetaM (Option Nat) := do
  let some ⟨n, v⟩ ← getBitVecValue? e | return none
  return if n == 64 then some v.toNat else none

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

/-- A proof of `RangeApart a n b k`: two offsets of one base by evaluation; two addresses inside two
regions by their offsets, once the regions are apart (proved once per pair, `cached`). -/
def apartProof? (S : Shared) (a n b k : Expr) : MetaM (Option Expr) := do
  let some nv ← (evalNat n).run | return none
  let some kv ← (evalNat k).run | return none
  let fa ← addrOf a
  let fb ← addrOf b
  if fa.base == fb.base then
    unless nv ≤ dist fb.val fa.val && kv ≤ dist fa.val fb.val do return none
    let h ← mkDecideProof (mkAnd (← mkLe' n (← subToNat fb.off fa.off))
      (← mkLe' k (← subToNat fa.off fb.off)))
    return some (← mkAppM ``RangeApart.of_offsets #[fa.eq, fb.eq, h])
  let rs ← regions
  let some ra := regionOf? rs fa nv | return none
  let some rb := regionOf? rs fb kv | return none
  let some hap ← cached S (← apartProp ra rb) do proveArith S (← apartProp ra rb) | return none
  let hin ← mkDecideProof (mkAnd (← insideProp fa ra n) (← insideProp fb rb k))
  return some (← mkAppM ``RangeApart.of_regions
    #[fa.eq, ra.addr.eq, fb.eq, rb.addr.eq, ra.low, rb.low, hap, hin])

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
      let mut f := mkAppN (mkConst ``RangeApart.of_toNat) #[args[0]!, args[2]!, args[1]!, args[3]!]
      let mut ty ← inferType f
      for _ in [0:3] do
        let .forallE _ q b _ := ty | return none
        let some h ← cached S q (proveArith S q) | return none
        f := mkApp f h
        ty := b.instantiate1 h
      return some f
    proveArith S p

/-- `dischargeProp` as `simp`'s discharger. -/
def discharger (S : Shared) : Simp.Discharge := fun e => dischargeProp S e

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
  let (same, other) := rs.partition (·.addr.base == fa.base)
  for r in same ++ other do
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

/-- The length of a function's code bytes (`FuncCode.bytes fc`), by term, as `listLength?` counts
it: once per function in a file, whatever the stores and labels. -/
initialize codeLengths : IO.Ref (Std.HashMap Expr Nat) ← IO.mkRef {}

/-- `n ≤ fc.bytes.length`, `n` the length of the function's code bytes (a literal list): `n` and
the proof, decided by the kernel once per proof (`cached`). -/
def codeLength? (S : Shared) (fc : Expr) : MetaM (Option (Nat × Expr)) := do
  let fc ← instantiateMVars fc
  let bytes ← mkAppM ``X86Proofs.VM.FuncCode.bytes #[fc]
  let n ← match (← codeLengths.get)[fc]? with
    | some n => pure n
    | none =>
      let some n ← listLength? bytes | return none
      codeLengths.modify (·.insert fc n)
      pure n
  let ty ← mkLe' (mkNatLit n) (← mkAppM ``List.length #[bytes])
  let some h ← cached S ty (some <$> mkDecideProof ty) | return none
  return some (n, h)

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

/-- A load's guard `LoadOk m a n` inside a section a `readOnly` atom names (its address a closed
term), the atom carried to `m` (`readOnlyOn`): `ReadOnlyAt.loadOk`, the bounds decided. -/
def readOnlyLoadOk? (S : Shared) (m a n : Expr) : MetaM (Option Expr) := do
  let some nv ← (evalNat n).run | return none
  let hyps ← hypsWithHead ``ReadOnlyAt
  if hyps.isEmpty then return none
  let some av ← closedBv? a | return none
  for d in hyps do
    let s := (← instantiateMVars d.type).getArg! 0
    let some (addr, size, chunkSize, _, _) ← sectionLit? s | continue
    unless addr ≤ av && av + nv ≤ addr + size && nv ≤ chunkSize && av + nv ≤ 2 ^ 32 do continue
    let some h ← readOnlyOn S s m | continue
    let offE := mkNatLit (av - addr)
    let bytes ← mkAppM ``ImageSection.bytes #[s]
    let hc ← mkDecideProof (← mkLe' n (← mkAppM ``Prelude.Bytes.Chunked.chunkSize #[bytes]))
    let hle ← mkDecideProof
      (← mkLe' (← mkAdd' offE n) (← mkAppM ``Prelude.Bytes.Chunked.size #[bytes]))
    let ha ← mkDecideProof (← mkEq (← mkAdd' (← mkAppM ``ImageSection.address #[s])
      (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) offE)) a)
    let hlow ← mkDecideProof (← mkLe' (← mkAdd' (← toNatE a) n) (mkNatLit (2 ^ 32)))
    return some (← mkAppM ``ReadOnlyAt.loadOk #[h, offE, hc, hle, ha, hlow])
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
  let some bv ← closedBv? b | return none
  let mut seen : Array Expr := #[]
  for d in hyps do
    let s := (← instantiateMVars d.type).getArg! 0
    if seen.contains s then continue
    seen := seen.push s
    let some (addr, size, chunkSize, base, chunks) ← sectionLit? s | continue
    unless addr ≤ bv && bv + wv / 8 ≤ addr + size && wv / 8 ≤ chunkSize do continue
    let some h ← readOnlyOn S s m | continue
    let off := bv - addr
    let v := (List.range (wv / 8)).foldl
      (fun acc j => acc + (chunkedByte chunkSize base chunks (off + j) <<< (8 * j))) 0
    -- the literal as the normal form writes one (`OfNat.ofNat`, not `BitVec.ofNat`, which the
    -- normal form turns into a cast)
    let vE := mkApp3 (mkConst ``OfNat.ofNat [Level.zero]) (mkApp (mkConst ``BitVec) w)
      (mkRawNatLit v) (mkApp2 (mkConst ``BitVec.instOfNat) w (mkRawNatLit v))
    let offE := mkNatLit off
    let bytes ← mkAppM ``ImageSection.bytes #[s]
    let w8 ← mkAppM ``HDiv.hDiv #[w, mkNatLit 8]
    let read ← mkAppM ``chunkedRead #[bytes, offE, w8]
    let hv ← mkDecideProof (← mkEq (← mkAppM ``bytesMatch #[read, vE]) (mkConst ``Bool.true))
    let hc ← mkDecideProof (← mkLe' w8 (← mkAppM ``Prelude.Bytes.Chunked.chunkSize #[bytes]))
    let hle ← mkDecideProof
      (← mkLe' (← mkAdd' offE w8) (← mkAppM ``Prelude.Bytes.Chunked.size #[bytes]))
    let ha ← mkDecideProof (← mkEq (← mkAdd' (← mkAppM ``ImageSection.address #[s])
      (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) offE)) b)
    let q ← mkAppM ``ReadOnlyAt.memLoad #[h, offE, ← mkAppM ``bytesMatch_spec #[hv], hc, hle, ha]
    return some (vE, q)
  return none

/-! ### Fields

A `.field F` atom (`Refine/Field.lean`) is carried as a load of its read regions would be read: past
a store whose bytes miss each of them (`RangeApart`, by `dischargeProp`: offsets of one base, two
regions apart, else arithmetic), past a write frame whose regions each lies outside (`Outside`, by
`dischargeProp`, else `refine_regions`). -/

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
        | none => pure ((← closedNat? k).map mkNatLit |>.getD k)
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
    let some h ← dischargeProp S (mkApp4 (mkConst ``RangeApart) a nE b k) | return none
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
the frame's `regions` (`outsideProof?`). -/
def readsOutsideProof? (S : Shared) (regs : Array (Expr × Expr × Option Expr)) (regions : Expr) :
    TacticM (Option Expr) := do
  let mut p ← mkAppM ``ReadsOutside.nil #[regions]
  for (s, k, b?) in regs.reverse do
    let b := b?.getD (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) s)
    let some h ← outsideProof? S (mkApp3 (mkConst ``Outside) regions b k) | return none
    p ← mkAppM (if b?.isSome then ``ReadsOutside.cons_toNat else ``ReadsOutside.cons) #[h, p]
  return some p

/-- `F.holds m` (a `.field F` atom) on the store `m`: a hypothesis on `m` itself (an atom of the
location, a callee's done atom), else on an earlier store, carried through each store after it
whose bytes miss the field's read regions (`Field.memStore`; a copy's, `Field.memCopy`: a copy is
opaque, to the kernel too) and each write frame into it (a call's, `RamWriteFrame o m regions`)
whose regions they lie outside (`Field.produce`); recorded. A field is
recognized by its head `Field.holds`: one written as a structure instance reduces to its
proposition, which is then an ordinary fact. -/
partial def fieldOn (S : Shared) (F m : Expr) : TacticM (Option Expr) := do
  for d in ← hypsWithHead ``Field.holds do
    let t ← instantiateMVars d.type
    unless t.isAppOfArity ``Field.holds 2 && t.getArg! 1 == m do continue
    if ← withReducible (isDefEq (t.getArg! 0) F) then return some d.toExpr
  let ty := mkApp2 (mkConst ``Field.holds) F m
  if let some (p, fvs) := (← S.proofs.get)[ty]? then
    if fvs.all (← getLCtx).contains then return some p
  let some regs ← fieldReads? F | return none
  -- a store: its memory before, its address, its bytes, its value
  let store? : Option (Expr × Expr × Expr × Expr) ←
    if m.isAppOfArity ``memStore 6 then
      let n := m.getArg! 4
      let nb ← match ← (evalNat n).run with
        | some nv => pure (mkNatLit (nv / 8))
        | none => mkAppM ``HDiv.hDiv #[n, mkNatLit 8]
      pure (some (m.getArg! 2, m.getArg! 3, nb, m.getArg! 5))
    else pure none
  let p? ← do
    if let some (inner, a, nb, v) := store? then
      let some h ← fieldOn S F inner | pure none
      let some hm ← readsMissProof? S regs a nb | pure none
      pure (some (← mkExpectedTypeHint (← mkAppM ``Field.memStore #[F, h, v, hm]) ty))
    else if m.isAppOfArity ``Lift.memCopy 4 then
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
  if let some (v, q) ← readOnlyLoad? S args[2]! b w wv then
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
      let some hap ← dischargeProp S
          (mkApp4 (mkConst ``RangeApart) a (mkNatLit (nv / 8)) b (mkNatLit (wv / 8))) | break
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
  if let some (v, q) ← wordsLoad? S cur b wv then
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
      if (← instantiateMVars d.type).isAppOfArity ``Eq 3 then
        extra ← extra.add (.fvar d.fvarId) #[] d.toExpr
    | .frame => pure ()
  let ctx := S.norm.setSimpTheorems (S.norm.simpTheorems.push extra)
  S.normCache.set (ids, some ctx)
  S.stores.set {}
  return ctx

/-- `g` (or its hypothesis `h`) in the normal form, side goals by `dischargeProp`, then
`refine_post`: the goal left, or `none` if it closed. -/
def normGoal (S : Shared) (g : MVarId) (h? : Option FVarId := none) :
    TacticM (Option MVarId) := g.withContext do
  let ctx ← normContext S
  let some loadKeys ← Simp.getSimprocDeclKeys? ``memLoadKeys | throwError "forwardLoad"
  let some storeKeys ← Simp.getSimprocDeclKeys? ``memStoreKeys | throwError "normStores"
  let procs : Simp.Simprocs := ({} : Simp.Simprocs)
    |>.addCore loadKeys ``memLoadKeys true (.inl (forwardLoad S))
    |>.addCore storeKeys ``memStoreKeys false (.inl (normStores S))
  let (r, _) ← simpGoal g ctx (S.normProcs.push procs) (discharge? := some (discharger S))
    (simplifyTarget := h?.isNone) (fvarIdsToSimp := h?.toArray)
  let some (fvs, g') := r | return none
  let post ← g'.withContext do
    match fvs[0]? with
    | some h => `(tactic| refine_post [$(S.lemmas),*] at $(mkIdent (← h.getUserName)):ident)
    | none => `(tactic| refine_post [$(S.lemmas),*])
  match ← runOn g' (evalTactic post) with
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

/-! ### Guards -/

/-- Close an access's guard: a load or a store inside a region (`loadProof?`, `storeProof?`). -/
def closeAccess (S : Shared) (g : MVarId) : TacticM Bool := g.withContext do
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  if ty.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return true
  let a := ty.getAppArgs
  if ty.isAppOfArity ``LoadOk 3 then
    if ← assignProof g (← loadProof? S a[0]! a[1]! a[2]!) then return true
    return ← assignProof g (← readOnlyLoadOk? S a[0]! a[1]! a[2]!)
  if ty.isAppOfArity ``StoreOk 6 then
    return ← assignProof g (← storeProof? S a[1]! a[2]! a[3]! a[4]! a[5]!)
  return false

/-- Close one guard of a lifted block: an access (`closeAccess`), else in the normal form (an
address loaded from memory read) an access, or the condition by an assumption, evaluation,
`refine_arith` or an extension. -/
def closeGuard (S : Shared) (g : MVarId) : TacticM Bool := g.withContext do
  if ← closeAccess S g then return true
  let s ← saveState
  let some g' ← normGoal S g | return true
  let closed ← g'.withContext do
    if ← closeAccess S g' then return true
    if ← tryClose g' (evalTactic (← `(tactic| with_reducible assumption))) then return true
    if ← assignProof g' (← decideClosed? (← instantiateMVars (← g'.getType))) then return true
    if ← closeArith S g' then return true
    tryClose g' (evalTactic (← `(tactic| refine_ext [$(S.lemmas),*])))
  unless closed do s.restore
  return closed

/-- Split a guard's conjunction and close each part; returns the parts left. -/
def closeGuards (S : Shared) (g : MVarId) : TacticM (List MVarId) := do
  let gs ← runOn g (evalTactic (← `(tactic| repeat' refine And.intro ?_ ?_)))
  let mut left := []
  for g' in gs do
    unless ← closeGuard S g' do left := left ++ [g']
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

/-- An equation of values, or a fact: by `rfl`, `ac_rfl`, an assumption (each at reducible
transparency: the terms hold whole stores), evaluation, or `refine_arith`; then, as the `final`
closer of a goal (an atom, a word), `contradiction` and `rfl` at default transparency, each with a
budget (`closeLast`). A goal that a later step tries another way (a word along a store) is not
`final`. -/
def closeValue (S : Shared) (g : MVarId) (final := true) : TacticM Bool := do
  if ← tryClose g (evalTactic (← `(tactic| first
      | with_reducible rfl | with_reducible ac_rfl | with_reducible assumption))) then
    return true
  if ← assignProof g (← decideClosed? (← instantiateMVars (← g.getType))) then return true
  if ← closeArith S g then return true
  if final then g.withContext (closeLast g) else return false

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
At a count that is not a literal, one goal for every index (`closeWordsAll`). -/
def closeWordsEach (S : Shared) (g : MVarId) : TacticM Bool := g.withContext do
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
  for w in words.reverse do
    let closed ← do
      let some w ← simpShallow S.words w | pure true
      let some w ← normGoal S w | pure true
      closeValue S w
    unless closed do
      s.restore
      return false
  return true

/-- A `WordsAt` goal after stores, from the hypothesis on the words before them: along the stores
from the last, `WordsAt.write_set'` where the UIR value is a `Vector.set` of the stored word (at a
literal or a run-time index: its address as `base + ofNat (k * j)` and its bound by
`refine_arith`; a UIR's `setIfInBounds` below the size is a `set` in the normal form),
`WordsAt.write_apart` where the store is apart; through a frame where the words lie outside its
regions; else word by word (`closeWordsEach`). Once a step's own goals are closed, the words before
it are not tried another way: if they fail, so does each step after them, and only the first
(`top`) tries its words one by one again (a later store may have written the word that failed). -/
partial def closeWords (S : Shared) (g : MVarId) (top := true) : TacticM Bool := g.withContext do
  if ← tryClose g (evalTactic (← `(tactic| with_reducible assumption))) then return true
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  unless ty.isAppOf ``WordsAt do return false
  let st := ty.getArg! 0
  let vals := ty.appArg!
  -- the words before a step whose own goals closed: they or, at the top, the words one by one
  let before (s : Tactic.SavedState) (g1 : MVarId) : TacticM Bool := do
    if ← closeWords S g1 (top := false) then return true
    s.restore
    if top then closeWordsEach S g else return false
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
  closeWordsEach S g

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
def closeAtom (S : Shared) (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  if ty.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return []
  if ← tryClose g (evalTactic (← `(tactic| with_reducible assumption))) then return []
  let some g' ← normGoal S g | return []
  let ty := (← instantiateMVars (← g'.getType)).consumeMData
  let ext : TacticM Bool := tryClose g' (evalTactic (← `(tactic| refine_ext [$(S.lemmas),*])))
  if ty.isAppOf ``Readable || ty.isAppOf ``Writable then
    return if ← (do assignProof g' (← regionAtom? S ty)) <||> ext then [] else [g']
  if ty.isAppOf ``WordsAt then
    return if ← closeWords S g' <||> ext then [] else [g']
  if ty.isAppOfArity ``ReadOnlyAt 3 then
    return if ← (do assignProof g' (← readOnlyOn S (ty.getArg! 0) (ty.getArg! 2))) <||> ext then []
      else [g']
  if ty.isAppOfArity ``Field.holds 2 then
    return if ← (do assignProof g' (← fieldOn S (ty.getArg! 0) (ty.getArg! 1))) <||> ext then []
      else [g']
  return if ← closeValue S g' <||> ext then [] else [g']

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
    let some hin ← cached S inTy (proveArith S inTy) | return none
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
      if ← assignProof g (← frameProof? S (ty.getArg! 0) (ty.getArg! 1) (ty.getArg! 2)) then
        return []
    return [g]

/-- Close the atoms goal `Atom.All code args mem atoms` and the frame goal of a relation; returns
the goals left. -/
def closeAtomsFrame (S : Shared) (ga gf : MVarId) : TacticM (List MVarId) := do
  let mut left := []
  if let some ga ← simpShallow S.layout ga then
    for g' in ← runOn ga (evalTactic (← `(tactic| repeat' refine And.intro ?_ ?_))) do
      left := left ++ (← closeAtom S g')
  if let some gf ← simpShallow S.layout gf then
    left := left ++ (← closeFrame S gf)
  return left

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
through nested structures. -/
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
    let cy ← mkAppM (ci.induct ++ fields[i]!) #[c]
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

end X86Proofs.Refine
