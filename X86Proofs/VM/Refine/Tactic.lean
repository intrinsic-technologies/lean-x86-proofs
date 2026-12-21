import X86Proofs.Refine.Tactic
import X86Proofs.VM.Refine.Frame
import X86Proofs.VM.Refine.AtomCore
import X86Proofs.VM.Refine.Block
import X86Proofs.VM.Table

/-!
# `x86_refine`: a UIR block against a lifted function, by its layout

`x86_refine [lemmas]` closes, or reduces to what it cannot decide, the obligation of one UIR label
of a layout of one function (`VM/Refine/Layout.lean`):

```lean
L.BlockSimulation img label
```

`L` is a constant (`def layout : Layout program dialect fn π Ctx`), and the helper definitions its
atoms are written with are tagged `refine_layout`. The normal form, the guards, the atoms' and the
frames' closers and the record of the side goals proved across the steps (`Shared`) are
`Refine/Tactic.lean`'s. The steps:

1. **Unpacking the relation.** The function's placement is introduced (`hplaced :
   fn.code.Placed π img.code`, the obligation's hypothesis). The location at the label's block
   (`start l`, read from the layout; a label the layout does not refine, `start l = none`, closes
   here) becomes
   `⟨block, ⟨(a0 :: a1 :: … :: []).toArray, _⟩, mem⟩` (`args_cases`, one variable per register,
   `Reg.count` of them), the parameters are split into their fields (named after them), and each
   atom becomes a hypothesis `atomN` (a region also gives its bound below 4 GiB; a `words` atom one
   `wordN` per index); a register atom `aK = v` is substituted, so the location holds the layout's
   values by name (`⟨64, c.sp⟩`); a `low` atom (`aK.get 32 = v`) stays an equation the normal form
   rewrites with; a `.fact` that is an equation of a parameter (`p.rest = [some …]`) is substituted
   (`substFacts`). A layout with frames (`Layout.withFrame`, `VM/Refine/Frame.lean`) has the context
   split into the frame `fr` and the core's `c`, and a second atom of a register (the frame's
   `.gpr 7 fr.rdi`, the core's `.gpr 7 n`) is the equation of the two values, a parameter among
   them substituted.
2. **The UIR block.** The layout's fields at the label are read (`reduceField`, so that other
   labels' entries are not unfolded), the UIR block is run (`cfg_eval`; a read of a vector store
   after its writes at literal indices is read off them, `reduceGetElemSet`; the reads it leaves in
   instances, a branch's `Decidable`, by `readVectors`, which does not visit proofs) and its
   branches split (`hu`), leaving per UIR transfer what the function must do (`Layout.MatchedBy`).
3. **The function**, a block at a time (`Ahead.of_step_jump`, `_call`, `_ret`): the block's body
   read off the function (`Func.run`, its block definition, `@[cfg_block]`) and evaluated: by its
   step equation `b<k>_eval` where the environment has it (the lift's `Eval` module), its right
   side normalized at the location's values, else by `cfg_eval`; a block reached again at the same
   location (on each side of a UIR branch) is evaluated once (`evalBlock`). Then each guard closed,
   each branch split (`hc`, in the normal form, closed when it contradicts what is known), on along
   jumps to its own blocks (`Onward.jump`, the block's existence by `rfl`), until the UIR jump's
   target block, a call or a return, which it leaves as goals (a call or a return where the UIR's
   transfer is another, after a branch it cannot decide, as the goal that the branch is not taken,
   `branch_b<k>`, `namedMismatch`). A branch is dropped when its condition contradicts what is
   known: decided false, its negation known, another literal known for the same term
   (`decidedFalse?`), else by `refine_arith`. A guard: a load or a store
   inside a `readable` or `writable` region of the same base, by the offsets (`LoadOk.of_offsets`,
   `StoreOk.of_offsets`), the region carried through the block's stores and the frames of calls
   before it, the apartness from the instruction from the placement (`hplaced`: the instruction's
   bytes are code bytes, which a `writable` region misses), else from the facts, the address in the
   normal form first if that fails (a pointer loaded from the stack); any other condition in the
   normal form.
4. **The targets.** A jump's (`Layout.Rel`): the parameters matched with the UIR values element by
   element (so they are taken as they are), the atoms in the normal form and closed one by one
   (`rfl`, `ac_rfl`, an assumption, `refine_arith`, then `contradiction` and `rfl` at default
   transparency, each on a budget, `closeLast`; a region through stores and frames; a `words`
   atom along the stores, `WordsAt.write_set'` where the store is of a word and the UIR value a
   `Vector.set`, `WordsAt.write_apart`, or word by word), and the frame (each store inside the
   regions, a callee's frame inside the caller's). A call (`Layout.CallMatched`, by name): its
   continuation block read off the frame; a call of the function itself (its name the layout's) by
   `Layout.calls_self`, another function's by `Layout.calls_spec` with a hypothesis
   `Satisfies img g (Lg.spec img.code lab)` in context (the callee's contract from its layout `Lg`,
   `Layout.satisfies`); then the callee's context solved from its entry atoms (`solveContext`: a
   register atom names a field by the location's register, a `mem` atom by the stored word,
   `original` the store; a frame or a pair is solved field by field; any other field, a frame's
   `low` among them, is the caller's), its entry related, and after its return (`Layout.Resumes`:
   the returned registers and store variables, the callee's done atoms and frame hypotheses) the
   caller resumed related at the continuation, the frame's guard accepting the return address. A
   return (`Layout.RetRel`): its tag, the result matched, the done atoms, the frame.

**Addresses.** A block names its instructions' addresses as its placement's (`π.pc code j`,
`π.blockAddr code b`); the normal form reads them as the base plus the offset the code's tables
give (`reducePc`, `reduceBlockAddr`: `offsets`, `firsts`, as the semantics reads them, in `log n`
steps), and a placement given as a literal structure (`place_fib := ⟨0x1000, link⟩`) its base
(`reduceBase`), so that a layout at the image's placement compares addresses as numbers. A
lifted program's frame atoms at a block (`frameAt b fr`, a balanced table's entry) are read off the
table at the literal block (`Table.reduceGetD`).

Not handled: a call through a pointer (`.dyn`, left as its `Layout.CallMatched` goal), a tail call
(a jump to another function, left), and a block longer than the lift's step limit (no
`@[cfg_block]`: its run goal is left, tagged `unevaluated_b<k>`, and named in a message,
`unevaluated`), which a lifted program has only if asked: a block longer than the block limit, by
default the step limit, is cut into blocks that run into the next, which a layout may label.

**Failing early.** Rather than run on to a timeout, the tactic fails with a message that names the
label and the function's blocks: where a run comes to a block it has run already before its target
(`runLifted`: the UIR's transfer goes to the wrong label, or a loop of the function has no label;
`x86_refine.unroll` lets it go around instead), where it has run `x86_refine.runDepth` blocks, and
where it runs out of heartbeats (`withProgress`: the declaration's, less a reserve so that Lean can
report it, or `x86_refine.maxHeartbeats`), saying what it was doing and which branches of the
function it could not decide (`Progress`), and where a run splits into more than
`x86_refine.maxPaths` paths (64 by default) at branches it cannot decide, listing them. One
`refine_arith` attempt has heartbeats of its own, `x86_refine.arithHeartbeats`, and one attempt of
the last closers `x86_refine.closeHeartbeats` (`Refine/Tactic.lean`). A failure restores the state.

**Diagnostics and partial runs.** `set_option trace.x86_refine true` traces each step (the relation
unpacked, the UIR block, each block of the function evaluated, each guard, each branch kept or
dropped, each target) with the heartbeats it took (`traced`). `x86_refine (close := false)` stops
before the targets and leaves them as goals; `x86_guards` closes guards alone (a guard, or the
guards of a step run by hand).

**Callees proved on their own.** A callee's frame contract (`Satisfies img g (FrameInfo.withFrame
mg img.code core)`, proved over the callee's own UIR or directly) is used as it is, with the UIR's
label of the callee a summary block (`closeFramedCall`, `Layout.calls_framed`): the summary run
(one block: by the dialect's evaluator where one is registered, `summaryRunners`, the UIR's for a
call by specification; else by `rfl`), the callee's activation and core context solved from its
entry atoms and its `pre` (`solveAtoms`; a buffer's words or list from the caller's hypothesis of
that kind, `solveFromHyps`; a field they do not name the caller's), its entry atoms and `pre`
closed (a shaped core's entry `AbiShape` from the call's registers, `Widths.shapeProof?`), and after
its return (`introFramedReturn`: the return atoms and the core's `post` as hypotheses, the write
frame a call's; a shaped core's returned registers split by their widths, `shapeRegs`) the caller
resumed related at the continuation (a parameter no UIR value determines solved from the target's
register atoms, `closeRel`). A core in atoms (`AtomCore.toCore`, `VM/Refine/AtomCore.lean`) is read
through its definition. The call's register values, and so the activation and the context solved
from them, are put in the normal form of the caller's atoms first (`normTerm`, `normFields`: a
destination `rsp + 0x10` on the stack is `fr.rsp - 24`, as a layout writes it), and the return's
atoms too, so that the closers compare them with the caller's at reducible transparency. These, the
buffers solved from hypotheses, the entry shape, the returned registers' widths and the frame's
closed `Fin` values (`reduceFinVal`) are a layout's call's only, not `x86_ranked`'s calls
(`RankedInv.calls_framed`). `x86_call` (`VM/Refine/XCall.lean`) closes the entry shape too, and
gives the returned shape as the hypothesis `hshape` without splitting the registers. Any other
contract is put in a
layout's form first, once per callee and caller UIR: a summary layout of the callee over the
caller's UIR, its contract from the callee's by `Layout.spec_of_satisfies` or
`Layout.withFrame_spec_of_frame` (`VM/Refine/Frame.lean`).

**Runs with no layout.** The run of step 3 (`runLifted`) is also `x86_block`'s
(`VM/Refine/XBlock.lean`), from a block and the atoms of a hypothesis, with two more kinds of
target (`RunKind`): a location's predicate of its block's transfer (`at`, `Ahead.of_step_at`,
`VM/Refine/Block.lean`), which stops at the first transfer that leaves the function's blocks, and
any other predicate of a location (`stop`, `Ahead.of_step_stop`), which stops at the block of such
a transfer; and at the blocks it is told to stop at (`Run.stops`). It records where each target
stops (`Run.stopAt`).
-/

/-- An execution from a block that returns with no frame returns that block's output: what a
callee's summary block returns, its output computed by the dialect's evaluator. -/
theorem X86Proofs.CFG.Program.Exec.eq_of_runBlock_returned {Op : Nat → Type}
    {Label Value Store : Type} {signature : Label → Nat} {results : Nat}
    {program : X86Proofs.CFG.Program Op Label signature results}
    {dialect : X86Proofs.CFG.Dialect Op Value Store}
    {location : X86Proofs.CFG.Location Value Store Label signature}
    {uo out : X86Proofs.CFG.Output Value Store results}
    (h : program.Exec dialect ⟨location, []⟩ uo)
    (hr : program.runBlock dialect location = .returned out) : uo = out :=
  X86Proofs.CFG.Program.Exec.deterministic h (.done (by rw [X86Proofs.CFG.Program.step, hr]; rfl))

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

/-- **A call through a frame contract**, of a function `g` satisfying the contract of its frame
`mg` and core `coreG` (proved on its own, over no UIR of the caller): for each execution `uo` of the
UIR's callee that the UIR frame `uf` accepts, the callee's activation `fr'` (its memory at entry the
call's, its entry atoms holding of the call's registers) and a context `cg` of the core whose `pre`
holds, every return of which (`FrameInfo.Returned`) the lifted frame's guard accepts and resumes
the caller related at its block `k`. `x86_refine` applies it with such a contract in context
(`closeCalls`). -/
theorem Layout.calls_framed {UOp : Nat → Type} {ULabel UValue UStore : Type} {usig : ULabel → Nat}
    {results : Nat} {P : Program UOp ULabel usig results} {D : Dialect UOp UValue UStore}
    {fn : LiftedFn Ram} {π : Placement} {Ctx : Type} {L : Layout P D fn π Ctx} {img : Image Ram}
    {c : Ctx} {u : CFG.Location UValue UStore ULabel usig}
    {uf : CFG.StackFrame UValue ULabel usig results} {g : Sym} {args : CFG.Values Value Reg.count}
    {m : Ram} {k : Nat} {guard : Option Value} {mg : FrameInfo} {coreG : FnCore}
    (hg : Satisfies img g (mg.withFrame img.code coreG))
    (h : ∀ uo, P.Exec D ⟨u, []⟩ uo → uf.Accepts D uo.tag = true →
      ∃ (fr' : Activation) (cg : coreG.Ctx), m = fr'.original ∧
        Refine.Atom.All img.code args m (mg.entryAtoms fr') ∧ coreG.pre cg fr' args m ∧
        ∀ lo, mg.Returned img.code coreG fr' cg lo →
          Frame.accepts guard lo.tag = true ∧ L.Rel img.code c (uf.resume uo) ⟨k, lo.values, lo.store⟩) :
    L.Calls img c u uf g args m k guard := by
  refine .inr ⟨_, hg, fun uo hexec hacc => ?_⟩
  obtain ⟨fr', cg, horig, hentry, hpre, hret⟩ := h uo hexec hacc
  exact ⟨(fr', cg), ⟨horig, hentry, hpre⟩, hret⟩

end X86Proofs.VM

namespace X86Proofs.VM.Tactic

open Lean Meta Elab Tactic
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift
open X86Proofs.Refine.Tactic (Shared SimpArgs simpArg runOn tryClose applyLemma
  assignProof dataFields? freshName constDefs regVars registerNames splitValue introAtoms
  substRegs substFacts closeGuards closeAtomsFrame closeAtom normGoal simpShallow matchLiterals
  projReduce
  inherit introReturn Leaves branchContradicts readVectors runDepth layoutDialect traced)

/-! ### Reading a layout of a function -/

/-- The position of the layout in an application of a field of `VM.Layout` or `VM.LayoutCore`: after
their eleven parameters. -/
def layoutIdx : Nat := 11

/-- A field of a layout `L` (`VM.Layout` or `VM.LayoutCore`) at a literal label (at `labelIdx`):
`L` unfolded, the field projected and its `match` on the label reduced at reducible transparency,
so that only the label's entry is read. A projection of the context (`original c := c.mem`) is
written as the projection function, the form the atoms mention it in. A layout whose value is a
combinator applied (`Layout.withFrame frameAt doneAt core`) is read through it: the combinator's
field, applied and beta-reduced; a field of the core it names is read the same way. -/
partial def reduceField (e : Expr) (labelIdx : Option Nat) : MetaM (Option Expr) := do
  let args := e.getAppArgs
  let some L := args[layoutIdx]? | return none
  let .const lname _ := L.getAppFn | return none
  let some (.defnInfo _) := (← getEnv).find? lname | return none
  if let some i := labelIdx then
    let some l := args[i]? | return none
    let l ← whnfR l
    let .const ln _ := l.getAppFn | return none
    let some (.ctorInfo _) := (← getEnv).find? ln | return none
  let some Lv ← withDefault (unfoldDefinition? L) | return none
  if let .const cn _ := Lv.getAppFn then
    if let some (.defnInfo _) := (← getEnv).find? cn then
      let some fn := e.getAppFn.constName? | return none
      let some info ← getProjectionFnInfo? fn | return none
      let some mk ← withDefault (unfoldDefinition? Lv) | return none
      let some f := mk.getAppArgs[info.numParams + info.i]? | return none
      let r := (mkAppN f (args.extract (info.numParams + 1) args.size)).headBeta
      if let some fn' := r.getAppFn.constName? then
        if (← getProjectionFnInfo? fn').isSome && r.getAppNumArgs > layoutIdx then
          if let some r' ← reduceField r labelIdx then return some r'
      return some r
  let e' := mkAppN e.getAppFn (args.set! layoutIdx Lv)
  let r ← withReducible (whnf e')
  if r == e' then return none
  if let .proj sn i x := r then
    if let some f := (getStructureFields (← getEnv) sn)[i]? then
      return some (← mkAppM (sn ++ f) #[x])
  return some r

/-- The label's position in an application of a field of a VM layout. -/
def labelIdx : Nat := 12

/-- A layout's `start` as `reduceField` reads it, its block a numeral: a block named by its address
(`Fn.<F>.block_0x<addr>`, an `abbrev` of its number) unfolded, so that the run, the frame's atoms
and the targets see the numeral. -/
def startNumeral (r : Expr) : MetaM Expr := do
  let r' ← whnfR r
  let_expr Option.some α x := r' | return r
  if x.nat?.isSome || x.rawNatLit?.isSome then return r
  let x' ← whnfR x
  let some n := x'.nat? <|> x'.rawNatLit? | return r
  return mkApp2 (mkConst ``Option.some [Level.zero]) α (mkNatLit n)

dsimproc [refine_layout] layoutStart (X86Proofs.VM.Layout.start _ _) := fun e => do
  let some r ← reduceField e (some labelIdx) | return .continue
  return .visit (← startNumeral r)
dsimproc [refine_layout] layoutParams (X86Proofs.VM.Layout.Params _ _) := fun e => do
  return match ← reduceField e (some labelIdx) with | some r => .visit r | none => .continue
dsimproc [refine_layout] layoutArgs (X86Proofs.VM.Layout.args _ _ _) := fun e => do
  return match ← reduceField e (some labelIdx) with | some r => .visit r | none => .continue
dsimproc [refine_layout] layoutStore (X86Proofs.VM.Layout.store _ _ _) := fun e => do
  return match ← reduceField e (some labelIdx) with | some r => .visit r | none => .continue
dsimproc [refine_layout] layoutAtoms (X86Proofs.VM.Layout.atoms _ _ _ _) := fun e => do
  return match ← reduceField e (some labelIdx) with | some r => .visit r | none => .continue
dsimproc [refine_layout] layoutOutput (X86Proofs.VM.Layout.output _ _) := fun e => do
  return match ← reduceField e none with | some r => .visit r | none => .continue
dsimproc [refine_layout] layoutDone (X86Proofs.VM.Layout.done _ _ _) := fun e => do
  return match ← reduceField e none with | some r => .visit r | none => .continue
dsimproc [refine_layout] layoutRetAddr (X86Proofs.VM.Layout.retAddr _ _) := fun e => do
  return match ← reduceField e none with | some r => .visit r | none => .continue
dsimproc [refine_layout] layoutOriginal (X86Proofs.VM.Layout.original _ _) := fun e => do
  return match ← reduceField e none with | some r => .visit r | none => .continue
dsimproc [refine_layout] layoutRegions (X86Proofs.VM.Layout.regions _ _) := fun e => do
  return match ← reduceField e none with | some r => .visit r | none => .continue

dsimproc [refine_layout] coreStart (X86Proofs.VM.LayoutCore.start _ _) := fun e => do
  let some r ← reduceField e (some labelIdx) | return .continue
  return .visit (← startNumeral r)
dsimproc [refine_layout] coreParams (X86Proofs.VM.LayoutCore.Params _ _) := fun e => do
  return match ← reduceField e (some labelIdx) with | some r => .visit r | none => .continue
dsimproc [refine_layout] coreArgs (X86Proofs.VM.LayoutCore.args _ _ _) := fun e => do
  return match ← reduceField e (some labelIdx) with | some r => .visit r | none => .continue
dsimproc [refine_layout] coreStore (X86Proofs.VM.LayoutCore.store _ _ _) := fun e => do
  return match ← reduceField e (some labelIdx) with | some r => .visit r | none => .continue
dsimproc [refine_layout] coreAtoms (X86Proofs.VM.LayoutCore.atoms _ _ _ _ _) := fun e => do
  return match ← reduceField e (some labelIdx) with | some r => .visit r | none => .continue
dsimproc [refine_layout] coreOutput (X86Proofs.VM.LayoutCore.output _ _) := fun e => do
  return match ← reduceField e none with | some r => .visit r | none => .continue
dsimproc [refine_layout] coreDone (X86Proofs.VM.LayoutCore.done _ _ _ _) := fun e => do
  return match ← reduceField e none with | some r => .visit r | none => .continue
dsimproc [refine_layout] coreFootprint (X86Proofs.VM.LayoutCore.footprint _ _ _) := fun e => do
  return match ← reduceField e none with | some r => .visit r | none => .continue

/-! ### Addresses of a placement -/

/-- The value of a closed natural-number term, by evaluation. -/
def natValue? (e : Expr) : MetaM (Option Nat) := do
  let e ← instantiateMVars e
  if e.hasFVar || e.hasMVar then return none
  let v ← withDefault (whnf e)
  if let some n := v.rawNatLit? then return some n
  (evalNat v).run

/-- Entry `k` of a `NatTable` term (`VM/Func.lean`), its nodes unfolded at their head (`whnfD`),
about `log₂ k` of them: `0` past the table, as `NatTable.get` has it; `none` if a node or the
entry is not a literal. -/
partial def natTableGet? (t : Expr) (k : Nat) : MetaM (Option Nat) := do
  let t ← whnfD t
  match_expr t with
  | X86Proofs.VM.NatTable.nil => return some 0
  | X86Proofs.VM.NatTable.node v l r =>
    if k = 0 then natValue? v
    else natTableGet? (if (k - 1) % 2 = 0 then l else r) ((k - 1) / 2)
  | _ => return none

/-- `π.pc fc j` for a literal code table: `π.base` plus the instruction's offset, as a literal,
read from `fc.offsets` as `Placement.pc` reads it. -/
dsimproc [refine_norm, refine_layout] reducePc (Placement.pc _ _ _) := fun e => do
  let_expr Placement.pc π fc j := e | return .continue
  let some jv ← natValue? j | return .continue
  let some k ← natTableGet? (← mkAppM ``FuncCode.offsets #[fc]) jv | return .continue
  let base ← mkAppM ``Placement.base #[π]
  return .visit (← mkAppM ``HAdd.hAdd
    #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit k)])

/-- `π.blockAddr fc b` for a literal code table: the address of the block's first instruction,
read from `fc.firsts` as `Placement.blockAddr` reads it. -/
dsimproc [refine_norm, refine_layout] reduceBlockAddr (Placement.blockAddr _ _ _) := fun e => do
  let_expr Placement.blockAddr π fc b := e | return .continue
  let some bv ← natValue? b | return .continue
  let some k ← natTableGet? (← mkAppM ``FuncCode.firsts #[fc]) bv | return .continue
  return .visit (← mkAppM ``Placement.pc #[π, fc, mkNatLit k])

attribute [refine_norm, refine_layout] Table.reduceGet? Table.reduceGetD

/-- The base of a placement given as a literal structure (`⟨0x1000, link⟩`). -/
dsimproc [refine_norm, refine_layout] reduceBase (Placement.base _) := fun e => do
  let_expr Placement.base π := e | return .continue
  if π.isFVar then return .continue
  let v ← withDefault (whnf π)
  let_expr Placement.mk b _ := v | return .continue
  let b ← instantiateMVars b
  if b.hasFVar || b.hasMVar || !(b.isAppOf ``OfNat.ofNat) then return .continue
  return .visit b

/-! ### Helpers -/

/-- Whether `ty` is an activation (`VM.Activation`) or a layout with frames' context, a pair of one
and a core's. -/
def isActivation (ty : Expr) : Bool :=
  ty.isConstOf ``X86Proofs.VM.Activation ||
    ty.isAppOfArity ``Prod 2 && (ty.getArg! 0).isConstOf ``X86Proofs.VM.Activation

/-- A value of type `ty` made of metavariables: a structure's constructor applied to one per field,
or one metavariable; a field that is an activation or a context with frames made of metavariables
in turn. -/
partial def mvarsOf (ty : Expr) : MetaM Expr := do
  let ty' ← whnfD ty
  if (← dataFields? ty').isSome then
    let .const sn us := ty'.getAppFn | return ← mkFreshExprMVar ty
    let ctor := getStructureCtor (← getEnv) sn
    let mut q := mkAppN (mkConst ctor.name us) ty'.getAppArgs
    for _ in [0:ctor.numFields] do
      let .forallE _ d _ _ ← whnf (← inferType q) | break
      let d' ← whnfD d
      q := mkApp q (← if isActivation d' then mvarsOf d else mkFreshExprMVar d)
    return q
  mkFreshExprMVar ty

/-- The value of a layout field `fieldName` (at `label?`) applied to metavariables, its projections
of them reduced, matched with `target`: the parameters (or result) that make `target`. With
`store?`, the UIR store at the label, the layout's `store` of those parameters matched with it too
(where it matches), so that a parameter only the store gives is the store's term as it is, not as
a later `rfl` would unfold it (a `dite` store, say). -/
def solveFor (L : Expr) (fieldName : Name) (label? : Option Expr) (target : Expr)
    (store? : Option Expr := none) : MetaM Expr := do
  let fn ← match label? with
    | some l => mkAppM fieldName #[L, l]
    | none => mkAppM fieldName #[L]
  let some fv ← reduceField fn (if label?.isSome then some labelIdx else none)
    | throwError "x86_refine: cannot read the layout's {fieldName}"
  let .forallE _ pty _ _ ← whnf (← inferType fv) | throwError "x86_refine: {fieldName}"
  let p ← mvarsOf pty
  let rhs ← Meta.transform (fv.beta #[p]) (post := fun e => return .done (← whnfR e))
  unless ← matchLiterals target rhs do
    throwError
      "x86_refine: the UIR values do not match the layout{indentExpr target}{indentExpr rhs}"
  if let (some st, some l) := (store?, label?) then
    if let some sv ← reduceField (← mkAppM ``X86Proofs.VM.Layout.store #[L, l]) (some labelIdx) then
      let srhs ← Meta.transform (sv.beta #[p]) (post := fun e => return .done (← whnfR e))
      let _ ← commitWhen (matchLiterals st srhs)
  let p ← instantiateMVars p
  if p.isMVar && (← whnfD (← inferType p)).isConstOf ``PUnit then
    let _ ← isDefEq p (mkConst ``PUnit.unit [Level.one])
  instantiateMVars p

/-- Argument `i` from the end of an application (`0` its last). -/
def argFromEnd (e : Expr) (i : Nat) : Expr :=
  let args := e.getAppArgs
  args[args.size - 1 - i]!

/-- A state for one tactic (`Refine.Tactic.Shared.new`), its resumption's simp set also reading the
VM frames' guards (`Frame.accepts`). -/
def sharedNew (lemmas : SimpArgs) : TacticM Shared := do
  let S ← Shared.new lemmas
  let resume ← mkSimpContext (← `(tactic| simp -failIfUnchanged only [StackFrame.resume, cfg_eval,
    refine_layout, decide_eq_true_eq, X86Proofs.VM.Frame.accepts_some_some,
    X86Proofs.VM.Frame.accepts_none, Option.some.injEq])) (eraseLocal := false)
  return { S with resume := (resume.ctx, resume.simprocs) }

/-! ### Closing the targets -/

/-- Assign the metavariables of `x` that the atoms `atoms` (a list term, read cell by cell) name, at
the registers `elems` and the store `st`: a register atom's value from the register, a `low` atom's
from its low bits, a `mem` atom's from the stored word; read again until none is assigned (an atom's
value can name a field that another atom's address uses). -/
def assignFromAtoms (x atoms st : Expr) (elems : Array Expr) : MetaM Unit := do
  let unassigned : MetaM Nat := return (← getMVars (← instantiateMVars x)).size
  let mut before := (← unassigned) + 1
  while (← unassigned) < before do
    before ← unassigned
    let mut a ← whnfD (← instantiateMVars atoms)
    repeat
      let .app (.app (.app (.const ``List.cons _) _) hd) tl := a | break
      let hd ← projReduce (← whnfR (← instantiateMVars hd))
      match_expr hd with
      | Refine.Atom.reg r v =>
        if v.hasExprMVar then
          if let some k ← Eval.indexValue? r then
            if let some e := elems[k]? then
              let _ ← isDefEq v (← whnfR e)
      | Refine.Atom.low r w v =>
        if v.hasExprMVar then
          if let some k ← Eval.indexValue? r then
            if let some e := elems[k]? then
              let e ← whnfR e
              if e.isAppOfArity ``Value.mk 2 then
                let _ ← isDefEq v (← mkAppM ``BitVec.setWidth #[w, e.appArg!])
      | Refine.Atom.mem addr w v =>
        if (← instantiateMVars v).getAppFn.isMVar then
          let _ ← isDefEq v (← mkAppM ``memLoad #[st, ← projReduce (← instantiateMVars addr), w])
      | _ => pure ()
      a ← whnfD tl

/-- Close a jump's target `L.Rel code c u l`: the parameters by matching, the label and the block
by `rfl`, the atoms and the frame. A parameter the UIR's values do not determine (a register's value
the UIR does not see, kept for a later call's entry: `.gpr 1 p.rcx`) is solved from the target's
register, `low` and `mem` atoms at the location (`assignFromAtoms`). -/
def closeRel (S : Shared) (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  unless ty.isAppOf ``X86Proofs.VM.Layout.Rel do return [g]
  let L := argFromEnd ty 4
  let u ← whnfR (argFromEnd ty 1)
  unless u.isAppOfArity ``Location.mk 7 do return [g]
  let p ← X86Proofs.Refine.Rust.timed "closeRel: parameters solved" (solveFor L ``X86Proofs.VM.Layout.args (some (u.getArg! 4)) (u.getArg! 5) (u.getArg! 6))
  let p ← do
    if !(← instantiateMVars p).hasExprMVar then pure p else
    let l ← whnfR (argFromEnd ty 0)
    if l.isAppOfArity ``Location.mk 7 then
      if let some elems ← Eval.vectorElements? (l.getArg! 5) then
        if let some atoms ← reduceField
            (← mkAppM ``X86Proofs.VM.Layout.atoms #[L, u.getArg! 4, argFromEnd ty 2, p])
            (some labelIdx) then
          assignFromAtoms p atoms (l.getArg! 6) elems
    instantiateMVars p
  let ps ← Term.exprToSyntax p
  let gs ← X86Proofs.Refine.Rust.timed "closeRel: refine" (runOn g (evalTactic (← `(tactic| refine ⟨rfl, rfl, ⟨$ps, rfl, rfl, ?_⟩, ?_⟩))))
  match gs with
  | [ga, gf] => closeAtomsFrame S ga gf
  | gs => return gs

/-- Close a return `L.RetRel code c uo lo`: the result by matching, the tag, the done atoms and the
frame. -/
def closeRet (S : Shared) (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  unless ty.isAppOf ``X86Proofs.VM.Layout.RetRel do return [g]
  let L := argFromEnd ty 4
  let r ← solveFor L ``X86Proofs.VM.Layout.output none (argFromEnd ty 1)
  let rs ← Term.exprToSyntax r
  let gs ← runOn g (evalTactic (← `(tactic| refine ⟨?_, ⟨$rs, rfl, ?_⟩, ?_⟩)))
  match gs with
  | [gt, ga, gf] =>
    let mut left := []
    for g' in (← simpShallow S.layout gt).toList do
      left := left ++ (← closeAtom S g')
    return left ++ (← closeAtomsFrame S ga gf)
  | gs => return gs

/-- The callee's context of a call `∃ c', Lc.Rel code c' u l ∧ _`: a structure of metavariables,
each field that the callee's entry atoms name assigned from the location (a register atom's value
from the register, a `low` atom's from its low bits, a `mem` atom's from the stored word,
`original` the store), any other the caller's context `c`'s where the types agree. An atom's value
can name a field that another atom's address uses, so the atoms are read again until no field is
assigned. -/
def solveContext (Lc c u l : Expr) : MetaM Expr := do
  let ty ← whnfR (← inferType Lc)
  let c' ← mvarsOf (ty.getArg! 10)
  let u ← whnfR u
  let p ← solveFor Lc ``X86Proofs.VM.Layout.args (some (u.getArg! 4)) (u.getArg! 5)
  let l ← whnfR l
  let (args, st) := (l.getArg! 5, l.getArg! 6)
  let some elems ← Eval.vectorElements? args | throwError "x86_refine: the callee's registers"
  if let some orig ← reduceField (← mkAppM ``X86Proofs.VM.Layout.original #[Lc, c']) none then
    let _ ← isDefEq (← whnfR orig) st
  let some atoms ← reduceField (← mkAppM ``X86Proofs.VM.Layout.atoms #[Lc, u.getArg! 4, c', p])
    (some labelIdx) | throwError "x86_refine: the callee's atoms"
  assignFromAtoms c' atoms st elems
  -- the fields left: the caller's (a frame's `low`, say), where the types agree
  try inherit c' c catch _ => pure ()
  instantiateMVars c'

/-- Close a call's entry and resumption `∃ c', Lc.Rel code c' u l ∧ Layout.Resumes Lc L code c' c
uf k guard`: the callee's context (`solveContext`), its entry, and the caller resumed related after
any return of it. -/
def closeEnter (S : Shared) (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  let_expr Exists _ body := ty | return [g]
  let .lam _ cTy b _ := body | return [g]
  let_expr And rel resumes := b | return [g]
  unless rel.isAppOf ``X86Proofs.VM.Layout.Rel do return [g]
  unless resumes.isAppOf ``X86Proofs.VM.Layout.Resumes do return [g]
  let c := argFromEnd resumes 3
  let mvc ← mkFreshExprMVar cTy
  let rel' := rel.instantiate1 mvc
  let Lc := argFromEnd rel' 4
  let c' ← solveContext Lc c (argFromEnd rel' 1) (argFromEnd rel' 0)
  let cs ← Term.exprToSyntax c'
  let gs ← runOn g (evalTactic (← `(tactic| refine ⟨$cs, ?_, ?_⟩)))
  match gs with
  | [grel, gres] =>
    let left ← closeRel S grel
    let gress ← runOn gres (evalTactic (← `(tactic| try unfold X86Proofs.VM.Layout.Resumes)))
    let mut out := left
    for gr in gress do
      let gs' ← runOn gr (do
        introReturn S
        evalTactic (← `(tactic| refine ⟨?_, ?_⟩)))
      match gs' with
      | [gacc, grel'] =>
        for ga in (← simpShallow S.resume gacc).toList do
          if let some ga' ← normGoal S ga then out := out ++ [ga']
        for gr' in (← simpShallow S.resume grel').toList do
          out := out ++ (← closeRel S gr')
      | gs' => out := out ++ gs'
    return out
  | gs => return gs

/-- The string a name's term is, by evaluation. -/
def strValue? (e : Expr) : MetaM (Option String) := do
  let v ← withDefault (whnf (← instantiateMVars e))
  match v with
  | .lit (.strVal s) => return some s
  | _ => return none

/-! ### Calls through a frame contract -/

/-- A contract `S`, unfolded to a frame contract `FrameInfo.withFrame mg code core`: `mg` and
`core`; `none` if it is not one. -/
def framedSpec? (S : Expr) : MetaM (Option (Expr × Expr)) := do
  let mut S := S
  for _ in [0:16] do
    S ← whnfCore S
    if S.isAppOfArity ``X86Proofs.VM.FrameInfo.withFrame 3 then
      return some (S.getArg! 0, S.getArg! 2)
    let some S' ← unfoldDefinition? S | return none
    S := S'
  return none

/-- The value of a closed `Fin` term (`↑(3 : Fin Reg.count)`, a preserved register's number in a
frame's return atoms), as a numeral: `Fin`'s own simprocs ask for a numeral modulus, and
`Activation.entryReg` then reduces to the field (`fr.rbx`), not left a `match ↑3 with …`. -/
dsimproc reduceFinVal (Fin.val _) := fun e => do
  let e ← instantiateMVars e
  if e.hasFVar || e.hasMVar then return .continue
  let v ← withDefault (whnf e)
  match v.rawNatLit? <|> v.nat? with
  | some n => return .done (mkNatLit n)
  | none => return .continue

/-- The simp set that writes a frame's atoms as a literal list: the frame definitions
(`FrameInfo.frameAtoms`, `stackAtoms`, `entryAtoms`, `doneAtoms`, …) and `extra` (a frame's, a
block frame's or a core's constants) unfolded, an activation's entry values and fields read, a
literal register vector read. -/
def frameSimp (extra : Array Name) (finVal := false) :
    TacticM (Simp.Context × Simp.SimprocsArray) := do
  -- a layout's call (`closeFramedCall` for `x86_refine`): a closed `Fin` value read too
  let extra := if finVal then extra.push ``X86Proofs.VM.Tactic.reduceFinVal else extra
  let args ← extra.mapM fun c => `(Lean.Parser.Tactic.simpLemma| $(mkCIdent c):ident)
  -- `mkSimpContext` elaborates in the main goal: one of its own, whatever the goals are
  let saved ← getGoals
  setGoals [(← mkFreshExprMVar (mkConst ``True)).mvarId!]
  let stx ← `(tactic| simp -failIfUnchanged only [FrameInfo.frameAtoms,
    FrameInfo.stackAtoms, FrameInfo.entryAtoms, FrameInfo.doneAtoms, FrameInfo.atomsAt,
    FrameInfo.window, FrameInfo.entryFrame, FrameInfo.entryRegs, Activation.below,
    Activation.entryValue, Activation.entryReg, Activation.region, Option.getD_some,
    Option.getD_none, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.append_nil, List.contains_cons, List.contains_nil, Nat.reduceBEq, Bool.or_false,
    Bool.false_or, Bool.or_true, Bool.true_or, Bool.cond_true, Bool.cond_false, ↓reduceIte,
    Nat.reduceEqDiff, BitVec.ofNat_eq_ofNat, X86Proofs.CFG.reduceGetElem,
    X86Proofs.CFG.reduceGetElemFin, Value.get_mk, Refine.Atom.gpr, $args,*])
  let r ← try mkSimpContext stx (eraseLocal := false) finally setGoals saved
  return (r.ctx, r.simprocs)

/-- The simp set of `frameSimp` with the head constants of `es` (a frame, a core) unfolded too; a
core with the ABI's shape (`FnCore.withAbiShape c`, `VM/GprWidths.lean`, named here: it is not
imported) read through it, `c`'s head too, as `x86_call` reads it, its shape a conjunct. -/
def frameSimpOf (es : Array Expr) (extra : Array Name := #[]) (finVal := false) :
    TacticM (Simp.Context × Simp.SimprocsArray) := do
  let mut names := extra
  for e in es do
    let mut e ← instantiateMVars e
    while e.isAppOfArity `X86Proofs.VM.FnCore.withAbiShape 1 do
      names := names.push `X86Proofs.VM.FnCore.withAbiShape
      e := e.appArg!
    let f := e.getAppFn
    if f.isConst then names := names.push f.constName!
    -- an atom core's core (`AtomCore.toCore A code`): `A`'s head too
    if e.isAppOfArity ``X86Proofs.VM.AtomCore.toCore 2 then
      let a := e.appFn!.appArg!.getAppFn
      if a.isConst then names := names.push a.constName!
  frameSimp names finVal

/-- The atom list `atoms` as a literal list (`fs`, `frameSimp`), its elements. -/
def literalAtoms (fs : Simp.Context × Simp.SimprocsArray) (atoms : Expr) : MetaM (Array Expr) := do
  let r ← Simp.main atoms fs.1 (methods := Simp.mkDefaultMethodsCore fs.2)
  let mut out := #[]
  let mut e ← instantiateMVars r.1.expr
  repeat
    e ← whnfR e
    let_expr List.cons _ hd tl := e | break
    out := out.push (← whnfR hd)
    e := tl
  return out

/-- Assign the fields (metavariables) of a context that the atoms `atoms` name, at the registers
`elems` and the store `st`: a register atom's value from the register, a `low` atom's from its low
bits, a `mem` atom's from the stored word; read again until no field is assigned
(`solveContext`'s, on an atom list). -/
def solveAtoms (fs : Simp.Context × Simp.SimprocsArray) (x atoms st : Expr) (elems : Array Expr) :
    MetaM Unit := do
  let unassigned : MetaM Nat := return (← getMVars (← instantiateMVars x)).size
  let mut before := (← unassigned) + 1
  while (← unassigned) < before do
    before ← unassigned
    for hd in ← literalAtoms fs (← instantiateMVars atoms) do
      let hd ← projReduce (← instantiateMVars hd)
      match_expr hd with
      | Refine.Atom.reg r v =>
        if let some k ← Eval.indexValue? r then
          if let some e := elems[k]? then
            let _ ← isDefEq v (← whnfR e)
      | Refine.Atom.low r w v =>
        if let some k ← Eval.indexValue? r then
          if let some e := elems[k]? then
            let e ← whnfR e
            if e.isAppOfArity ``Value.mk 2 then
              let _ ← isDefEq v (← mkAppM ``BitVec.setWidth #[w, e.appArg!])
      | Refine.Atom.mem addr w v =>
        if (← instantiateMVars v).getAppFn.isMVar then
          let _ ← isDefEq v (← mkAppM ``memLoad #[st, ← projReduce (← instantiateMVars addr), w])
      | _ => pure ()

/-- Assign the fields of a callee's context (metavariables) that its atoms name only inside a
field or a word list (`.field F`, `.words a w vs`: a buffer's contents, `Atom.list a w ?xs`), once
their addresses are solved (`solveAtoms`, from the registers): from the caller's hypothesis of that
kind (`Field.holds F' m'`, `WordsAt m' a' w' vals`) whose atom unifies with it at reducible
transparency, the latest first (a field's, else with instances: an address from the registers has
its offsets as `BitVec.ofNat`). A hypothesis on an earlier memory than the call's is taken as it is:
the atom is then proved at the call's memory as any (`closeAtom`: carried through the stores that
miss it), and left if it is not. -/
def solveFromHyps (fs : Simp.Context × Simp.SimprocsArray) (atoms : Expr) : MetaM Unit := do
  for hd in ← literalAtoms fs (← instantiateMVars atoms) do
    let hd ← projReduce (← instantiateMVars hd)
    unless hd.hasExprMVar do continue
    match_expr hd with
    | Refine.Atom.field F =>
      -- at reducible transparency, else with instances (an address solved from the registers,
      -- `fr.rsp - 40#64`, of the layout's `fr.rsp - 40`)
      let hyps := (← Refine.Tactic.hypsWithHead ``Refine.Field.holds).reverse.filter fun d =>
        d.type.isAppOfArity ``Refine.Field.holds 2
      let found (unify : Expr → MetaM Bool) : MetaM Bool := do
        for d in hyps do
          let t ← instantiateMVars d.type
          let s ← saveState
          if ← unify (t.getArg! 0) then return true
          s.restore
        return false
      unless ← found fun F' => withReducible (isDefEq F F') do
        let _ ← found fun F' => withReducibleAndInstances (isDefEq F F')
    | Refine.Atom.words a w n vs =>
      for d in (← Refine.Tactic.hypsWithHead ``Refine.WordsAt).reverse do
        let t ← instantiateMVars d.type
        unless t.getAppNumArgs == 5 do continue
        let s ← saveState
        if ← withReducible (isDefEq a (t.getArg! 1) <&&> isDefEq w (t.getArg! 2) <&&>
            isDefEq n (t.getArg! 3) <&&> isDefEq vs (t.getArg! 4)) then break
        s.restore
    | _ => pure ()

/-- Readers of a callee's summary block, by the dialect's constant: `run lhs`, for
`lhs = P.runBlock D location`, its transfer and a proof of `lhs = transfer`, so that a call through a
frame contract (`closeFramedCall`) has the UIR callee's output by the dialect's evaluator rather
than by `rfl`. Another module registers one in an `initialize` block (`Uir/Refine/Tactic.lean`, for
`Uir.dialect`: `UirEval.runBlock`, which also runs a function given by its specification). -/
initialize summaryRunners : IO.Ref (Std.HashMap Name (Expr → MetaM (Expr × Expr))) ←
  IO.mkRef {}

/-- In the goal `h` of a call through a frame contract, after `intro uo hexec hacc`: the UIR callee's
output by its dialect's summary runner (`summaryRunners`), `uo` substituted by the output its block
returns (`Program.Exec.eq_of_runBlock_returned`); `none` where the dialect has none or the block
does not return. An error of the runner (the UIR's own fault: a trap, a check of a specification not
proved) is the tactic's. -/
def runSummary? (h : MVarId) : TacticM (Option MVarId) := h.withContext do
  let some d := (← getLCtx).findFromUserName? `hexec | return none
  let t ← instantiateMVars d.type
  unless t.isAppOfArity ``X86Proofs.CFG.Program.Exec 10 do return none
  let (program, dialect, state) := (t.getArg! 6, t.getArg! 7, t.getArg! 8)
  let some dn := (← whnfR dialect).getAppFn.constName? | return none
  let some run := (← summaryRunners.get)[dn]? | return none
  let state ← whnfR state
  unless state.isAppOfArity ``X86Proofs.CFG.State.mk 7 do return none
  let lhs ← mkAppM ``X86Proofs.CFG.Program.runBlock #[program, dialect, state.getArg! 5]
  let (tr, p) ← run lhs
  let tr ← whnfR tr
  unless tr.isAppOfArity ``X86Proofs.CFG.Transfer.returned 6 do return none
  let huo ← mkAppM ``X86Proofs.CFG.Program.Exec.eq_of_runBlock_returned #[d.toExpr, p]
  let s ← saveState
  let (_, h') ← h.note `huo huo
  let gs ← X86Proofs.Refine.Tactic.tryRun h' (evalTactic (← `(tactic| (
    subst $(mkIdent `huo):ident
    clear $(mkIdent `hexec) $(mkIdent `hacc)))))
  match gs with
  | some [g'] => return some g'
  | _ =>
    s.restore
    return none

/-- `e` in the base normal form of the atoms (`Shared.norm` and its simprocs, the stores not
visited, no hypothesis's rewrite): a value of the call's registers (`fr.rsp - 600#64`, a literal as
the lifted code writes it) as a layout's atoms are read (`fr.rsp - 600`). -/
def normTerm (S : Shared) (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.hasExprMVar then return e
  let procs := S.normProcs.push (← X86Proofs.Refine.Tactic.skipStoresProcs)
  let (r, _) ← Simp.main e S.norm (methods := Simp.mkDefaultMethodsCore procs)
  return r.expr

/-- A solved context (a callee's activation, an atom core's context) with its bit-vector fields in
the normal form (`normTerm`), a nested structure field by field, any other field (the memory at
entry) as it is: so that the atoms built from it (the post's addresses, the return atoms, the write
frame's regions) are in the form of the caller's, which the closers compare them with. -/
partial def normFields (S : Shared) (x : Expr) : MetaM Expr := do
  let x ← instantiateMVars x
  let ty ← whnfR (← inferType x)
  if ty.isAppOfArity ``BitVec 1 then return ← normTerm S x
  let .const cn _ := x.getAppFn | return x
  let some (.ctorInfo ci) := (← getEnv).find? cn | return x
  unless isStructure (← getEnv) ci.induct do return x
  let args := x.getAppArgs
  let mut out := args
  for i in [ci.numParams:args.size] do
    out := out.set! i (← normFields S args[i]!)
  return mkAppN x.getAppFn out

/-- With the return's shape `hshape : AbiShape #v[q0, …]` in context (a callee with the ABI's shape,
`FnCore.withAbiShape`), each general-purpose register it gives and no atom named (a register the
callee clobbers) split into its width and bits, the width 64 substituted: `qK : BitVec 64` and the
register `⟨64, qK⟩`, so that a target's register atom with a parameter of its own (`.gpr 1 p.rcx`,
for a later call's entry) is solved from it (`closeRel`) and a later call's entry shape holds. -/
def shapeRegs : TacticM Unit := withMainContext do
  let some d := (← getLCtx).findFromUserName? `hshape | return
  let ty := (← instantiateMVars d.type).consumeMData
  unless ty.isAppOfArity ``X86Proofs.VM.AbiShape 2 do return
  let some elems ← Widths.vectorElems? (ty.getArg! 1) | return
  for i in [0:16] do
    let some e := elems[i]? | continue
    let .fvar q := e | continue
    let some qd := (← getLCtx).find? q | continue
    unless (← instantiateMVars qd.type).isConstOf ``Value do continue
    let qI := mkIdent qd.userName
    let wI := mkIdent (← freshName "w")
    let hwI := mkIdent (← freshName "hw")
    let iS := Syntax.mkNumLit (toString i)
    let hsI := mkIdent `hshape
    try
      evalTactic (← `(tactic| (
        obtain ⟨$wI, $qI⟩ := $qI:ident
        have $hwI : $wI = 64 := X86Proofs.VM.AbiShape.gpr $hsI $iS (by decide) (by decide)
        subst $hwI)))
    catch _ => pure ()

/-- Unpack a callee's return `hret : mg.Returned code coreG fr' cg lo` in the goal
`_ ∧ L.Rel code c (resume) (resume)` (`introReturn`'s, for a frame contract): the returned
registers variables `q0`, `q1`, …, the return atoms (`fs`: the frame unfolded) and the core's
`post` (read, an atom list as its atoms) hypotheses `doneN` and `postN` (register atoms
substituted), the write frame `hframeN`, recorded as a call's frame. -/
def introFramedReturn (S : Shared) (fs : Simp.Context × Simp.SimprocsArray) (shapes := false) :
    TacticM Unit := do
  let qs := regVars "q"
  let hf ← withMainContext (freshName "hframe")
  let (hfI, hdoneI, hpostI, lvalsI, lmemI) := (mkIdent hf, mkIdent `hdone, mkIdent `hpost,
    mkIdent `lvals, mkIdent (← withMainContext (freshName "rmem")))
  evalTactic (← `(tactic| (
    intro lo hret
    obtain ⟨htag, $hdoneI:ident, $hfI:ident, $hpostI:ident⟩ := hret
    obtain ⟨$lvalsI:ident, ltag, $lmemI:ident⟩ := lo
    dsimp only at htag
    subst htag)))
  -- the output's and the activation's fields read (`dsimp` would unfold the stores)
  for n in [`hdone, `hpost, hf] do
    withMainContext do
      let some d := (← getLCtx).findFromUserName? n | return
      let g ← (← getMainGoal).replaceLocalDeclDefEq d.fvarId
        (← projReduce (← instantiateMVars d.type))
      replaceMainGoal [g]
  evalTactic (← `(tactic| (
    revert $hdoneI:ident $hpostI:ident
    refine X86Proofs.Refine.args_cases (fun $[$qs]* => ?_) $lvalsI:ident
    clear $lvalsI:ident
    intro $hdoneI:ident $hpostI:ident)))
  for n in [`hdone, `hpost, hf] do
    withMainContext do
      let some d := (← getLCtx).findFromUserName? n | return
      if let some g ← simpShallow fs (← getMainGoal) #[d.fvarId] then replaceMainGoal [g]
  withMainContext do
    let ids ← [`hdone, `hpost].filterMapM fun n => return (← getLCtx).findFromUserName? n
    replaceMainGoal (← simpShallow S.layout (← getMainGoal) (ids.map (·.fvarId)).toArray).toList
  -- a core with the ABI's shape: the returned values' shape `hshape`, the rest of the post `hpost`
  withMainContext do
    let some d := (← getLCtx).findFromUserName? `hpost | return
    let ty := (← instantiateMVars d.type).consumeMData
    unless ty.isAppOfArity ``And 2 && (ty.getArg! 1).isAppOfArity `X86Proofs.VM.AbiShape 2 do return
    let (a, b) := (ty.getArg! 0, ty.getArg! 1)
    let (_, g) ← (← getMainGoal).note `hshape (mkApp3 (mkConst ``And.right) a b d.toExpr)
    let (_, g) ← g.note `hpost (mkApp3 (mkConst ``And.left) a b d.toExpr)
    replaceMainGoal [← g.clear d.fvarId]
  withMainContext (registerNames .frame #[hf])
  for (n, pre) in [(`hdone, "done"), (`hpost, "post")] do
    withMainContext do
      let some hd := (← getLCtx).findFromUserName? n | return
      let names ← introAtoms hd.fvarId pre
      substRegs "q" names
      -- a layout's call: the return's atoms in the normal form of the caller's, which the closers
      -- compare them with (a post's address `fr.rsp - 600`, not `fr.rsp - 600#64`)
      if shapes then withMainContext do
        let ids ← names.filterMapM fun n => return ((← getLCtx).findFromUserName? n).map (·.fvarId)
        unless ids.isEmpty do
          let s ← saveState
          match ← simpShallow (S.norm, S.normProcs) (← getMainGoal) ids with
          | some g => replaceMainGoal [g]
          | none => s.restore
      withMainContext (registerNames .rewrite names)
  if shapes then withMainContext shapeRegs

/-- Close a call `L.Calls img c u uf g args m k guard` through a frame contract
`hg : Satisfies img g (mg.withFrame img.code core)` (`Layout.calls_framed`): the UIR's callee run
(one block, `Program.Exec.deterministic`), the callee's activation and core context solved from its
entry atoms and its `pre` when that is atoms (`solveAtoms`; any other field the caller's), its
entry atoms and `pre` closed, and after its return (`introFramedReturn`) the caller resumed related
at its block. With `ranked := some (lem, close)`, the goal is a ranked invariant's
`I.Calls img c r g args m k guard`, by the lemma `lem` (`RankedInv.calls_framed`, no UIR), and
`close` closes what the return leaves (the guard's acceptance and the resumption at a label below
the rank, `x86_ranked`'s). -/
def closeFramedCall (S : Shared) (g : MVarId) (hg mg core : Expr)
    (ranked : Option (Name × (MVarId → TacticM (List MVarId))) := none) :
    TacticM (List MVarId) :=
    g.withContext do
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  let (c, A, M) := (argFromEnd ty (if ranked.isSome then 6 else 7), argFromEnd ty 3,
    argFromEnd ty 2)
  let some elems ← Eval.vectorElements? A | return [g]
  -- a layout's call (`x86_refine`, `uir_refine`), not a ranked invariant's (`x86_ranked`):
  -- a closed `Fin` value read in the frame's atoms, a buffer's contents solved from the caller's
  -- hypotheses, a shaped core's entry shape closed and its returned registers split by their widths;
  -- the call's register values in the normal form, so that what is solved from them (the
  -- activation, an atom core's addresses) is in the form of the caller's atoms
  let layoutCall := ranked.isNone
  let elems ← if !layoutCall then pure elems else elems.mapM fun e => do
    let e' ← whnfR e
    if e'.isAppOfArity ``Value.mk 2 then
      return mkApp2 (mkConst ``Value.mk) e'.appFn!.appArg! (← normTerm S e'.appArg!)
    return e
  let fs ← frameSimpOf #[mg, core] (finVal := layoutCall)
  let s ← saveState
  let lem := match ranked with
    | some (lem, _) => lem
    | none => ``X86Proofs.VM.Layout.calls_framed
  let some [hgM, h] ← observing? (applyLemma g lem)
    | s.restore; return [g]
  unless ← isDefEq (← hgM.getType) (← inferType hg) do s.restore; return [g]
  hgM.assign hg
  let h ← if ranked.isSome then pure h else do
    let [h] ← runOn h (evalTactic (← `(tactic| intro $(mkIdent `uo):ident $(mkIdent `hexec):ident
        $(mkIdent `hacc):ident))) | s.restore; return [g]
    -- the UIR callee's output, when one block returns it: by the dialect's evaluator where it has
    -- one (a UIR's: a call by specification), else by `rfl`
    if let some h' ← runSummary? h then pure h' else
    match ← observing? (runOn h (evalTactic (← `(tactic| (
        have huo := X86Proofs.CFG.Program.Exec.deterministic $(mkIdent `hexec) (.done rfl)
        subst huo
        clear $(mkIdent `hexec) $(mkIdent `hacc)))))) with
      | some [h'] => pure h'
      | _ => pure h
  h.withContext do
  -- the callee's activation and its core's context
  let fr' ← mvarsOf (mkConst ``X86Proofs.VM.Activation)
  let cg ← mvarsOf (← whnfD (← mkAppM ``X86Proofs.VM.FnCore.Ctx #[core]))
  -- the memory at entry the call's, assigned as it is (`isDefEq` could unfold its stores first)
  let orig ← projReduce (← mkAppM ``X86Proofs.VM.Activation.original #[fr'])
  if orig.isMVar then orig.mvarId!.assign M
  solveAtoms fs fr' (← mkAppM ``X86Proofs.VM.FrameInfo.entryAtoms #[mg, fr']) M elems
  let pre ← mkAppM ``X86Proofs.VM.FnCore.pre #[core, cg, fr', A, M]
  if let some r ← (do
      let r ← Simp.main pre fs.1 (methods := Simp.mkDefaultMethodsCore fs.2)
      return some r.1.expr) then
    -- the atoms: the whole `pre`, or, in a layout's call, a conjunct of it (a core with the ABI's
    -- shape, `AbiShape _ ∧ Atom.All …`)
    let mut lists := #[]
    let mut todo := [r]
    while let e :: rest := todo do
      todo := rest
      if e.isAppOfArity ``Refine.Atom.All 4 then lists := lists.push (e.getArg! 3)
      else if layoutCall && e.isAppOfArity ``And 2 then todo := e.getArg! 0 :: e.getArg! 1 :: todo
    for atoms in lists do
      solveAtoms fs cg atoms M elems
      -- a buffer's contents (an atom core's `.field`, `.words`): from the caller's hypotheses
      if layoutCall then solveFromHyps fs atoms
  -- the fields left, the caller's: from a context with frames (an activation and the core's: the
  -- activation's fields, and the core's where it is the callee's type), or from an activation
  let cTy ← whnfR (← instantiateMVars (← inferType c))
  if cTy.isAppOfArity ``Prod 2 then
    try inherit (← mkAppM ``Prod.mk #[fr', cg]) c catch _ => pure ()
  else
    try inherit fr' c catch _ => pure ()
  let cgTy ← whnfD (← inferType cg)
  if cgTy.isConstOf ``Unit || cgTy.isAppOf ``PUnit then
    let _ ← isDefEq cg (mkConst ``Unit.unit)
  -- a layout's call: the activation and the context in the normal form (`normFields`)
  let fr'' ← if layoutCall then normFields S fr' else instantiateMVars fr'
  let cg' ← if layoutCall then normFields S cg else instantiateMVars cg
  let frS ← Term.exprToSyntax fr''
  let cgS ← Term.exprToSyntax cg'
  let gs ← runOn h (evalTactic (← `(tactic| refine ⟨$frS, $cgS, rfl, ?_, ?_, ?_⟩)))
  let [ge, gp, gr] := gs | return gs
  let mut out := []
  -- the entry atoms, the core's `pre`
  if let some ge ← simpShallow fs ge then
    if let some ge ← simpShallow S.layout ge then
      for g' in ← runOn ge (evalTactic (← `(tactic| repeat' refine And.intro ?_ ?_))) do
        out := out ++ (← closeAtom S g')
  if let some gp ← simpShallow fs gp then
    if let some gp ← simpShallow S.layout gp then
      for g' in ← runOn gp (evalTactic (← `(tactic| repeat' refine And.intro ?_ ?_))) do
        -- a core with the ABI's shape: the call's registers each of its width, from their values
        -- (the layout's atoms) and the shapes known (`Widths.shapeProof?`)
        let gty := (← instantiateMVars (← g'.getType)).consumeMData
        if layoutCall && gty.isAppOfArity ``X86Proofs.VM.AbiShape 2 then
          match ← g'.withContext (Widths.shapeProof? (gty.getArg! 1)) with
          | .ok pf =>
            g'.assign pf
            continue
          | .error _ => pure ()
        out := out ++ (← closeAtom S g')
  -- the return: the caller resumed related at its block
  for gr' in ← runOn gr (do
      introFramedReturn S fs (shapes := layoutCall)
      evalTactic (← `(tactic| refine ⟨?_, ?_⟩))) do
    if let some gr'' ← simpShallow S.resume gr' then
      let ty := (← instantiateMVars (← gr''.getType)).consumeMData
      if let some (_, close) := ranked then out := out ++ (← close gr'')
      else if ty.isAppOf ``X86Proofs.VM.Layout.Rel then out := out ++ (← closeRel S gr'')
      else if let some ga ← normGoal S gr'' then out := out ++ [ga]
  return out

/-- Close a call `L.Calls img c u uf g args m k guard`: of the function itself (`Layout.calls_self`)
when `g` is the layout's function's name, else through a hypothesis `Satisfies img g (Lg.spec
img.code lab)` (`Layout.calls_spec`), then the entry and the resumption (`closeEnter`), or a frame
contract `Satisfies img g (FrameInfo.withFrame mg img.code core)` (`closeFramedCall`). -/
def closeCalls (S : Shared) (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  unless ty.isAppOf ``X86Proofs.VM.Layout.Calls do return [g]
  let L := argFromEnd ty 9
  let some callee ← strValue? (argFromEnd ty 4) | return [g]
  let fnE := (← whnfR (← inferType L)).getArg! 8
  let some self ← strValue? (← mkAppM ``X86Proofs.VM.LiftedFn.name #[fnE]) | return [g]
  if callee == self then
    match ← applyLemma g ``X86Proofs.VM.Layout.calls_self with
    | [hg, h] =>
      unless ← tryClose hg (evalTactic (← `(tactic| rfl))) do return [g]
      return ← closeEnter S h
    | gs => return gs
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let dty ← instantiateMVars d.type
    unless dty.isAppOf ``X86Proofs.VM.Satisfies do continue
    let some name ← strValue? (argFromEnd dty 1) | continue
    unless name == callee do continue
    unless (argFromEnd dty 0).isAppOf ``X86Proofs.VM.Layout.spec do
      -- a frame contract, the callee proved on its own
      if let some (mg, core) ← framedSpec? (argFromEnd dty 0) then
        let s ← saveState
        let left ← closeFramedCall S g d.toExpr mg core
        unless left == [g] do return left
        s.restore
      continue
    let s ← saveState
    match ← observing? (applyLemma g ``X86Proofs.VM.Layout.calls_spec) with
    | some [hg, hu, h] =>
      if ← isDefEq (← hg.getType) dty then
        hg.assign d.toExpr
        if ← tryClose hu (evalTactic (← `(tactic| rfl))) then
          return ← closeEnter S h
      s.restore
    | _ => s.restore
  return [g]

/-- Close a call `L.CallMatched img c u uf ⟨.fn g, args, m⟩ fr`: its continuation block read off
the frame, then the call (`closeCalls`). -/
def closeCallMatched (S : Shared) (g : MVarId) : TacticM (List MVarId) := g.withContext do
  match ← observing? (applyLemma g ``X86Proofs.VM.Layout.callMatched_fn) with
  | some [hk, h] =>
    unless ← tryClose hk (evalTactic (← `(tactic| rfl))) do return [g]
    closeCalls S h
  | _ => return [g]

/-- Close a target the run reached: a jump's (`Layout.Rel`), a call's (`Layout.CallMatched`) or a
return's (`Layout.RetRel`); `none` if `g` is not one. -/
def closeTarget? (S : Shared) (g : MVarId) : TacticM (Option (List MVarId)) := g.withContext do
  g.headBetaType
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  if ty.isAppOf ``X86Proofs.VM.Layout.Rel then return some (← closeRel S g)
  if ty.isAppOf ``X86Proofs.VM.Layout.RetRel then return some (← closeRet S g)
  if ty.isAppOf ``X86Proofs.VM.Layout.CallMatched then return some (← closeCallMatched S g)
  return none

/-! ### Running the function -/

/-- What a run goal's target is: a UIR jump's (a location related to it), a call's, a return's;
for `x86_block`, a location's predicate of its block's transfer (`at`: `fun l' => P' (F.run code
l')`, up to the first transfer that leaves the function's blocks), or any other predicate of a
location (`stop`: at such a transfer, the predicate at the block's own location); for `x86_ranked`,
a target whose step is a lemma of the run's (`fin`, `Run.step?`: `Ahead F code E l` from
`Onward F code E fin (F.run code l)`), to a block of `Run.stops` (`E` there) or to the first
transfer that leaves the function's blocks (`fin` of it). -/
inductive RunKind where
  | jump | call | ret | at | stop | fin

/-- Whether the body `b` of a run goal's target `fun l' => b` is a predicate of the location's
transfer, `P' (F.run code l')`. -/
def transferBody (b : Expr) : Bool :=
  b.isApp && b.appArg!.isAppOfArity ``X86Proofs.VM.Func.run 3 && b.appArg!.appArg! == .bvar 0

/-- The kind of a run goal `Ahead F code E l`, its location and target; `block` for `x86_block`'s
kinds (`at`, `stop`) in place of a UIR jump's. -/
def runGoal? (ty : Expr) (block := false) : Option (RunKind × Expr × Expr) :=
  let ty := ty.consumeMData
  if ty.isAppOfArity ``X86Proofs.VM.Ahead 4 then
    let E := ty.getArg! 2
    let l := ty.getArg! 3
    let other := if block then RunKind.stop else RunKind.jump
    let kind := match E with
      | .lam _ _ b _ =>
        if b.isAppOf ``X86Proofs.VM.CallTo then RunKind.call
        else if b.isAppOf ``X86Proofs.VM.ReturnOf then RunKind.ret
        else if block && transferBody b then RunKind.at
        else other
      | _ => other
    some (kind, E, l)
  else none

/-- Whether the location `l` is at the block a UIR jump's target `L.Rel code c u` starts at. -/
def atTarget (E l : Expr) : MetaM Bool := do
  let E := E.consumeMData
  unless E.isAppOf ``X86Proofs.VM.Layout.Rel do return false
  let L := argFromEnd E 3
  let u ← whnfR (argFromEnd E 0)
  unless u.isAppOfArity ``Location.mk 7 do return false
  let some st ← reduceField (← mkAppM ``X86Proofs.VM.Layout.start #[L, u.getArg! 4])
    (some labelIdx) | return false
  let st ← whnfD st
  unless st.isAppOfArity ``Option.some 2 do return false
  let l ← whnfR (← instantiateMVars l)
  unless l.isAppOfArity ``Location.mk 7 do return false
  return (← whnfD st.appArg!) == (← whnfD (l.getArg! 4))

/-- The function's block a location `l` is at, a literal; `none` if it is not one. -/
def blockOf? (l : Expr) : MetaM (Option Nat) := do
  let l ← whnfR (← instantiateMVars l)
  unless l.isAppOfArity ``Location.mk 7 do return none
  natValue? (← whnfD (l.getArg! 4))

/-- A run goal's target, for a message: the block a UIR jump's target label starts at, or the call
or the return the UIR's transfer is. -/
def targetMsg (kind : RunKind) (E : Expr) (block := false) : MetaM MessageData := do
  match kind with
  | .call => return if block then m!"a call" else m!"a call, the UIR block's transfer"
  | .ret => return if block then m!"a return" else m!"a return, the UIR block's transfer"
  | .at => return m!"a call, a return or a block to stop at"
  | .fin => return m!"a label of the invariant, a call or a return"
  | .stop | .jump =>
    let E := E.consumeMData
    let other := if kind matches .stop then m!"a block to stop at, a call or a return"
      else m!"the block the UIR's jump target starts at"
    unless E.isAppOf ``X86Proofs.VM.Layout.Rel do return other
    let u ← whnfR (argFromEnd E 0)
    unless u.isAppOfArity ``Location.mk 7 do return other
    let lab := u.getArg! 4
    let name ← ppExpr lab
    let some st ← reduceField (← mkAppM ``X86Proofs.VM.Layout.start #[argFromEnd E 3, lab])
      (some labelIdx) | return m!"the start of label `{name}`, the UIR's jump target"
    let st ← whnfD st
    if st.isAppOfArity ``Option.some 2 then
      if let some b ← natValue? (← whnfD st.appArg!) then
        return m!"block {b}, where label `{name}` starts (the UIR's jump target)"
    return m!"the start of label `{name}`, the UIR's jump target"

/-- A run's blocks, `0 → 1 → 2`: a block run again and again once (`2 ×31`), and the middle of a
long run left out. -/
def pathMsg (path : Array Nat) : MessageData := Id.run do
  let mut runs : Array (Nat × Nat) := #[]
  for b in path do
    runs := match runs.back? with
      | some (b', k) => if b' == b then runs.pop.push (b, k + 1) else runs.push (b, 1)
      | none => runs.push (b, 1)
  let one (r : Nat × Nat) := if r.2 == 1 then toString r.1 else s!"{r.1} ×{r.2}"
  let parts := if runs.size ≤ 12 then runs.toList.map one else
    (runs.extract 0 6).toList.map one ++ ["…"] ++
      (runs.extract (runs.size - 6) runs.size).toList.map one
  return " → ".intercalate parts

/-- The body of a type's declaration, under its binders. -/
def forallBody : Expr → Expr
  | .forallE _ _ b _ => forallBody b
  | e => e

/-- A run goal's step `Onward F code E fin (F.run code l)` with the block's body read off the
function (`Func.run_of_blocks`): `Block.eval (dialect code) body args m`, the body its definition
(`b<k> π`), not unfolded. -/
def readBlock (g : MVarId) : MetaM MVarId := g.withContext do
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  let t := ty.appArg!
  unless t.isAppOfArity ``X86Proofs.VM.Func.run 3 do return g
  let F := t.getArg! 0
  let code := t.getArg! 1
  let l ← whnfR (t.getArg! 2)
  unless l.isAppOfArity ``Location.mk 7 do return g
  let label := l.getArg! 4
  let blocks ← mkAppM ``X86Proofs.VM.Func.blocks #[F, label]
  let b ← withTransparency .default <| withCanUnfoldPred (fun cfg info => do
      let body := forallBody info.type
      if body.isAppOf ``X86Proofs.VM.Body || body.isAppOf ``Block then return false
      canUnfoldDefault cfg info) <| whnf blocks
  unless b.isAppOfArity ``Option.some 2 do return g
  let body := b.appArg!
  let h ← mkEqRefl b
  let eqn ← mkAppOptM ``X86Proofs.VM.Func.run_of_blocks
    #[some F, some code, some label, some body, some h, some (l.getArg! 5), some (l.getArg! 6)]
  let some (_, _, rhs) := (← inferType eqn).eq? | return g
  g.replaceTargetDefEq (mkApp ty.appFn! rhs)

/-! ### Evaluating a block -/

/-- Where one `x86_refine` (or `x86_block`, `block`; `x86_ranked`, `ranked`) is, for the message it
fails with if it runs out of heartbeats or paths: the label it proves (the block it starts at), what
it is doing, the branches of the function it could not decide so far (each run both ways), the
paths of the current run (one per UIR transfer: one, plus one per branch it could not decide), and
the hypotheses of those branches' conditions with their blocks, by which a goal left where the
function's transfer is not the UIR's is named (`namedMismatch`). -/
structure Progress where
  label : MessageData
  doing : IO.Ref MessageData
  undecided : IO.Ref (Array MessageData)
  paths : IO.Ref Nat
  branchHyps : IO.Ref (Std.HashMap FVarId Nat)
  block : Bool := false
  ranked : Bool := false

/-- A progress at the start of a label's proof (of `x86_block`'s run from a block, `block`; of a
ranked invariant's label, `ranked`). -/
def Progress.new (label : MessageData) (block := false) (ranked := false) : IO Progress := do
  return { label, doing := ← IO.mkRef m!"starting", undecided := ← IO.mkRef #[],
           paths := ← IO.mkRef 1, branchHyps := ← IO.mkRef {}, block, ranked }

/-- The tactic's name, for a message. -/
def Progress.tac (P : Progress) : String :=
  if P.block then "x86_block" else if P.ranked then "x86_ranked" else "x86_refine"

/-- Where the tactic started, for a message: `label `l``, or `block b`. -/
def Progress.origin (P : Progress) : MessageData :=
  if P.block then m!"block {P.label}" else m!"label `{P.label}`"

/-- Where a run's blocks are counted from, for a message: `the label`, or `the block`. -/
def Progress.start (P : Progress) : MessageData :=
  if P.block then m!"the block" else m!"the label"

/-- Record what the tactic does now. -/
def Progress.set (P : Progress) (m : MessageData) : IO Unit := P.doing.set m

/-- The branches of the function the tactic could not decide, for a message (the first eight). -/
def Progress.branchesMsg (P : Progress) : IO MessageData := do
  let undecided ← P.undecided.get
  let shown := undecided.extract 0 8
  let more := if undecided.size > 8 then m!"\n  … {undecided.size - 8} more" else m!""
  return if undecided.isEmpty then m!"" else
    m!"\nThe branches of the function it could not decide, each run both ways (an atom that \
      decides one, such as `n ≠ 0` or a bound, cuts the run):" ++
      shown.foldl (fun acc b => acc ++ m!"\n  {b}") m!"" ++ more

/-- The message of an `x86_refine` out of heartbeats (`budget`, the option's, `0` if the
declaration's): where it was, the branches it could not decide, and what to do. -/
def Progress.timeout (P : Progress) (budget : Nat) : IO MessageData := do
  let limit := if budget == 0 then m!"the declaration's heartbeats (`maxHeartbeats`)"
    else m!"`x86_refine.maxHeartbeats` ({budget})"
  if P.block then
    return m!"x86_block: out of heartbeats from block {P.label}, past {limit}, while \
      {← P.doing.get}.{← P.branchesMsg}\nA long block or a long run needs more: raise \
      `maxHeartbeats`; `x86_refine.maxHeartbeats` bounds one run to fail sooner."
  return m!"{P.tac}: out of heartbeats at label `{P.label}`, past {limit}, while \
    {← P.doing.get}.{← P.branchesMsg}\nA long block or a long run between two labels needs more: \
    raise `maxHeartbeats`; `x86_refine.maxHeartbeats` bounds one label to fail sooner."

/-- The message of an `x86_refine` whose run split into more than `x86_refine.maxPaths` (`max`)
paths: where, and the branches it could not decide. -/
def Progress.tooManyPaths (P : Progress) (max : Nat) (here : MessageData) : IO MessageData := do
  let between := if P.block then m!"" else m!" between two labels"
  return m!"{P.tac}: from {P.origin}, the run of the function split into more than \
    `x86_refine.maxPaths` ({max}) paths, at {here}.{← P.branchesMsg}\nRaise \
    `x86_refine.maxPaths` if the function has that many paths{between}."

/-- What one `x86_refine` keeps across its runs of the function: the shared state, its progress
(`P`), `cfg_eval`'s simp set (`eval`), the set that normalizes a step equation's right side at a
location (`post`), and the blocks evaluated so far, by their evaluation
`Block.eval dialect body args mem`, each with the free variables of its result (`evalBlock`). For
`x86_block` (`P.block`), the blocks it stops at (`stops`), and where each target stops
(`stopAt`): the registers and the store of its transfer, or of its location. With `step?`
(`x86_ranked`'s `RankedInv.ahead_of_step`), every run goal's step is that lemma's, its kind `fin`.
-/
structure Run where
  S : Shared
  P : Progress
  eval : Simp.Context × Simp.SimprocsArray
  post : Simp.Context × Simp.SimprocsArray
  blocks : IO.Ref (Std.HashMap Expr (Simp.Result × Array FVarId))
  stops : Array Nat := #[]
  stopAt : IO.Ref (Std.HashMap MVarId (Expr × Expr))
  step? : Option Name := none

/-- `cfg_eval [ls]`'s simp set (as `CFG/Eval.lean`'s `cfg_eval` builds it): its context and
simprocs, built once per `x86_refine` rather than once per block. -/
def evalContext (ls : SimpArgs) : TacticM (Simp.Context × Simp.SimprocsArray) := do
  let stx ← `(tactic| simp only [cfg_eval, ↓reduceIte, ↓reduceDIte, reduceCtorEq, Nat.reduceDiv,
    Nat.reduceLeDiff, Nat.reduceEqDiff, BitVec.reduceEq, BitVec.reduceNe, BitVec.reduceToNat,
    BitVec.reduceSignExtend, BitVec.reduceSetWidth, $ls,*])
  let { ctx, simprocs, .. } ← mkSimpContext stx (eraseLocal := false)
  let ctx ← ctx.setConfig { ctx.config with maxSteps := 10000000, bitVecOfNat := false }
  return (ctx, simprocs)

/-- What normalizes a step equation's right side at a location's values (`simpAt`): reading a value
of a known shape (`v[j]` the element, `⟨w, x⟩.get w` is `x`, `(Value.ofBool b).truth` is `b`), and
`cfg_eval`'s folding of literals and offsets, deciding of conditions on literals and dropping of
guards, a guard with `.stuck` on both sides too (`ite_self`). -/
def postContext : TacticM (Simp.Context × Simp.SimprocsArray) := do
  let stx ← `(tactic| simp only [↓reduceIte, ↓reduceDIte, reduceCtorEq, Nat.reduceDiv,
    Nat.reduceLeDiff, Nat.reduceEqDiff, BitVec.reduceEq, BitVec.reduceNe, BitVec.reduceToNat,
    BitVec.reduceSignExtend, BitVec.reduceSetWidth, X86Proofs.CFG.reduceGetElem,
    X86Proofs.CFG.reduceGetElemFin, Value.get_mk_setWidth, Value.truth_ofBool, BitVec.setWidth_eq,
    BitVec.setWidth_setWidth_of_le, eq_self_iff_true, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul,
    BitVec.reduceOfNat, BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceMul, BitVec.reduceNeg,
    BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceXOr, BitVec.reduceNot, BitVec.reduceHShiftLeft,
    BitVec.reduceHShiftRight, BitVec.reduceSShiftRight, BitVec.reduceRotateLeft,
    BitVec.reduceRotateRight, add_zero_lit, zero_add_lit, sub_zero_lit, xor_self_lit, sub_self_lit,
    and_true, ite_ite_none, Lift.reduceLtPow, Lift.reduceEqAnd, Lift.reduceAddOffset,
    Lift.reduceSubOffset, Lift.reduceAddNeg, Lift.reduceSubNeg, ite_self])
  let { ctx, simprocs, .. } ← mkSimpContext stx (eraseLocal := false)
  -- no congruence lemmas: `ite_congr` would visit each branch under its condition, with a cache of
  -- its own, and abstract the condition out of the branch's proof, at each of a block's guards
  let ctx ← Simp.mkContext { ctx.config with maxSteps := 10000000, bitVecOfNat := false }
    ctx.simpTheorems {}
  -- a guard as large as the rest of the block is not unified with `.stuck` (`ite_self`)
  X86Proofs.Refine.Tactic.fastSelf ctx simprocs

/-- A run's state over the shared state `S`, stopping at the blocks `stops`. -/
def Run.new (S : Shared) (P : Progress) (stops : Array Nat := #[]) : TacticM Run := do
  return { S, P, eval := ← evalContext #[], post := ← postContext, blocks := ← IO.mkRef {},
           stops, stopAt := ← IO.mkRef {} }

/-- Record that the targets `gs` stop at the registers and the store of `e`: a location, or an
output (`Output.mk`). -/
def Run.record (R : Run) (gs : List MVarId) (e : Expr) : MetaM Unit := do
  let e ← whnfR (← instantiateMVars e)
  let n := e.getAppNumArgs
  let pair? :=
    if e.isAppOfArity ``CFG.Location.mk 7 then some (e.getArg! 5, e.getArg! 6)
    else if e.isAppOf ``CFG.Output.mk && n ≥ 3 then some (e.getArg! (n - 3), e.getArg! (n - 1))
    else none
  let some pair := pair? | return
  R.stopAt.modify fun m => gs.foldl (fun m g => m.insert g pair) m

/-- The step equation `NS.b<k>_eval` of a block definition `NS.b<k>` (a lifted program's `Eval`
module), if the environment has it. -/
def stepEquation? (body : Expr) : MetaM (Option Name) := do
  let .const (.str pre s) _ := body.getAppFn | return none
  let n := Name.str pre (s ++ "_eval")
  return if (← getEnv).contains n then some n else none

/-- A block's evaluation `t` (`Block.eval (dialect cm) (b<k> π) args mem`) by the block's step
equation (`∀ cm mem π v, (b<k> π).eval (dialect cm) v mem = rhs`), its binders, by their types,
instantiated at `t`'s code map, store, placement and values: its right side, and the instance.
`none` unless the instance's left side is `t`. -/
def ofEquation? (t : Expr) : MetaM (Option (Expr × Expr)) := do
  let_expr Block.eval _ _ _ _ _ _ dialect _ body args mem := t | return none
  let some n ← stepEquation? body | return none
  let info ← getConstInfo n
  unless info.levelParams.isEmpty && body.isApp && dialect.isApp do return none
  let (π, cm) := (body.appArg!, dialect.appArg!)
  let mut ty := info.type
  let mut vals := #[]
  while ty.isForall do
    let .forallE _ d b _ := ty | unreachable!
    let v := if d.isConstOf ``CodeMap then cm else if d.isConstOf ``Ram then mem
      else if d.isConstOf ``Placement then π else args
    vals := vals.push v
    ty := b
  let some (_, lhs, rhs) := (ty.instantiateRev vals).eq? | return none
  unless lhs == t do return none
  return some (rhs, mkAppN (mkConst n) vals)

/-! A guard `if c then t else .stuck` of a block's evaluation, rewritten from its condition's and
its rest's equations (`simpGuard`). -/

theorem ite_guard_congr {α : Sort u} {c c' : Prop} [inst : Decidable c] [inst' : Decidable c']
    {t t' e : α} (hc : c = c') (ht : t = t') : @ite α c inst t e = @ite α c' inst' t' e := by
  subst hc ht
  rw [show inst = inst' from Subsingleton.elim _ _]

theorem ite_guard_true {α : Sort u} {c : Prop} [Decidable c] {t t' e : α} (hc : c = True)
    (ht : t = t') : ite c t e = t' := by
  subst ht
  simp [hc]

theorem ite_guard_false {α : Sort u} {c : Prop} [Decidable c] {t e : α} (hc : c = False) :
    ite c t e = e := by
  simp [hc]

theorem ite_guard_self {α : Sort u} {c : Prop} [Decidable c] {t e : α} (ht : t = e) :
    ite c t e = e := by
  subst ht
  exact ite_self t

/-- A guard `e = if c then t else .stuck` simplified from its condition and its rest, each by
`simp`, the equation by a lemma at the guard's own terms: the rest where the condition becomes
`True`, `.stuck` where it becomes `False` or the rest does, else the guard of the new condition
(decidable as the old one is, `decidable_of_decidable_of_eq`). `simp`'s own congruence of an `ite`
instantiates its congruence theorem at the branch, the rest of the block, at each guard: a cost of
the block's guards times its size. `none` if `e` is not a guard. -/
def simpGuard (e : Expr) : SimpM (Option Simp.Result) := do
  let_expr ite α c inst t el := e | return none
  unless el.isAppOf ``Transfer.stuck do return none
  let us := e.getAppFn.constLevels!
  let rc ← Simp.simp c
  if rc.expr.isFalse then
    return some { expr := el, proof? := some (mkAppN (mkConst ``ite_guard_false us)
      #[α, c, inst, t, el, ← rc.getProof]) }
  let rt ← Simp.simp t
  if rt.expr == el then
    return some { expr := el, proof? := some (mkAppN (mkConst ``ite_guard_self us)
      #[α, c, inst, t, el, ← rt.getProof]) }
  if rc.expr.isTrue then
    return some { expr := rt.expr, proof? := some (mkAppN (mkConst ``ite_guard_true us)
      #[α, c, inst, t, rt.expr, el, ← rc.getProof, ← rt.getProof]) }
  if rc.proof?.isNone && rt.proof?.isNone then
    -- nothing, or a definitional change: the same instance
    return some { expr := mkApp5 e.getAppFn α rc.expr inst rt.expr el }
  let inst' := if rc.proof?.isNone then inst else
    mkApp4 (mkConst ``decidable_of_decidable_of_eq) c rc.expr inst (rc.proof?.getD inst)
  return some { expr := mkApp5 e.getAppFn α rc.expr inst' rt.expr el,
                proof? := some (mkAppN (mkConst ``ite_guard_congr us)
                  #[α, c, rc.expr, inst, inst', t, rt.expr, el, ← rc.getProof, ← rt.getProof]) }

/-- Whether `e` mentions the values `args` or the store `mem`, recorded for each subterm (each
visited once): where a step equation's right side can change at a location. -/
partial def changing (args mem e : Expr) : StateM (Std.HashMap Expr Bool) Bool := do
  if let some b := (← get)[e]? then return b
  let b ← if e == args || e == mem then pure true else match e with
    | .app f a => do
      let x ← changing args mem f
      let y ← changing args mem a
      pure (x || y)
    | .lam _ t b _ | .forallE _ t b _ => do
      let x ← changing args mem t
      let y ← changing args mem b
      pure (x || y)
    | .letE _ t v b _ => do
      let x ← changing args mem t
      let y ← changing args mem v
      let z ← changing args mem b
      pure (x || y || z)
    | .mdata _ b | .proj _ _ b => changing args mem b
    | _ => pure false
  modify (·.insert e b)
  return b

/-- `rhs`, a step equation's right side at a location's values `args` and store `mem`, simplified
with `post`: the values' and the store's parts two levels down (`Eval.deepParts`) as locals, put
back after, as `cfg_eval` reads an operation's operands (`Eval.simpOperation`). The values are in
the normal form already; what changes is where the equation reads them (`v[j]`, `mem`): a register
read of a value with its width (`⟨64, x⟩.get 64` is `x`), offsets folded, conditions on literals
decided, a guard left with `.stuck` on both sides dropped (`ite_self`). -/
def simpAt (post : Simp.Context × Simp.SimprocsArray) (rhs args mem : Expr) :
    MetaM Simp.Result := do
  let elems := (← Eval.vectorElements? args).getD #[]
  let (index, parts) := (elems.push mem).foldl (fun p o => Eval.deepParts o 2 p) ({}, #[])
  let types ← X86Proofs.Refine.Rust.timed "simpAt: parts' types" (parts.mapM inferType)
  withLocalDeclsDND (types.map (`part, ·)) fun fvars => do
    let abstract (e : Expr) :=
      if parts.isEmpty then e else e.replace fun e => index[e]?.map (fvars[·]!)
    let (rhs, args, mem) ← X86Proofs.Refine.Rust.timed "simpAt: abstract" (pure (abstract rhs, abstract args, abstract mem))
    let changes ← X86Proofs.Refine.Rust.timed "simpAt: changing" (pure (Id.run ((changing args mem rhs).run {})).2)
    let skip (e : Expr) : Bool := !(changes.getD e true)
    let m := Simp.mkDefaultMethodsCore post.2
    let methods := { m with
      pre := fun e => do
        if skip e then return .done { expr := e }
        if let some r ← simpGuard e then return .done r
        m.pre e
      dpre := fun e => if skip e then return .done e else m.dpre e }
    let r := (← X86Proofs.Refine.Rust.timed "simpAt: simp" (Simp.main rhs post.1 (methods := methods))).1
    if parts.isEmpty then return r
    let back (e : Expr) : MetaM Expr := return (← instantiateMVars e).replaceFVars fvars parts
    X86Proofs.Refine.Rust.timed "simpAt: back" do
      return { expr := ← back r.expr, proof? := ← r.proof?.mapM back }

/-- `e` with each vector literal's size proof the literal's own (`Eval.mkVectorLiteral`'s, by
`rfl`). `simp` rewrites a literal's elements under `Vector.mk` by casting its size proof along the
proof of the elements' equation (`Eq.ndrec`): the result's `arguments` then carry, in a proof, the
whole evaluation of the block (20,000 nodes at 1,666 instructions), which every later step that
matches, assigns or instantiates the location's registers walks again. The two literals are
definitionally equal (proof irrelevance), so the equation's proof stands. -/
def cleanVectors (e : Expr) : MetaM Expr := do
  let found := (e.find? fun x => Eval.isVectorLiteral x && !x.appArg!.isAppOf ``Eq.refl
    && !x.appArg!.isAppOf ``rfl).isSome
  unless found do return e
  Meta.transform e (pre := fun x => do
    unless Eval.isVectorLiteral x do return .continue
    let h := x.appArg!
    if h.isAppOf ``Eq.refl || h.isAppOf ``rfl || h.approxDepth < 4 then return .continue
    let args := x.getAppArgs
    let some elems := Eval.listElements? args[2]!.appArg! | return .continue
    return .visit (← Eval.mkVectorLiteral args[0]! args[1]! elems))

/-- A block's evaluation `t` (`Block.eval dialect body args mem`, `readBlock`) to what the block
does: by the block's step equation if the environment has one (`ofEquation?`, its right side
simplified at the location, `simpAt`), else by `cfg_eval`'s simp set (`Eval.evalBlock`, a block
definition tagged `@[cfg_block]`). Each result is recorded for the run, by `t`, and used again
while its free variables are in context: the runs on each side of a UIR branch start at one
location. `none` if `t` is not a block `cfg_eval` evaluates. -/
def evalBlock (R : Run) (t : Expr) : MetaM (Option Simp.Result) := do
  let t ← instantiateMVars t
  let lctx ← getLCtx
  if let some (r, fvs) := (← R.blocks.get)[t]? then
    if fvs.all lctx.contains then return some r
  let mut r : Simp.Result := { expr := t }
  if let some (rhs, eqn) ← X86Proofs.Refine.Rust.timed "evalBlock: equation instantiated" (ofEquation? t) then
    let r' ← X86Proofs.Refine.Rust.timed "evalBlock: simpAt" (simpAt R.post rhs (t.getArg! 9) (t.getArg! 10))
    r := { expr := r'.expr, proof? := some (← X86Proofs.Refine.Rust.timed "evalBlock: mkEqTrans" (mkEqTrans eqn (← r'.getProof))) }
  else
    unless Eval.isStep (← getEnv) t do return none
    r := (← Simp.main t R.eval.1 (methods := Simp.mkDefaultMethodsCore R.eval.2)).1
  r := { expr := ← instantiateMVars r.expr, proof? := ← r.proof?.mapM instantiateMVars }
  r := { r with expr := ← X86Proofs.Refine.Rust.timed "evalBlock: vector literals" (cleanVectors r.expr) }
  X86Proofs.Refine.Rust.timed "evalBlock: recorded" do
    unless r.expr.hasMVar || (r.proof?.map (·.hasMVar)).getD false do
      let fvs (e : Expr) := ((CollectFVars.main e) {}).fvarIds
      R.blocks.modify (·.insert t (r, fvs r.expr ++ ((r.proof?.map fvs).getD #[])))
  return some r

/-- A run goal's step `Onward F code E fin t` with `t` the block's evaluation (`readBlock`):
`t` rewritten to what the block does (`evalBlock`). `none` if it is not one. -/
def stepBlock (R : Run) (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  unless ty.isApp do return none
  let s ← saveState
  try
    let some r ← evalBlock R ty.appArg! | return none
    let target := mkApp ty.appFn! r.expr
    let some h := r.proof? | return some (← g.replaceTargetDefEq target)
    X86Proofs.Refine.Rust.timed "stepBlock: replaceTargetEq" do
      some <$> g.replaceTargetEq target (← mkCongrArg ty.appFn! h)
  catch _ =>
    s.restore
    return none

/-- A branch's condition `hc` in the goal `g` (in the normal form, once `branchContradicts` kept
it), printed. -/
def branchCond (g : MVarId) : MetaM MessageData := g.withContext do
  let some d := (← getLCtx).findFromUserName? `hc | return m!"?"
  addMessageContext (MessageData.ofExpr (← instantiateMVars d.type))

/-- A run goal's step whose block the tactic cannot evaluate (`stepBlock` failed), left: named in a
message (the block, its definition, why: no step equation and no `@[cfg_block]`, or `cfg_eval`
failing on it, or no block read off the function) and tagged `unevaluated_b<k>`, so that it is not
an opaque goal. -/
def unevaluated (R : Run) (b? : Option Nat) (path : Array Nat) (g : MVarId) : MetaM MVarId :=
    g.withContext do
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  let t := if ty.isApp then ty.appArg! else ty
  let why : MessageData ← match_expr t with
    | Block.eval _ _ _ _ _ _ _ _ body _ _ =>
      let name : MessageData := match body.getAppFn.constName? with
        | some n => m!"`{.ofConstName n}`"
        | none => m!"{body}"
      if (← stepEquation? body).isSome then
        pure m!"its definition {name} has a step equation, which does not apply here"
      else if Eval.isStep (← getEnv) t then
        pure m!"`cfg_eval` fails on its definition {name}"
      else
        pure m!"its definition {name} has no step equation (`_eval`) and is not `@[cfg_block]` (a \
          block over the lift's `--step-limit` instructions, or one written by hand)"
    | _ => pure m!"no block of that number is read off the function (`Func.blocks`)"
  let b := b?.map toString |>.getD "?"
  let tag := Name.mkSimple s!"unevaluated_b{b}"
  logInfo m!"{R.P.tac}: from {R.P.origin}, block {b} of the function (blocks \
    {pathMsg path} from {R.P.start}) is not evaluated: {why}. Its run is left as the goal `{tag}`."
  g.setTag tag
  return g

/-- A goal `False` where the function's transfer is not the UIR's (`afterStep`): after a branch of
the function the tactic could not decide, the goal that the last such branch of the run is not
taken, `¬ cond` (its condition reverted), tagged `branch_b<k>` by the branch's block (an atom that
decides the branch, such as `n ≠ 0`, is what is missing); with no such branch, `False` tagged
`mismatch`. -/
def namedMismatch (R : Run) (g : MVarId) : MetaM MVarId := g.withContext do
  let hyps ← R.P.branchHyps.get
  let mut last : Option (FVarId × Nat) := none
  for d in ← getLCtx do
    if let some b := hyps[d.fvarId]? then last := some (d.fvarId, b)
  let some (h, b) := last
    | g.setTag `mismatch
      return g
  let cond ← instantiateMVars (← h.getType)
  let (_, g) ← g.revert #[h] (preserveOrder := true)
  let g ← g.replaceTargetDefEq (mkNot cond)
  g.setTag (Name.mkSimple s!"branch_b{b}")
  return g

/-- Apply the lemma `n` to `g` as `applyLemma` does (its conclusion unified with the goal, its
explicit arguments left as goals), with the arguments `named` (by their binders' names) given
first. -/
def applyNamed (g : MVarId) (n : Name) (named : List (Name × Expr)) : MetaM (List MVarId) :=
    g.withContext do
  let f ← mkConstWithFreshMVarLevels n
  let (ms, bis, concl) ← forallMetaTelescope (← inferType f)
  let names ← getParamNames n
  for (x, v) in named do
    let some i := names.findIdx? (· == x) | throwError "x86_refine: `{n}` has no argument `{x}`"
    unless ← isDefEq ms[i]! v do throwError "x86_refine: `{n}`'s argument `{x}`"
  unless ← isDefEq concl (← g.getType) do throwError "x86_refine: `{n}` does not apply"
  g.assign (mkAppN f ms)
  let mut out := []
  for m in ms, bi in bis do
    if bi.isExplicit && !(← m.mvarId!.isAssigned) then
      m.mvarId!.setKind .syntheticOpaque
      out := out ++ [m.mvarId!]
  return out

/-- One block of a run goal `Ahead F code E l` towards a location's predicate of its block's
transfer, `E = fun l' => P' (F.run code l')` (`Ahead.of_step_at`, with `P := fun l' => P'`). -/
def applyStepAt (g : MVarId) (E : Expr) : MetaM (List MVarId) := do
  let .lam n ty b bi := E.consumeMData | throwError "x86_block: not a transfer's predicate"
  let P := Expr.lam n ty b.appFn! bi
  applyNamed g ``X86Proofs.VM.Ahead.of_step_at [(`P, P), (`hE, ← mkEqRefl E)]

/-- `Onward.guard` on a step `ty = Onward F code E fin t` of a guard `t = if c then x else .stuck`:
the goals of the guard `c` and of the step on `x`, the lemma applied at the step's own terms.
(Unifying its statement with the goal assigns `x`, the rest of the block, with a check of the
whole of it, at each of a block's guards.) -/
def guardStep (g : MVarId) (ty t : Expr) : MetaM (MVarId × MVarId) := g.withContext do
  let a := ty.getAppArgs
  let (c, inst, x) := (t.getArg! 1, t.getArg! 2, t.getArg! 3)
  -- named as the lemma's hypotheses, as a goal of the lemma applied by unification is (a guard
  -- left to the user is `case hg`)
  let gg ← mkFreshExprSyntheticOpaqueMVar c `hg
  let gr ← mkFreshExprSyntheticOpaqueMVar (mkApp ty.appFn! x) `h
  g.assign (mkAppN (mkConst ``X86Proofs.VM.Onward.guard) #[a[0]!, a[1]!, a[2]!, a[3]!, c, inst, x, gg, gr])
  return (gg.mvarId!, gr.mvarId!)

mutual

/-- Run the function from a run goal's location, a block at a time, until its target: `path` the
blocks run so far from the label. It fails at once, naming the blocks, where the function comes to a
block of `path` again (unless `x86_refine.unroll`): the run would go around a loop until
`x86_refine.runDepth`, its terms growing, for a target it does not reach; and where it has run
`x86_refine.runDepth` blocks. It stops at the block a UIR jump's target starts at, and at a block of
`R.stops` (`x86_block`'s), the location's predicate left there (`Ahead.here`). -/
partial def runLifted (R : Run) (depth : Nat) (first : Bool) (path : Array Nat) (g : MVarId) :
    TacticM Leaves := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let some (kind, E, l) := runGoal? ty R.P.block | return { left := [g] }
  let kind := if R.step?.isSome then RunKind.fin else kind
  let b? ← blockOf? l
  let stopHere ← X86Proofs.Refine.Rust.timed "run: at target?" do
    if first then pure false
    else if b?.any R.stops.contains then pure true
    else match kind with
      | .jump | .stop => atTarget E l
      | _ => pure false
  if stopHere then
    let gs ← X86Proofs.Refine.Rust.timed "run: Ahead.here" (applyLemma g ``X86Proofs.VM.Ahead.here)
    for g' in gs do g'.headBetaType
    R.record gs l
    return { targets := gs }
  let target ← targetMsg kind E R.P.block
  if let some b := b? then
    if path.contains b && !x86_refine.unroll.get (← getOptions) then
      if R.P.block then
        throwError "x86_block: from block {R.P.label}, the function comes to block {b} again \
          (blocks {pathMsg (path.push b)}) without reaching {target}: a loop of the \
          function with no block to stop at. `x86_block (stop := [{b}])` stops at block {b}; \
          `set_option x86_refine.unroll true` goes around the loop instead, at most \
          `x86_refine.runDepth` blocks."
      if R.P.ranked then
        throwError "x86_ranked: from label {R.P.label}, the function comes to block {b} again \
          (blocks {pathMsg (path.push b)}) without reaching {target}: a loop of the function \
          with no label of the invariant. A label at block {b} (in the invariant's `labels`, with \
          its atoms and rank) cuts it; `set_option x86_refine.unroll true` goes around the loop \
          instead, at most `x86_refine.runDepth` blocks."
      throwError "x86_refine: from label `{R.P.label}`, the function comes to block {b} again \
        (blocks {pathMsg (path.push b)}) without reaching {target}. Either the \
        UIR's transfer goes to the wrong label (or the layout's `start` of it is wrong), or a \
        loop of the function between the two has no label of its own: a label of the layout at \
        block {b} cuts it. `set_option x86_refine.unroll true` goes around the loop instead, \
        at most `x86_refine.runDepth` blocks."
  if depth == 0 then
    if R.P.block then
      throwError "x86_block: from block {R.P.label}, the run reached `x86_refine.runDepth` \
        ({runDepth (← getOptions)}) after blocks {pathMsg path} without reaching \
        {target}: raise `x86_refine.runDepth` if the function runs that many blocks, \
        or stop on the way (`x86_block (stop := [b])`)."
    if R.P.ranked then
      throwError "x86_ranked: from label {R.P.label}, the run reached `x86_refine.runDepth` \
        ({runDepth (← getOptions)}) after blocks {pathMsg path} without reaching {target}: \
        raise `x86_refine.runDepth` if the function runs that many blocks between two labels, \
        or give the invariant a label on the way."
    throwError "x86_refine: from label `{R.P.label}`, the run reached `x86_refine.runDepth` \
      ({runDepth (← getOptions)}) after blocks {pathMsg path} without reaching \
      {target}: raise `x86_refine.runDepth` if the function runs that many blocks \
      between two labels, or give the layout a label on the way."
  let path := path ++ b?.toArray
  R.P.set m!"evaluating block {pathMsg (b?.toArray)} of the function (blocks {pathMsg path} \
    from {R.P.start}, toward {target})"
  let step : MetaM (List MVarId) := match kind with
    | .jump => applyLemma g ``X86Proofs.VM.Ahead.of_step_jump
    | .call => applyLemma g ``X86Proofs.VM.Ahead.of_step_call
    | .ret => applyLemma g ``X86Proofs.VM.Ahead.of_step_ret
    | .stop => applyLemma g ``X86Proofs.VM.Ahead.of_step_stop
    | .at => applyStepAt g E
    | .fin => match R.step? with
      | some n => applyLemma g n
      | none => throwError "x86_refine: a run of kind `fin` with no step lemma"
  let mut gs := []
  for g' in ← X86Proofs.Refine.Rust.timed "run: step lemma" step do
    let g' ← X86Proofs.Refine.Rust.timed "run: readBlock" (readBlock g')
    let r ← traced (fun r => return m!"block {pathMsg b?.toArray}: " ++ match r with
        | .ok (some _) => m!"evaluated"
        | .ok none => m!"not evaluated"
        | .error _ => m!"failed")
      (stepBlock R g')
    match r with
    | some g'' => gs := gs ++ [g'']
    | none => return { left := [← unevaluated R b? path g'] }
  let mut out : Leaves := {}
  for g' in gs do
    out := out ++ (← afterStep R kind l depth path g')
  return out

/-- After one block (the last of `path`, at the location `loc`, towards a target of `kind`): its
guards, its branches, on along a jump to its own block, or the final transfer. -/
partial def afterStep (R : Run) (kind : RunKind) (loc : Expr) (depth : Nat) (path : Array Nat)
    (g : MVarId) : TacticM Leaves := g.withContext do
  let ty := (← X86Proofs.Refine.Rust.timed "afterStep: goal's type" (instantiateMVars (← g.getType))).consumeMData
  unless ty.isAppOfArity ``X86Proofs.VM.Onward 5 do return { left := [g] }
  let t := ty.appArg!.consumeMData
  let here := pathMsg (path.extract (path.size - 1) path.size)
  if t.isAppOfArity ``ite 5 then
    if (t.getArg! 4).isAppOf ``Transfer.stuck then
      match ← X86Proofs.Refine.Rust.timed "afterStep: Onward.guard" (do
          let (gg, gr) ← guardStep g ty t
          pure [gg, gr]) with
      | [gg, gr] =>
        R.P.set m!"closing a guard of block {here} (blocks {pathMsg path} from {R.P.start})"
        let left ← traced (fun r => return m!"guard of block {here}: " ++ match r with
            | .ok [] => m!"closed"
            | .ok gs => m!"{gs.length} left"
            | .error _ => m!"failed")
          (X86Proofs.Refine.Rust.timed "afterStep: closeGuards" (closeGuards R.S gg))
        let rest ← afterStep R kind loc depth path gr
        return { rest with left := left ++ rest.left }
      | gs => return { left := gs }
    let mut kept := #[]
    for g' in ← applyLemma g ``X86Proofs.VM.Onward.ite do
      let (hc, g') ← g'.intro `hc
      -- printed only where it is shown (a condition on a long block's values is a large term)
      let cond ← g'.withContext do
        addMessageContext (MessageData.ofExpr (← instantiateMVars (← hc.getType)))
      R.P.set m!"deciding a branch of block {here} (blocks {pathMsg path} from {R.P.start}) on \
        {cond}"
      let r ← traced (fun r => do
          match r with
          | .ok none => return m!"branch of block {here}: dropped (it contradicts what is \
              known), on {cond}"
          | .ok (some g'') => return m!"branch of block {here}: kept, on {← branchCond g''}"
          | .error _ => return m!"branch of block {here}: failed, on {cond}")
        (branchContradicts R.S g')
      if let some g'' := r then
        kept := kept.push g''
    if let #[g₁, g₂] := kept then
      -- a branch it could not decide: both ways kept, one more path
      R.P.undecided.modify (·.push m!"block {here} (blocks {pathMsg path}): {← branchCond g₂}")
      for gk in [g₁, g₂] do
        gk.withContext do
          if let some d := (← getLCtx).findFromUserName? `hc then
            R.P.branchHyps.modify (·.insert d.fvarId (path.back?.getD 0))
      R.P.paths.modify (· + 1)
      let max := x86_refine.maxPaths.get (← getOptions)
      if max != 0 && (← R.P.paths.get) > max then
        throwError (← R.P.tooManyPaths max
          m!"block {here} (blocks {pathMsg path} from {R.P.start})")
    let mut out : Leaves := {}
    for g'' in kept do
      out := out ++ (← afterStep R kind loc depth path g'')
    return out
  -- `x86_block`'s final transfer: its predicate of the location and the transfer (`at`), or of the
  -- block's location (`stop`), whatever the transfer
  let stopAt (lem : Name) : TacticM Leaves := do
    let gs ← applyLemma g lem
    -- `Onward.jump_other`'s first goal: the jump's target is not a block of the function
    let (side, targets) := if lem == ``X86Proofs.VM.Onward.jump_other then (gs.take 1, gs.drop 1)
      else ([], gs)
    let mut left := []
    for g' in side do
      unless ← tryClose g' (evalTactic (← `(tactic| (intro _ h; cases h)))) do left := left ++ [g']
    for g' in targets do g'.headBetaType
    R.record targets (if kind matches .stop || t.isAppOf ``Transfer.stuck then loc else t.getArg! 5)
    return { targets, left }
  let final := kind matches .at | .stop | .fin
  if t.isAppOf ``Transfer.jump then
    match ← X86Proofs.Refine.Rust.timed "afterStep: Onward.jump" (observing? (applyLemma g ``X86Proofs.VM.Onward.jump)) with
    | some [hb, h] =>
      unless ← X86Proofs.Refine.Rust.timed "afterStep: the jump's block by rfl" (tryClose hb (evalTactic (← `(tactic| rfl)))) do return { left := [hb, h] }
      return ← runLifted R (depth - 1) false path h
    | _ =>
      if final then return ← stopAt ``X86Proofs.VM.Onward.jump_other
      return { left := [g] }
  if final then
    if t.isAppOf ``Transfer.call then return ← stopAt ``X86Proofs.VM.Onward.call
    if t.isAppOf ``Transfer.returned then return ← stopAt ``X86Proofs.VM.Onward.returned
    if t.isAppOf ``Transfer.stuck then return ← stopAt ``X86Proofs.VM.Onward.stuck
  -- A final transfer: the target, or, if the UIR's transfer is another, `False`, left, named after
  -- the branch it could not decide (`namedMismatch`).
  let finish (lem₁ lem₂ : Name) : TacticM Leaves := do
    let mut out : Leaves := {}
    for g' in ← applyLemma g lem₁ do
      g'.headBetaType
      match ← observing? (applyLemma g' lem₂) with
      | some gs =>
        for g'' in gs do g''.headBetaType
        R.record gs (t.getArg! 5)
        out := out ++ { targets := gs }
      | none =>
        let g'' ← if ← isDefEq (← g'.getType) (mkConst ``False) then
          namedMismatch R (← g'.replaceTargetDefEq (mkConst ``False)) else pure g'
        out := out ++ { left := [g''] }
    return out
  if t.isAppOf ``Transfer.call then
    return ← finish ``X86Proofs.VM.Onward.call ``X86Proofs.VM.CallTo.intro
  if t.isAppOf ``Transfer.returned then
    return ← finish ``X86Proofs.VM.Onward.returned ``X86Proofs.VM.ReturnOf.intro
  return { left := [g] }

end

/-- The run of a run goal `g`, with the state `R`: one path at its start
(`x86_refine.maxPaths`). -/
def runLiftedGoal (R : Run) (g : MVarId) : TacticM Leaves := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  unless (runGoal? ty R.P.block).isSome do return { left := [g] }
  R.P.paths.set 1
  runLifted R (runDepth (← getOptions)) true #[] g

/-! ### The steps -/

/-- Step 1's unpacking, on a goal `fn.code.Placed π img.code → ∀ c arguments store l,
L.Rel img.code c ⟨label, arguments, store⟩ l → T c arguments store l` whatever `T` is (`intro` runs
it with `T` a local variable): the placement `hplaced`, the context, the UIR and lifted locations
and the relation introduced, and the relation unpacked into hypotheses. Returns the names of the
atoms' hypotheses (`introAtoms`); no goal is left at a label whose block is another's. -/
def introCore : TacticM (Array Name) := do
  let rs := regVars "a"
  let (cI, pI, memI, hframeI, hatomsI, largsI) := (mkIdent `c, mkIdent `p, mkIdent `mem,
    mkIdent `hframe, mkIdent `hatoms, mkIdent `largs)
  evalTactic (← `(tactic| intro $(mkIdent `hplaced):ident $cI:ident arguments store l h))
  withMainContext do
    let ty ← whnfD (← inferType (← getLocalDeclFromUserName `c).toExpr)
    if ty.isAppOfArity ``Prod 2 && isActivation ty then
      evalTactic (← `(tactic| obtain ⟨$(mkIdent `fr):ident, $cI:ident⟩ := $cI:ident))
  evalTactic (← `(tactic| (
    obtain ⟨hlabel, hblock, hp, $hframeI:ident⟩ := h
    clear hblock
    dsimp only at hlabel hp
    obtain ⟨$pI:ident, hargs, hstore, $hatomsI:ident⟩ := hp
    rw [hargs, hstore]
    clear hargs hstore arguments store
    obtain ⟨llabel, $largsI:ident, $memI:ident⟩ := l
    dsimp only at hlabel $hatomsI:ident $hframeI:ident
    simp only [refine_layout, Option.some.injEq, reduceCtorEq] at hlabel)))
  if (← getGoals).isEmpty then return #[]
  evalTactic (← `(tactic| (
    subst hlabel
    revert $hatomsI:ident
    refine X86Proofs.Refine.args_cases (fun $[$rs]* => ?_) $largsI:ident
    clear $largsI:ident
    intro $hatomsI:ident)))
  splitValue `p
  withMainContext do
    evalTactic (← `(tactic| simp only [refine_layout] at $hatomsI:ident $hframeI:ident))
  withMainContext do
    let some hd := (← getLCtx).findFromUserName? `hatoms | return #[]
    let names ← introAtoms hd.fvarId "atom"
    substRegs "a" names
    substFacts "a" names
    return names

/-- `e` with the local variable `F` replaced by `val`, an application of it beta-reduced, and the
local variable `k` by `kv`. -/
def instantiateTarget (F : FVarId) (val : Expr) (k : FVarId) (kv : Expr) (e : Expr) :
    MetaM Expr :=
  Core.transform e (pre := fun e => do
    match e.getAppFn with
    | .fvar x =>
      if x == F then return .done (val.beta e.getAppArgs)
      if x == k && e.isFVar then return .done kv
      return .continue
    | _ => return .continue)

/-- Introduce a block obligation's placement (`hplaced : fn.code.Placed π img.code`, from which a
store's apartness from its instruction follows, `storeProof?`), context, UIR and lifted locations
and relation, and unpack the relation into hypotheses (step 1).

The unpacking (`introCore`) runs with the obligation's conclusion `L.MatchedBy img c l
(P.runBlock D ⟨label, arguments, store⟩)` behind a local variable `F c arguments store l`, and the
conclusion is put back once the hypotheses are in place. `MatchedBy` is a match on the UIR block's
transfer, so the conclusion's weak head normal form is the whole UIR block evaluated, and the
steps of the unpacking that ask for it (`rcases` of each hypothesis, the elaboration of an
application against the goal) would each pay for the block: seconds at a thousand instructions,
for hypotheses whose number does not depend on the block. -/
def intro : TacticM Unit := do
  evalTactic (← `(tactic| unfold X86Proofs.VM.Layout.BlockSimulation))
  let g ← getMainGoal
  let rest := (← getGoals).drop 1
  let target ← instantiateMVars (← g.getType)
  -- `(F, val, g1)`: the goal with its conclusion `val c arguments store l` as `F c arguments store l`
  let hidden? ← g.withContext <| forallBoundedTelescope target (some 6) fun xs body => do
    unless xs.size == 6 do return none
    let vars := #[xs[1]!, xs[2]!, xs[3]!, xs[4]!]
    if body.containsFVar xs[0]!.fvarId! || body.containsFVar xs[5]!.fvarId! then return none
    let val ← mkLambdaFVars vars body
    withLocalDeclD (← mkFreshUserName `F) (← inferType val) fun F => do
      let g1 ← mkFreshExprSyntheticOpaqueMVar (← mkForallFVars xs (mkAppN F vars)) (← g.getTag)
      return some (F.fvarId!, val, g1.mvarId!)
  let some (F, val, g1) := hidden?
    | throwError "x86_refine: not a `Layout.BlockSimulation` goal{indentExpr target}"
  setGoals [g1]
  let names ← introCore
  -- what is left, closed over what the unpacking introduced, is asked of the conclusion itself
  let k ← mkFreshFVarId
  let mut kv := mkFVar k
  let mut introduce := 0
  if let [g2] ← getGoals then
    let lctx := (← g2.getDecl).lctx
    let index := (lctx.get! F).index
    let after := lctx.foldl (init := #[]) fun acc d =>
      if d.index > index then acc.push d.fvarId else acc
    let (reverted, g3) ← g2.revert after (preserveOrder := true)
    let ty ← instantiateTarget F val k kv (← instantiateMVars (← g3.getType))
    kv ← g.withContext (mkFreshExprSyntheticOpaqueMVar ty (← g.getTag))
    g3.assign (mkFVar k)
    introduce := reverted.size
  else unless (← getGoals).isEmpty do
    throwError "x86_refine: the relation's unpacking left more than one goal"
  g.assign (← instantiateTarget F val k kv (← instantiateMVars (mkMVar g1)))
  if kv.isFVar then
    setGoals rest
    return
  let (_, g') ← kv.mvarId!.introNP introduce
  setGoals (g' :: rest)
  withMainContext (registerNames .rewrite names)

/-- A goal `L.MatchedBy img c l t` at a transfer `t` as what the function must do, by the lemma of
`t`'s constructor (`Layout.matches_jump`, …, each `rfl`) at the goal itself: the goal left
(`some none`: a stuck transfer, closed); `none` where `t` is not a transfer's constructor. (`simp`
with the lemmas visits the transfer's values first.) -/
def matchTransfer (g : MVarId) : MetaM (Option (Option MVarId)) := g.withContext do
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  unless ty.isAppOf ``X86Proofs.VM.Layout.MatchedBy && ty.isApp do return none
  let t := ty.appArg!.consumeMData
  let lem? := if t.isAppOf ``Transfer.jump then some ``X86Proofs.VM.Layout.matches_jump
    else if t.isAppOf ``Transfer.call then some ``X86Proofs.VM.Layout.matches_call
    else if t.isAppOf ``Transfer.returned then some ``X86Proofs.VM.Layout.matches_returned
    else none
  if t.isAppOf ``Transfer.stuck then
    let s ← saveState
    try
      let [] ← applyLemma g ``X86Proofs.VM.Layout.matches_stuck | throwError "stuck"
      return some none
    catch _ =>
      s.restore
      return none
  let some lem := lem? | return none
  let s ← saveState
  let c ← mkConstWithFreshMVarLevels lem
  let (_, _, eq) ← forallMetaTelescope (← inferType c)
  let some (_, lhs, rhs) := eq.eq? | return none
  unless ← isDefEq lhs ty do
    s.restore
    return none
  return some (some (← g.replaceTargetDefEq (← instantiateMVars rhs)))

/-- A goal `L.MatchedBy img c l t` split at each branch of the UIR's transfer `t`
(`Layout.matches_ite`, the condition `hu` in each goal), by the lemma unified with the goal once a
branch (`refine … (fun hu => ?_) (fun hu => ?_)` elaborates the two functions against the goal and
its values). -/
partial def splitTransfer (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  unless ty.isAppOf ``X86Proofs.VM.Layout.MatchedBy && ty.isApp do return [g]
  unless ty.appArg!.consumeMData.isAppOfArity ``ite 5 do return [g]
  let s ← saveState
  try
    let tag ← g.getTag
    let [gx, gy] ← applyLemma g ``X86Proofs.VM.Layout.matches_ite | throwError "matches_ite"
    gx.setTag (tag ++ `refine_1)
    gy.setTag (tag ++ `refine_2)
    let (_, gx) ← gx.intro `hu
    let (_, gy) ← gy.intro `hu
    return (← splitTransfer gx) ++ (← splitTransfer gy)
  catch _ =>
    s.restore
    return [g]

/-- Step 2 for a dialect that has an evaluator of its own, by the dialect's constant: on the goal
`L.MatchedBy img c l (P.runBlock D ⟨label, arguments, store⟩)`, with the user's lemmas, it leaves
per UIR transfer what the function must do, as `uir` does. Another module registers one in an
`initialize` block (`Uir/Refine/Tactic.lean`, for `Uir.dialect`). -/
initialize uirRunners : IO.Ref (Std.HashMap Name (SimpArgs → TacticM Unit)) ← IO.mkRef {}

/-- Read the layout's arguments and store at the label, run the UIR block and split its branches
(`hu`), leaving per transfer what the function must do (step 2). -/
def uir (ls : SimpArgs) : TacticM Unit := withMainContext do
  let ty := (← instantiateMVars (← getMainTarget)).consumeMData
  unless ty.isAppOf ``X86Proofs.VM.Layout.MatchedBy do
    throwError "x86_refine: not a `Layout.MatchedBy` goal"
  let L := argFromEnd ty 4
  -- a dialect with an evaluator of its own
  if let some dn := (← whnfR (← layoutDialect L)).getAppFn.constName? then
    if let some run := (← uirRunners.get)[dn]? then
      run ls
      return
  let udefs ← X86Proofs.Refine.Rust.timed "uir: dialect's definitions" do (← constDefs (← layoutDialect L)).mapM simpArg
  let set ← simpArg ``X86Proofs.Refine.Tactic.reduceGetElemSet
  let huI := mkIdent `hu
  -- with the native engine, the block run natively (`uir_eval`, `X86Proofs/Native/Uir.lean`); else,
  -- and where that does not apply, by `cfg_eval`
  let native ← X86Proofs.Refine.Rust.native <&&> X86Proofs.Refine.Rust.enabled
  let byNative ← if native then
      (do
        let t0 ← IO.monoMsNow
        evalTactic (← `(tactic| simp only [refine_layout]))
        X86Proofs.Refine.Rust.debug s!"  uir: layout read {(← IO.monoMsNow) - t0} ms"
        evalTactic (← `(tactic| uir_eval))
        X86Proofs.Refine.Rust.debug s!"  uir: evaluated natively {(← IO.monoMsNow) - t0} ms"
        pure true) <|> pure false
    else pure false
  X86Proofs.Refine.Rust.debug s!"  the UIR's block run natively: {byNative}"
  unless byNative do
    evalTactic (← `(tactic| (
      simp only [refine_layout]
      cfg_eval [$udefs,*, $set, $ls,*])))
  -- a read of the UIR's own vector store: only where the block's result has one (the simp set
  -- visits the whole result to find none)
  let hasSet (g : MVarId) : TacticM Bool := do
    return ((← instantiateMVars (← g.getType)).find? (·.isAppOf ``Vector.set)).isSome
  if !byNative || (← (← getGoals).anyM hasSet) then
    X86Proofs.Refine.Rust.timed "uir: simp only [reduceGetElemSet]" (evalTactic (← `(tactic| try simp only [$set])))
  X86Proofs.Refine.Rust.timed "uir: readVectors" (do setGoals (← (← getGoals).mapM fun g => readVectors g))
  X86Proofs.Refine.Rust.timed "uir: matches_ite" (do setGoals (← (← getGoals).flatMapM fun g => splitTransfer g))
  -- the branches' conditions, where the block has branches
  let hasHu (g : MVarId) : TacticM Bool := g.withContext do
    return ((← getLCtx).findFromUserName? `hu).isSome
  if ← (← getGoals).anyM hasHu then
    X86Proofs.Refine.Rust.timed "uir: hu simp" (evalTactic (← `(tactic| (
      all_goals try simp only [Dialect.ofPure, $udefs,*, refine_norm, ite_eq_right_iff,
        ite_eq_left_iff, BitVec.reduceEq, imp_false, Classical.not_not, $ls,*] at $huI:ident))))
  -- each transfer as what the function must do: by its lemma at the transfer (`matchTransfer`),
  -- else by `simp` with the three
  let mut gs := []
  for g in ← getGoals do
    match ← X86Proofs.Refine.Rust.timed "uir: transfer matched" (matchTransfer g) with
    | some (some g') => gs := gs ++ [g']
    | some none => pure ()
    | none =>
      gs := gs ++ (← runOn g (evalTactic (← `(tactic| first
        | exact X86Proofs.VM.Layout.matches_stuck
        | simp only [X86Proofs.VM.Layout.matches_jump, X86Proofs.VM.Layout.matches_call,
            X86Proofs.VM.Layout.matches_returned]))))
  setGoals gs

/-- The label of a VM layout's block obligation `L.BlockSimulation img label`, printed. -/
def goalLabel : TacticM MessageData := withMainContext do
  return m!"{← ppExpr (← instantiateMVars (← getMainTarget)).consumeMData.appArg!}"

/-- Run `x`, one `x86_refine`, within `x86_refine.maxHeartbeats` if it is set, and within what is
left of the declaration's heartbeats less a reserve (a twentieth, at most 5,000 thousand): out of
them, it fails with where it was (`Progress.timeout`) rather than Lean's bare "deterministic
timeout", and the reserve lets Lean report that and finish the declaration. On any failure the
state is restored, so the proof term half built (a run of many blocks) is not processed further. -/
def withProgress (P : Progress) (x : TacticM Unit) : TacticM Unit := do
  let budget := x86_refine.maxHeartbeats.get (← getOptions) * 1000
  let c ← readThe Core.Context
  let max ← if c.maxHeartbeats == 0 then pure budget else do
    let left := c.maxHeartbeats - ((← IO.getNumHeartbeats) - c.initHeartbeats)
    let mine := Nat.max 1 (left - Nat.min (left / 20) 5000000)
    pure (if budget == 0 then mine else Nat.min budget mine)
  let run : TacticM Unit := if max == 0 then x else
    withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := max }) x
  let s ← saveState
  tryCatchRuntimeEx run fun ex => do
    s.restore
    unless ex.isMaxHeartbeat do throw ex
    throwError (← P.timeout (budget / 1000))

/-- Whether the goal is a VM layout's block obligation. -/
def isVMGoal : TacticM Bool := withMainContext do
  let ty ← instantiateMVars (← getMainTarget)
  return ty.consumeMData.isAppOf ``X86Proofs.VM.Layout.BlockSimulation

/-- What a target of the run is, for the trace: a jump's relation at a label, a call, a return. -/
def targetKind (g : MVarId) : MetaM MessageData := do
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  if ty.isAppOf ``X86Proofs.VM.Layout.Rel then
    let u ← whnfR (argFromEnd ty 1)
    if u.isAppOfArity ``Location.mk 7 then return m!"the jump to label `{← ppExpr (u.getArg! 4)}`"
    return m!"a jump"
  if ty.isAppOf ``X86Proofs.VM.Layout.RetRel then return m!"the return"
  if ty.isAppOf ``X86Proofs.VM.Layout.CallMatched then return m!"a call"
  return m!"a target"

/-- Split the location's registers, the local `x`, into variables `a0`, `a1`, … (`args_cases`):
the hypotheses on it reverted, and introduced again after. -/
def splitArgs (x : FVarId) : TacticM Unit := do
  let g ← getMainGoal
  let (reverted, g) ← g.revert #[x] (preserveOrder := true)
  let (xv, g) ← g.intro1P
  replaceMainGoal [g]
  let rs := regVars "a"
  withMainContext do
    let xI ← Term.exprToSyntax (mkFVar xv)
    evalTactic (← `(tactic| refine X86Proofs.Refine.args_cases (fun $[$rs]* => ?_) $xI))
  withMainContext do
    let g ← getMainGoal
    let g ← g.clear xv
    let (_, g) ← g.introNP (reverted.size - 1)
    replaceMainGoal [g]

/-- `x86_refine`'s configuration, `x86_refine (close := false)`. -/
structure RefineConfig where
  /-- Whether to close the targets the run reaches (a jump's relation, a call, a return); off, the
  tactic stops before them and leaves them as goals: the relation unpacked, the UIR block run, the
  function run, its guards closed and its branches decided as usual. -/
  close : Bool := true

/-- `x86_refine`'s configuration from its syntax. -/
declare_config_elab elabRefineConfig RefineConfig

/-- `x86_guards`'s work on `g`: a step `Onward F code E fin (if guard then t else .stuck)` has each
of its guards closed in turn (`Onward.guard`), down to what the block does after them, left as a
goal with the guards not closed; any other goal is a guard, its conjuncts closed as `x86_refine`
closes a block's guards (`closeGuards`). -/
partial def guardsOn (S : Shared) (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  if ty.isAppOfArity ``X86Proofs.VM.Onward 5 then
    let t := ty.appArg!.consumeMData
    if t.isAppOfArity ``ite 5 && (t.getArg! 4).isAppOf ``Transfer.stuck then
      let (gg, gr) ← guardStep g ty t
      return (← closeGuards S gg) ++ (← guardsOn S gr)
    return [g]
  closeGuards S g

end X86Proofs.VM.Tactic

/-- `x86_refine (close := false)? [lemmas]` on a function's layout (`VM/Refine/Layout.lean`): the
obligation `L.BlockSimulation img label` unpacked, the UIR block run, the function run a block at a
time, the targets closed (the module doc). With `(close := false)` it stops before closing the
targets, and leaves them as goals. `set_option trace.x86_refine true` traces each step with the
heartbeats it took. -/
syntax "x86_refine" Lean.Parser.Tactic.optConfig (" [" Lean.Parser.Tactic.simpLemma,* "]")? :
  tactic

open Lean Elab Tactic X86Proofs.VM.Tactic in
open X86Proofs.Refine.Tactic (traced) in
elab_rules : tactic
  | `(tactic| x86_refine $cfg:optConfig $[[$ls,*]]?) => do
    let cfg ← elabRefineConfig cfg
    -- the engine asked for exists and, if it needs the native library, the library loads: said
    -- here, once, and not where a step that would use it is tried and its failure caught
    discard X86Proofs.Refine.Rust.enabled
    unless ← isVMGoal do
      throwError "x86_refine: not a `Layout.BlockSimulation` goal{indentExpr (← getMainTarget)}"
    let ls := ls.map (·.getElems) |>.getD #[]
    let label ← goalLabel
    let P ← Progress.new label
    let t0 ← IO.monoMsNow
    withProgress P <| traced (fun _ => return m!"x86_refine at label `{label}`") do
      P.set m!"unpacking the relation at the label"
      X86Proofs.Refine.Rust.debug "x86_refine starts"
      X86Proofs.Refine.Rust.timed "phase: unpack" (traced (fun _ => return m!"unpacking the relation") intro)
      if (← getGoals).isEmpty then return
      P.set m!"running the UIR's block at the label (`cfg_eval`) and splitting its branches"
      X86Proofs.Refine.Rust.timed "phase: uir" (traced (fun _ => do return m!"the UIR's block: {(← getGoals).length} transfers") (uir ls))
      let S ← X86Proofs.Refine.Rust.timed "shared state" (sharedNew ls)
      let R ← X86Proofs.Refine.Rust.timed "run state" (Run.new S P)
      let mut left := []
      for g in ← getGoals do
        let leaves ← traced (fun r => return m!"the run of the function: " ++ match r with
            | .ok l => m!"{l.targets.length} targets, {l.left.length} goals left"
            | .error _ => m!"failed")
          (X86Proofs.Refine.Rust.timed "phase: run" (runLiftedGoal R g))
        X86Proofs.Refine.Rust.debug s!"run done, {leaves.targets.length} targets"
        for t in leaves.targets do
          unless cfg.close do
            left := left ++ [t]
            continue
          X86Proofs.Refine.Rust.debug "closing a target"
          P.set m!"closing a target of the run (its atoms, its frame, a callee's contract)"
          let kind ← t.withContext (targetKind t)
          let gs ← traced (fun r => return m!"{kind}: " ++ match r with
              | .ok [] => m!"closed"
              | .ok gs => m!"{gs.length} goals left"
              | .error _ => m!"failed")
            (X86Proofs.Refine.Rust.timed "phase: targets" (do return (← closeTarget? S t).getD [t]))
          left := left ++ gs
        left := left ++ leaves.left
      setGoals left
    X86Proofs.Refine.Rust.debug s!"x86_refine: {(← IO.monoMsNow) - t0} ms in all"
    X86Proofs.Refine.Rust.dumpTimers

/-- `x86_guards [lemmas]`: close the guards of a lifted block as `x86_refine` does (a load or a
store inside a `readable` or `writable` region of the context, carried through the stores and the
calls' frames since; any other condition in the normal form, by an assumption, evaluation or
`refine_arith`), and nothing else. On a step `Onward F code E fin (if guard then t else .stuck)`
(a block run by hand) it closes the step's guards in turn and leaves what the block does after
them; on any other goal, a guard, it closes its conjuncts. It fails if it changes nothing. -/
syntax "x86_guards" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

open Lean Elab Tactic X86Proofs.VM.Tactic in
elab_rules : tactic
  | `(tactic| x86_guards $[[$ls,*]]?) => do
    let S ← sharedNew (ls.map (·.getElems) |>.getD #[])
    let g ← getMainGoal
    let left ← guardsOn S g
    if left == [g] then throwError "x86_guards: no guard closed{indentExpr (← g.getType)}"
    replaceMainGoal left
