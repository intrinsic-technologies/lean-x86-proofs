import X86Proofs.VM.Refine.Tactic
import X86Proofs.VM.Refine.Ranked

/-!
# `x86_ranked`: a ranked invariant's label, by running the function

`x86_ranked [lemmas]? (params := t)?` proves the obligation of one label `b` (a literal) of a ranked
invariant (`RankedInv`, `VM/Refine/Ranked.lean`):

```lean
I.LabelVC img b
```

`I` is a constant (`def inv : RankedInv fn π Ctx`), and the helper definitions its atoms are written
with are tagged `refine_layout`, as a layout's are. There is no UIR: the steps are `x86_refine`'s
(`VM/Refine/Tactic.lean`) without its step 2.

1. **Unpacking the label** (`rankedIntro`). The placement `hplaced : fn.code.Placed π img.code`
   (from which a store's apartness from its own instruction follows), the context (`fr` for an
   activation; a pair of one and a core's split into `fr` and `c`), the parameters `p` (split into
   their fields), the registers (`a0`, `a1`, …, `args_cases`), the store `mem`, each atom a
   hypothesis `atomN` (a register atom substituted), and the frame `hframe`. The invariant's fields
   at a literal label are read by `refine_layout`'s simprocs here (`rankedAtoms`, …), so that only
   the label's entry is read.
2. **The run** (`runLifted`, a run of kind `fin` with `RankedInv.ahead_of_step` as its step): the
   function a block at a time from `b`, its guards closed and its branches decided or split as
   `x86_refine` does, along jumps to its own blocks, stopping at a label of the invariant (`labels`,
   the run's `stops`), a call or a return. A loop of the function with no label fails at once, as
   does a run of `x86_refine.runDepth` blocks.
3. **The exits.**
   - **A label** `b'` (`RankedInv.exit_below`, `closeBelow`): its membership by `decide`, its block
     by `rfl`; its parameters solved from its atoms at the run's registers and store
     (`solveParams`: a register atom's value from the register, a `mem` atom's from the stored
     word, as `solveContext` solves a callee's context), else from `(params := t)`; its atoms and
     the frame closed as a layout's target's (`closeAtomsFrame`); the rank's decrease
     `I.rank b' c p' < I.rank b c p` in the normal form, by `refine_arith` (`omega`), else left,
     tagged `rank`.
   - **A return** (`RankedInv.next_returned`, `closeDone`): its tag, the done atoms, the frame.
   - **A call** by name (`RankedInv.next_call`, its continuation block by `rfl`): through a frame
     contract `Satisfies img g (FrameInfo.withFrame mg img.code core)` in context
     (`RankedInv.calls_framed`, `closeFramedCall`: the callee's activation and context solved, its
     entry atoms and `pre` closed, and after its return the caller at its continuation, a label
     below the rank, closed as above). Any other contract (a self call through `SatisfiesBelow`
     among them) leaves the `RankedInv.Calls` goal, for `RankedInv.calls_of_satisfies`.
   What it cannot close is left as a goal; a transfer that is not an exit (a tail call, a stuck
   block) is left as its `RankedInv.Next` goal, which is `False`.

**Parameters the atoms do not give.** A parameter is solved by unification with the location's
values, so a ghost value (an iteration count that no register holds as it is, `fibNat k` in RCX)
is solved where its atom's value at the run's registers is an instance of the atom (`fibNat (k + 1)`
for `fibNat ?k`), not where it is another term (`0` for `fibNat ?k`). There, `(params := t)` gives
it: `t` is elaborated at the parameters' type of each label the run reaches whose parameters are
left, and used where it elaborates. A field of type `Unit` is `()`. A parameter left fails with a
message naming the label.

**Tests.** `BareMetalLiftExamples/Fib/Ranked.lean` proves `fib`'s three labels with one
`x86_ranked` each. `X86ProofsTest/Tactic/Ranked.lean` proves a loop over a buffer of run-time length
(`xor8`, a store in its body), a rank left to the user, a call through a frame contract (`Calls`'
`f`), and checks the messages.
-/

namespace X86Proofs.VM.Tactic

open Lean Meta Elab Tactic
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift
open X86Proofs.Refine.Tactic (Shared runOn tryClose applyLemma regVars introAtoms substRegs
  registerNames splitValue closeAtomsFrame closeAtom simpShallow closeValue normGoal projReduce
  traced)

/-! ### Reading a ranked invariant -/

/-- The position of the invariant in an application of a field of `VM.RankedInv`: after its three
parameters (the function, the placement, the context's type). -/
def rankedIdx : Nat := 3

/-- `e` with the `match`es at its head reduced (`reduceMatcher?`, a literal label against its
patterns, at default transparency: a numeral's pattern is decided by `instDecidableEqNat`),
beta-reduced, and nothing else unfolded. -/
partial def reduceMatches (e : Expr) : MetaM Expr := do
  let e := e.headBeta
  unless ← isMatcherApp e do return e
  match ← withDefault (reduceMatcher? e) with
  | .reduced e' => reduceMatches e'
  | _ => return e

/-- A field of a ranked invariant `I` (a constant, or one applied), at a literal label (the argument
after `I`) if `labelled`: `I` unfolded to its structure instance, the field's value applied to the
arguments and its `match` on the label reduced (`reduceMatches`), so that only the label's entry is
read and what it names (another layout's atoms, a helper definition) is left as it is written. -/
def reduceRanked (e : Expr) (labelled : Bool) : MetaM (Option Expr) := do
  let args := e.getAppArgs
  let some I := args[rankedIdx]? | return none
  let .const n _ := I.getAppFn | return none
  let some (.defnInfo _) := (← getEnv).find? n | return none
  if labelled then
    let some b := args[rankedIdx + 1]? | return none
    if (← natValue? b).isNone then return none
  let some fn := e.getAppFn.constName? | return none
  let some info ← getProjectionFnInfo? fn | return none
  let some Iv ← withDefault (unfoldDefinition? I) | return none
  let Iv ← whnfCore Iv
  let .const cn _ := Iv.getAppFn | return none
  unless cn == info.ctorName do return none
  let some f := Iv.getAppArgs[info.numParams + info.i]? | return none
  let r ← reduceMatches (mkAppN f (args.extract (rankedIdx + 1) args.size))
  if labelled && (← isMatcherApp r) then return none
  return some r

dsimproc [refine_layout] rankedLabels (X86Proofs.VM.RankedInv.labels _) := fun e => do
  return match ← reduceRanked e false with | some r => .visit r | none => .continue
dsimproc [refine_layout] rankedParams (X86Proofs.VM.RankedInv.Params _ _) := fun e => do
  return match ← reduceRanked e true with | some r => .visit r | none => .continue
dsimproc [refine_layout] rankedAtoms (X86Proofs.VM.RankedInv.atoms _ _ _ _) := fun e => do
  return match ← reduceRanked e true with | some r => .visit r | none => .continue
dsimproc [refine_layout] rankedRank (X86Proofs.VM.RankedInv.rank _ _ _ _) := fun e => do
  return match ← reduceRanked e true with | some r => .visit r | none => .continue
dsimproc [refine_layout] rankedDone (X86Proofs.VM.RankedInv.done _ _) := fun e => do
  return match ← reduceRanked e false with | some r => .visit r | none => .continue
dsimproc [refine_layout] rankedRetAddr (X86Proofs.VM.RankedInv.retAddr _ _) := fun e => do
  return match ← reduceRanked e false with | some r => .visit r | none => .continue
dsimproc [refine_layout] rankedOriginal (X86Proofs.VM.RankedInv.original _ _) := fun e => do
  return match ← reduceRanked e false with | some r => .visit r | none => .continue
dsimproc [refine_layout] rankedRegions (X86Proofs.VM.RankedInv.regions _ _) := fun e => do
  return match ← reduceRanked e false with | some r => .visit r | none => .continue

/-- The labels of a ranked invariant `I`, read as literals; `none` if they are not a literal list of
numerals. -/
def rankedLabels? (I : Expr) : MetaM (Option (Array Nat)) := do
  let mut e ← whnfD (← mkAppM ``X86Proofs.VM.RankedInv.labels #[I])
  let mut out := #[]
  repeat
    match_expr e with
    | List.cons _ hd tl =>
      let some n ← natValue? hd | return none
      out := out.push n
      e ← whnfD tl
    | List.nil _ => return some out
    | _ => return none
  return some out

/-! ### Unpacking a label -/

/-- Introduce a label's obligation `I.LabelVC img b` (step 1): the placement `hplaced`, the context
(`fr` if it is an activation; a pair of one and a core's split into `fr` and `c`), the parameters
`p` split into their fields (`splitValue`), the registers as variables `a0`, `a1`, … (`args_cases`),
the store `mem`, the label's atoms read (`refine_layout`) and split into hypotheses `atomN`, a
register atom substituted (`substRegs`), each recorded for the normal form, and the frame
`hframe`. -/
def rankedIntro : TacticM Unit := do
  let rs := regVars "a"
  let ctxTy ← withMainContext do
    let ty := (← instantiateMVars (← getMainTarget)).consumeMData
    let Ity ← whnfR (← inferType (ty.getArg! rankedIdx))
    whnfD (Ity.getArg! 2)
  let cI := mkIdent (if ctxTy.isConstOf ``X86Proofs.VM.Activation then `fr else `c)
  let (pI, memI, hframeI, hatomsI, largsI) := (mkIdent `p, mkIdent `mem, mkIdent `hframe,
    mkIdent `hatoms, mkIdent `largs)
  evalTactic (← `(tactic| (
    unfold X86Proofs.VM.RankedInv.LabelVC
    intro $(mkIdent `hplaced):ident $cI:ident $pI:ident $largsI:ident $memI:ident
      $hatomsI:ident $hframeI:ident)))
  if ctxTy.isAppOfArity ``Prod 2 && isActivation ctxTy then
    evalTactic (← `(tactic| obtain ⟨$(mkIdent `fr):ident, $cI:ident⟩ := $cI:ident))
  evalTactic (← `(tactic| (
    revert $hatomsI:ident
    refine X86Proofs.Refine.args_cases (fun $[$rs]* => ?_) $largsI:ident
    clear $largsI:ident
    intro $hatomsI:ident)))
  splitValue `p
  withMainContext do
    evalTactic (← `(tactic| simp only [refine_layout] at $hatomsI:ident $hframeI:ident))
  if (← getGoals).isEmpty then return
  withMainContext do
    let some hd := (← getLCtx).findFromUserName? `hatoms | return
    let names ← introAtoms hd.fvarId "atom"
    substRegs "a" names
    withMainContext (registerNames .rewrite names)

/-! ### Closing the exits -/

/-- The parameters of label `b` of the invariant `I`, in context `c`, at a location's registers
`args` (a literal vector) and store `m`: a value made of metavariables (`mvarsOf`), each field
that the label's atoms name assigned from the location (a register atom's value from the register,
a `low` atom's from its low bits, a `mem` atom's from the stored word, an atom's value unified only
while it holds a field unassigned), read again until no field is assigned; then `hint` (`(params :=
t)`), elaborated at the parameters' type, where fields are left; a field of type `Unit` `()`. It
fails, naming the label, if a field is left. -/
def solveParams (S : Shared) (I b c args m : Expr) (hint? : Option Term) : TacticM Expr := do
  let pty ← whnfD (← mkAppM ``X86Proofs.VM.RankedInv.Params #[I, b])
  let p ← mvarsOf pty
  let atoms ← mkAppM ``X86Proofs.VM.RankedInv.atoms #[I, b, c, p]
  let some elems ← Eval.vectorElements? args
    | throwError "x86_ranked: the registers at label {b} are not a literal vector{indentExpr args}"
  let unassigned : MetaM Nat := return (← getMVars (← instantiateMVars p)).size
  let open? (v : Expr) : MetaM Bool := return (← instantiateMVars v).hasExprMVar
  let mut before := (← unassigned) + 1
  while (← unassigned) < before && (← unassigned) > 0 do
    before ← unassigned
    for hd in ← literalAtoms S.layout (← instantiateMVars atoms) do
      let hd ← projReduce (← instantiateMVars hd)
      match_expr hd with
      | Refine.Atom.reg r v =>
        if ← open? v then
          if let some k ← Eval.indexValue? r then
            if let some x := elems[k]? then
              let _ ← isDefEq v (← whnfR x)
      | Refine.Atom.low r w v =>
        if ← open? v then
          if let some k ← Eval.indexValue? r then
            if let some x := elems[k]? then
              let x ← whnfR x
              if x.isAppOfArity ``Value.mk 2 then
                let _ ← isDefEq v (← mkAppM ``BitVec.setWidth #[w, x.appArg!])
      | Refine.Atom.mem addr w v =>
        if ← open? v then
          let _ ← isDefEq v (← mkAppM ``memLoad #[m, ← projReduce (← instantiateMVars addr), w])
      | _ => pure ()
  if (← unassigned) > 0 then
    if let some t := hint? then
      let s ← saveState
      try
        let e ← Tactic.elabTermEnsuringType t pty
        unless ← isDefEq p e do s.restore
      catch _ => s.restore
  for mv in ← getMVars (← instantiateMVars p) do
    let ty ← whnfD (← mv.getType)
    if ty.isConstOf ``Unit || ty.isAppOf ``PUnit then
      mv.assign (mkConst ``PUnit.unit [Level.one])
  let p ← instantiateMVars p
  if p.hasExprMVar then
    let bv := (← natValue? b).map toString |>.getD "?"
    throwError "x86_ranked: the parameters of label {bv} (`{pty}`) are not given by its atoms at \
      the registers and the store the run reaches there: no atom's value there is an instance of \
      the atom's (a ghost value, such as an iteration count at the first iteration). Give them \
      with `x86_ranked (params := …)`."
  return p

/-- Close the rank's decrease `I.rank b' c p' < I.rank b c p`: the ranks read (`refine_layout`),
then as a value (`closeValue`: an assumption, evaluation, `refine_arith`), in the normal form if
that fails; else left, tagged `rank`. -/
def closeRank (S : Shared) (g : MVarId) : TacticM (List MVarId) := do
  let some g ← simpShallow S.layout g | return []
  if ← closeValue S g (final := false) then return []
  let some g' ← normGoal S g | return []
  if ← closeValue S g' then return []
  g'.setTag `rank
  return [g']

/-- Close a label the run reached, `I.Below code c r ⟨b', args', m'⟩`: its membership in the labels
by `decide`, its block by `rfl`, its parameters solved (`solveParams`), its atoms and the frame
(`closeAtomsFrame`) and the rank's decrease (`closeRank`). -/
def closeBelow (S : Shared) (hint? : Option Term) (g : MVarId) : TacticM (List MVarId) :=
    g.withContext do
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  unless ty.isAppOfArity ``X86Proofs.VM.RankedInv.Below 8 do return [g]
  let (I, c) := (ty.getArg! 3, ty.getArg! 5)
  let l ← whnfR (ty.getArg! 7)
  unless l.isAppOfArity ``Location.mk 7 do return [g]
  let p ← solveParams S I (l.getArg! 4) c (l.getArg! 5) (l.getArg! 6) hint?
  let ps ← Term.exprToSyntax p
  let gs ← runOn g (evalTactic (← `(tactic| refine ⟨?_, rfl, ⟨$ps, ?_, ?_⟩, ?_⟩)))
  match gs with
  | [gl, ga, gr, gf] =>
    let mut left := []
    unless ← tryClose gl (evalTactic (← `(tactic|
        first | decide | (simp only [refine_layout]; decide)))) do
      left := left ++ [gl]
    left := left ++ (← closeAtomsFrame S ga gf)
    return left ++ (← closeRank S gr)
  | gs => return gs

/-- Close a return `I.Done code c o`: its tag (`retAddr`), the done atoms and the frame, as a
layout's return's (`closeRet`). -/
def closeDone (S : Shared) (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let gs ← runOn g (evalTactic (← `(tactic| refine ⟨?_, ?_, ?_⟩)))
  match gs with
  | [gt, ga, gf] =>
    let mut left := []
    for g' in (← simpShallow S.layout gt).toList do
      left := left ++ (← closeAtom S g')
    return left ++ (← closeAtomsFrame S ga gf)
  | gs => return gs

/-- What a callee's return leaves (`closeFramedCall`'s, through `RankedInv.calls_framed`): the
continuation a label below the rank (`closeBelow`), or the guard's acceptance, in the normal form. -/
def closeResume (S : Shared) (hint? : Option Term) (g : MVarId) : TacticM (List MVarId) :=
    g.withContext do
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  if ty.isAppOf ``X86Proofs.VM.RankedInv.Below then return ← closeBelow S hint? g
  match ← normGoal S g with
  | some g' => return [g']
  | none => return []

/-- Close a call `I.Calls img c r g args m k guard` through a frame contract of `g` in context,
`Satisfies img g (FrameInfo.withFrame mg img.code core)` (`closeFramedCall` with
`RankedInv.calls_framed`); left if there is none. -/
def closeRankedCalls (S : Shared) (hint? : Option Term) (g : MVarId) : TacticM (List MVarId) :=
    g.withContext do
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  unless ty.isAppOf ``X86Proofs.VM.RankedInv.Calls do return [g]
  let some callee ← strValue? (argFromEnd ty 4) | return [g]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let dty ← instantiateMVars d.type
    unless dty.isAppOf ``X86Proofs.VM.Satisfies do continue
    let some name ← strValue? (argFromEnd dty 1) | continue
    unless name == callee do continue
    let some (mg, core) ← framedSpec? (argFromEnd dty 0) | continue
    let s ← saveState
    let left ← closeFramedCall S g d.toExpr mg core
      (some (``X86Proofs.VM.RankedInv.calls_framed, closeResume S hint?))
    unless left == [g] do return left
    s.restore
  return [g]

/-- Close a block's transfer where the run stops, `I.Next img c r t`: a return
(`RankedInv.next_returned`, `closeDone`), a call by name (`RankedInv.next_call`, its continuation
block by `rfl`, `closeRankedCalls`); any other is left. -/
def closeNext (S : Shared) (hint? : Option Term) (g : MVarId) : TacticM (List MVarId) :=
    g.withContext do
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  let t ← whnfR ty.appArg!
  if t.isAppOf ``Transfer.returned then
    match ← observing? (applyLemma g ``X86Proofs.VM.RankedInv.next_returned) with
    | some [h] => return ← closeDone S h
    | _ => return [g]
  if t.isAppOf ``Transfer.call then
    match ← observing? (applyLemma g ``X86Proofs.VM.RankedInv.next_call) with
    | some [hk, h] =>
      unless ← tryClose hk (evalTactic (← `(tactic| rfl))) do return [g]
      return ← closeRankedCalls S hint? h
    | _ => return [g]
  return [g]

/-- Close an exit the run reached (step 3): a label (`I.Exit img c r l`, `RankedInv.exit_below`,
`closeBelow`), or a transfer (`I.Next img c r t`, `closeNext`). -/
def closeExit (S : Shared) (hint? : Option Term) (g : MVarId) : TacticM (List MVarId) :=
    g.withContext do
  g.headBetaType
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  if ty.isAppOf ``X86Proofs.VM.RankedInv.Exit then
    match ← observing? (applyLemma g ``X86Proofs.VM.RankedInv.exit_below) with
    | some [h] => return ← closeBelow S hint? h
    | _ => return [g]
  if ty.isAppOf ``X86Proofs.VM.RankedInv.Next then return ← closeNext S hint? g
  return [g]

/-- What an exit is, for the trace: a label, a call, a return. -/
def exitKind (g : MVarId) : MetaM MessageData := g.withContext do
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  if ty.isAppOf ``X86Proofs.VM.RankedInv.Exit then
    match ← blockOf? ty.appArg! with
    | some b => return m!"label {b}"
    | none => return m!"a label"
  let t ← whnfR ty.appArg!
  if t.isAppOf ``Transfer.returned then return m!"the return"
  if t.isAppOf ``Transfer.call then return m!"a call"
  return m!"an exit"

end X86Proofs.VM.Tactic

/-- `x86_ranked [lemmas]? (params := t)?` on a ranked invariant's label `I.LabelVC img b`, `b` a
literal: the label's atoms unpacked, the function run a block at a time to the next labels, calls
and returns, and each closed (the module doc, `VM/Refine/XRanked.lean`); `lemmas` are added to the
normal form, as `x86_refine`'s. `t` gives the parameters of a label the run reaches that its atoms
do not give (a ghost value). What it cannot close is left, the rank's decrease tagged `rank`.
`set_option trace.x86_refine true` traces each step. -/
syntax "x86_ranked" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (" (" &"params" " := " term ")")? :
  tactic

open Lean Elab Tactic Meta X86Proofs.VM.Tactic in
open X86Proofs.Refine.Tactic (traced) in
elab_rules : tactic
  | `(tactic| x86_ranked $[[$ls,*]]? $[(params := $ps)]?) => do
    let ty ← withMainContext do return (← instantiateMVars (← getMainTarget)).consumeMData
    unless ty.isAppOfArity ``X86Proofs.VM.RankedInv.LabelVC 6 do
      throwError "x86_ranked: not a ranked invariant's label `RankedInv.LabelVC img b`\
        {indentExpr ty}"
    let (I, b) := (ty.getArg! rankedIdx, ty.getArg! 5)
    let some bv ← withMainContext (natValue? b)
      | throwError "x86_ranked: the label is not a numeral{indentExpr b}"
    let some labels ← withMainContext (rankedLabels? I)
      | throwError "x86_ranked: the invariant's labels are not a literal list of numerals"
    unless labels.contains bv do
      throwError "x86_ranked: block {bv} is not a label of the invariant (its `labels`: \
        {labels.toList})"
    let ls := ls.map (·.getElems) |>.getD #[]
    let P ← Progress.new m!"{bv}" (ranked := true)
    withProgress P <| traced (fun _ => return m!"x86_ranked at label {bv}") do
      P.set m!"unpacking the label's atoms"
      traced (fun _ => return m!"unpacking the atoms") rankedIntro
      if (← getGoals).isEmpty then return
      let S ← sharedNew ls
      let R ← Run.new S P labels
      let R := { R with step? := some ``X86Proofs.VM.RankedInv.ahead_of_step }
      let mut left := []
      for g in ← getGoals do
        let leaves ← traced (fun r => return m!"the run of the function: " ++ match r with
            | .ok l => m!"{l.targets.length} exits, {l.left.length} goals left"
            | .error _ => m!"failed")
          (runLiftedGoal R g)
        for t in leaves.targets do
          P.set m!"closing an exit of the run (a label's atoms and rank, a call, a return)"
          let kind ← exitKind t
          let gs ← traced (fun r => return m!"{kind}: " ++ match r with
              | .ok [] => m!"closed"
              | .ok gs => m!"{gs.length} goals left"
              | .error _ => m!"failed")
            (closeExit S ps t)
          left := left ++ gs
        left := left ++ leaves.left
      setGoals left
