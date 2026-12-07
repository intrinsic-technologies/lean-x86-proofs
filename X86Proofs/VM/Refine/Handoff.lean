import X86Proofs.VM.Refine.Tactic
import X86Proofs.VM.Refine.Until

/-!
# `x86_handoff`: one location, from one layout's relation to another's

A function proved in pieces (`Layout.exec_until`, `VM/Refine/Until.lean`) has a layout per piece,
and where one piece ends and the next begins the same machine location is related by both: by the
first piece's layout at its last label, by the next one's at its first. `x86_handoff h` proves the
second relation from the first, with no block run:

```lean
h : L₁.Rel code c₁ u₁ l  ⊢  L₂.Rel code c₂ u₂ l      (or ⊢ Ahead F code (L₂.Rel code c₂ u₂) l)
```

1. **The same layout and UIR location, another context** (`L₂ = L₁`, `u₂ = u₁`): by
   `Layout.Rel.rebase`, the atoms the same by `rfl` (a frame's do not read the activation's memory
   at entry, `FrameInfo.atomsAt_original`), the frame as a target's.
2. **Else `h` unpacked** as `x86_refine` unpacks a relation (`VM/Refine/Tactic.lean`, step 1): the
   location split (its block a numeral, its registers variables `a0`, `a1`, …), the context split
   into the frame's activation `fr` and the core's `c` (a context with frames), the parameters into
   their fields, each equated with the UIR's value it makes (`hargs`, element by element) and
   substituted, each atom a hypothesis `atomN` (`introAtoms`), a register atom substituted
   (`substRegs`), and the frame `hframe`.
3. **`L₂`'s relation closed** as a jump's target (`closeRel`): its parameters by matching the UIR's
   values (or `(params := s₂)`, for parameters the UIR's values do not give, a ghost's), its label
   and block by `rfl`, each atom in the normal form (`closeAtom`: from the hypotheses, a region
   through them, a fact by `refine_arith`), its frame from `hframe` (`frameProof?`: the same store,
   a larger set of regions, or a write frame of the user's from the memory at entry to `h`'s).

A context rebased at the location's memory (`Activation.rebase`, `{fr with original := m}`) is
read in the normal form: `Activation.rebase` is unfolded there (`refine_layout`), its fields
`fr`'s, its memory at entry `m`. What it cannot close is left as the goal of the atom or the frame.
-/

namespace X86Proofs.VM

attribute [refine_layout] Activation.rebase

end X86Proofs.VM

namespace X86Proofs.VM.Tactic

open Lean Meta Elab Tactic
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.Refine
open X86Proofs.Refine.Tactic (Shared SimpArgs runOn tryClose splitValue introAtoms substRegs
  registerNames closeAtomsFrame closeFrame normGoal closeValue)

/-- The parts of `h : L.Rel code c u l`: the layout, the context, the UIR location and the
location. -/
def relParts? (ty : Expr) : Option (Expr × Expr × Expr × Expr) :=
  let ty := ty.consumeMData
  if ty.isAppOf ``X86Proofs.VM.Layout.Rel then
    some (argFromEnd ty 4, argFromEnd ty 2, argFromEnd ty 1, argFromEnd ty 0)
  else none

/-- Each write frame of the context (`RamWriteFrame o m regions`, the user's) in the normal form's
reading of the layouts and the activations (`refine_layout`: `fr.region` unfolded, a rebased
activation's fields its own), as a copy, so that a frame goal finds it (`frameProof?`). -/
def normFrames (S : Shared) : TacticM Unit := withMainContext do
  let mut hyps : Array Hypothesis := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``RamWriteFrame 3 do continue
    let (r, _) ← Simp.main ty S.layout.1 (methods := Simp.mkDefaultMethodsCore S.layout.2)
    if r.expr == ty then continue
    let value ← match r.proof? with
      | some h => mkEqMP h d.toExpr
      | none => mkExpectedTypeHint d.toExpr r.expr
    hyps := hyps.push { userName := ← mkFreshUserName `hframe, type := r.expr, value }
  if hyps.isEmpty then return
  let (_, g) ← (← getMainGoal).assertHypotheses hyps
  replaceMainGoal [g]

/-- **The same layout and UIR location** (step 1): the goal `L.Rel code c' u l` from
`h : L.Rel code c u l` by `Layout.Rel.rebase`, the atoms by `rfl`, the frame from `h`'s (`hframe`)
as a target's. `none` (the state restored) if that does not close it. -/
def handoffRebase? (S : Shared) (g : MVarId) (h : LocalDecl) : TacticM (Option Unit) := do
  let s ← saveState
  try
    let hI ← Term.exprToSyntax h.toExpr
    let hf := mkIdent `hframe
    let gs ← runOn g (evalTactic (← `(tactic| (
      have $hf:ident := ($hI).frame
      try simp only [refine_layout] at $hf:ident
      refine X86Proofs.VM.Layout.Rel.rebase $hI (fun _ => rfl) ?_))))
    let [gf] := gs | s.restore; return none
    let left ← closeFrame S gf
    if left.isEmpty then return some ()
    s.restore
    return none
  catch _ =>
    s.restore
    return none

/-- Equate two literal vectors `h : X = Y` element by element (`congrArg`), each equation of a
local variable substituted (the right side's, a parameter's field, first), any other recorded for
the normal form (`registerNames`); `h` cleared. -/
def splitVectorEq (hName : Name) : TacticM Unit := withMainContext do
  let some h := (← getLCtx).findFromUserName? hName | return
  let some (ty, x, y) := (← instantiateMVars h.type).eq? | return
  let some xs ← Eval.vectorElements? x | return
  let some ys ← Eval.vectorElements? y | return
  unless xs.size == ys.size do return
  let hI := mkIdent hName
  let tyS ← Term.exprToSyntax ty
  let mut names := #[]
  for i in [0:xs.size] do
    if xs[i]! == ys[i]! then continue
    let n ← mkFreshUserName `harg
    let (xS, yS) := (← Term.exprToSyntax xs[i]!, ← Term.exprToSyntax ys[i]!)
    let iS := Syntax.mkNumLit (toString i)
    evalTactic (← `(tactic| have $(mkIdent n):ident : $xS = $yS :=
      congrArg (fun (v : $tyS) => v[$iS]'(by decide)) $hI:ident))
    names := names.push n
  evalTactic (← `(tactic| clear $hI:ident))
  let mut kept := #[]
  for n in names do
    let done ← withMainContext do
      let some d := (← getLCtx).findFromUserName? n | return true
      let some (_, a, b) := (← instantiateMVars d.type).eq? | return false
      for (v, symm) in [(b, true), (a, false)] do
        if v.isFVar then
          if let some (_, g) ← substCore? (← getMainGoal) d.fvarId (symm := symm) then
            replaceMainGoal [g]
            return true
      return false
    unless done do kept := kept.push n
  withMainContext (registerNames .rewrite kept)

/-- An equation `hName` of a UIR store: cleared when its sides are the same, a local variable
substituted, else recorded for the normal form. -/
def storeEq (hName : Name) : TacticM Unit := withMainContext do
  let some h := (← getLCtx).findFromUserName? hName | return
  let some (_, a, b) := (← instantiateMVars h.type).eq? | return
  if ← isDefEq a b then
    replaceMainGoal [← (← getMainGoal).clear h.fvarId]
    return
  for (v, symm) in [(b, true), (a, false)] do
    if v.isFVar then
      if let some (_, g) ← substCore? (← getMainGoal) h.fvarId (symm := symm) then
        replaceMainGoal [g]
        return
  registerNames .rewrite #[hName]

/-- **`h` unpacked** (step 2): the location split, its block's equation substituted, the context
split if it is a variable pair, the parameters split and equated with the UIR's values, the atoms
and the frame introduced. -/
def handoffIntro (hName : Name) : TacticM Unit := do
  -- the location, its block a numeral
  withMainContext do
    let h ← getLocalDeclFromUserName hName
    let some (_, c, _, l) := relParts? (← instantiateMVars h.type) | return
    let split (x : Expr) (names : List Name) : TacticM Unit := do
      let #[sub] ← (← getMainGoal).cases x.fvarId! #[{ varNames := names }]
        | throwError "x86_handoff: cannot split{indentExpr x}"
      replaceMainGoal [sub.mvarId]
    if l.isFVar then split l [`llabel, `largs, `mem]
    if c.isFVar && isActivation (← whnfD (← inferType c)) &&
        (← whnfD (← inferType c)).isAppOf ``Prod then
      split c [`fr, `c]
  let hI := mkIdent hName
  let (pI, hargsI, hstoreI, hatomsI, hframeI) := (mkIdent `p, mkIdent `hargs, mkIdent `hstore,
    mkIdent `hatoms, mkIdent `hframe)
  evalTactic (← `(tactic| (
    obtain ⟨hlabel, hblock, ⟨$pI:ident, $hargsI:ident, $hstoreI:ident, $hatomsI:ident⟩,
      $hframeI:ident⟩ := $hI:ident
    clear hblock
    try dsimp only at hlabel $hargsI:ident $hstoreI:ident $hatomsI:ident $hframeI:ident
    try simp only [refine_layout, Option.some.injEq, reduceCtorEq] at hlabel
    try subst hlabel
    try dsimp only)))
  if (← getGoals).isEmpty then return
  -- the parameters, equated with the UIR's values
  splitValue `p
  evalTactic (← `(tactic| try simp only [refine_layout] at $hargsI:ident $hstoreI:ident))
  splitVectorEq `hargs
  storeEq `hstore
  -- the registers as variables, the atoms and the frame
  withMainContext do
    let some d := (← getLCtx).findFromUserName? `hatoms | return
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Atom.All 4 && (ty.getArg! 1).isFVar then
      splitArgs (ty.getArg! 1).fvarId!
  evalTactic (← `(tactic| try simp only [refine_layout] at $hatomsI:ident $hframeI:ident))
  withMainContext do
    let some hd := (← getLCtx).findFromUserName? `hatoms | return
    let names ← introAtoms hd.fvarId "atom"
    substRegs "a" names
    withMainContext (registerNames .rewrite names)

/-- Close the relation `g : L.Rel code c u l` with the parameters `params` given: the label and the
block by `rfl`, the UIR's values and store by `rfl` (else in the normal form), the atoms and the
frame as a target's. -/
def closeRelWith (S : Shared) (g : MVarId) (params : Term) : TacticM (List MVarId) := do
  let gs ← runOn g (evalTactic (← `(tactic| refine ⟨rfl, rfl, ⟨$params, ?_, ?_, ?_⟩, ?_⟩)))
  match gs with
  | [ga, gs', gat, gf] =>
    let mut left := []
    for e in [ga, gs'] do
      unless ← tryClose e (evalTactic (← `(tactic| rfl))) do
        match ← normGoal S e with
        | none => pure ()
        | some e' => unless ← closeValue S e' do left := left ++ [e']
    return left ++ (← closeAtomsFrame S gat gf)
  | gs => return gs

end X86Proofs.VM.Tactic

/-- `x86_handoff [lemmas]? h (params := s₂)?`: from `h : L₁.Rel code c₁ u₁ l`, the goal
`L₂.Rel code c₂ u₂ l` (or `Ahead F code (L₂.Rel code c₂ u₂) l`) at the same location, with no block
run: `Layout.Rel.rebase` for the same layout and UIR location, else `h` unpacked and `L₂`'s
parameters (by matching the UIR's values, or `s₂`), atoms and frame closed in the normal form
(`VM/Refine/Handoff.lean`). What it cannot close is left as the atom's or the frame's goal. -/
syntax "x86_handoff" (" [" Lean.Parser.Tactic.simpLemma,* "]")? ppSpace term:max
  (" (" &"params" " := " term ")")? : tactic

open Lean Elab Tactic Meta X86Proofs.VM.Tactic in
open X86Proofs.Refine.Tactic (traced) in
elab_rules : tactic
  | `(tactic| x86_handoff $[[$ls,*]]? $h:term $[(params := $ps)]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    let S ← sharedNew ls
    -- `h` a local hypothesis
    let hName ← withMainContext do
      let e ← instantiateMVars (← Term.elabTerm h none)
      if e.isFVar then return (← e.fvarId!.getDecl).userName
      let n ← mkFreshUserName `h
      let (_, g) ← (← (← getMainGoal).assert n (← inferType e) e).intro1P
      replaceMainGoal [g]
      return n
    -- an `Ahead` to the relation: here
    withMainContext do
      let ty ← instantiateMVars (← getMainTarget)
      if ty.consumeMData.isAppOfArity ``X86Proofs.VM.Ahead 4 then
        match ← X86Proofs.Refine.Tactic.applyLemma (← getMainGoal) ``X86Proofs.VM.Ahead.here with
        | [g] => g.headBetaType; replaceMainGoal [g]
        | _ => throwError "x86_handoff: `Ahead.here` does not apply"
    let (L₂, u₂) ← withMainContext do
      let some (L₂, _, u₂, _) := relParts? (← instantiateMVars (← getMainTarget))
        | throwError "x86_handoff: not a goal `L.Rel code c u l` (or an `Ahead` to one)\
            {indentExpr (← getMainTarget)}"
      return (L₂, u₂)
    let h ← withMainContext do getLocalDeclFromUserName hName
    let some (L₁, _, u₁, _) := relParts? (← instantiateMVars h.type)
      | throwError "x86_handoff: `{hName}` is not `L.Rel code c u l`{indentExpr h.type}"
    normFrames S
    -- step 1: the same layout and UIR location
    if ps.isNone && L₁ == L₂ && (← instantiateMVars u₁) == (← instantiateMVars u₂) then
      let r ← traced (fun r => return m!"x86_handoff: the same layout, by \
          `Layout.Rel.rebase`: " ++ match r with | .ok (some _) => m!"closed" | _ => m!"not closed")
        (handoffRebase? S (← getMainGoal) h)
      if r.isSome then
        replaceMainGoal []
        return
    -- steps 2 and 3
    traced (fun _ => return m!"x86_handoff: `{hName}` unpacked") (handoffIntro hName)
    if (← getGoals).isEmpty then return
    let g ← getMainGoal
    let left ← traced (fun r => return m!"x86_handoff: the relation closed: " ++ match r with
        | .ok gs => m!"{gs.length} goals left"
        | .error _ => m!"failed") do
      match ps with
      | some p => closeRelWith S g p
      | none => closeRel S g
    replaceMainGoal left
