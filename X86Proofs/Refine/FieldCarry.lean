import X86Proofs.Refine.Regions

/-!
# `field_carry`: a field across stores and write frames

`x86_refine` and `x86_block` carry a `.field F` atom (`Refine/Field.lean`) through a block's stores
and a call's write frame (`Refine/Tactic.lean`'s `fieldOn`): a store whose bytes miss each of the
field's read regions (`RangeApart`), a frame whose regions each lies outside (`Outside`). This
module adds two things on top of them:

- **`regions` as their closer.** A frame's regions are a contract's (`Activation.region`, a core's
  footprint), definitions that the tactics' arithmetic does not unfold. `refine_regions`, the
  extension point `fieldOn` tries after the arithmetic, runs `regions` (`Refine/Regions.lean`),
  which unfolds them and decides one region at a time. `x86_block` imports this module.
- **`field_carry [lemmas]`**, the same carrying as a tactic of its own, for a proof that composes a
  call by hand: a goal `F.holds m` (or an atom's, `(Atom.field F).Holds code args m`) from a
  hypothesis `F.holds m₀` on an earlier memory, through the stores of `m` and the frames in context
  (a callee's `FrameInfo.Returned.written`, as a hypothesis), in the normal form if it does not hold
  as the goal is written. It fails naming the field and the memory.
-/

macro_rules
  | `(tactic| refine_regions [$ls,*]) => `(tactic| regions [$ls,*])

namespace X86Proofs.Refine

open Lean Meta Elab Tactic

/-- `field_carry [lemmas]`: close `F.holds m` (or `(Atom.field F).Holds code args m`, of an
`Atom.bytes` too) from a hypothesis `F.holds m₀`, through the stores of `m` whose bytes miss the
field's read regions and the write frames in context (`RamWriteFrame o m' regions`) whose regions
they lie outside: `x86_refine`'s carrying of a `.field` atom (`Tactic.fieldOn`), `lemmas` as its
arithmetic's. -/
syntax (name := fieldCarry) "field_carry" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| field_carry $[[$ls,*]]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    let S ← Tactic.Shared.new ls
    let g ← getMainGoal
    -- an atom's goal, read as its field's
    let g ← g.withContext do
      if (← instantiateMVars (← g.getType)).consumeMData.isAppOf ``Atom.Holds then
        Tactic.simpShallow S.layout g
      else pure (some g)
    let some g := g | replaceMainGoal []
    let field? (g : MVarId) : TacticM (Option Expr) := g.withContext do
      let ty := (← instantiateMVars (← g.getType)).consumeMData
      unless ty.isAppOfArity ``Field.holds 2 do return none
      Tactic.fieldOn S (ty.getArg! 0) (ty.getArg! 1)
    let ty := (← instantiateMVars (← g.getType)).consumeMData
    unless ty.isAppOfArity ``Field.holds 2 do
      throwError "field_carry: not a field's goal `F.holds m`{indentExpr ty}"
    if let some p ← field? g then
      g.assign p
      replaceMainGoal []
      return
    -- in the normal form: the stores' addresses read
    let some g' ← Tactic.normGoal S g | replaceMainGoal []
    if let some p ← field? g' then
      g'.assign p
      replaceMainGoal []
      return
    throwError "field_carry: no hypothesis on an earlier memory carries the field{indentExpr
      (ty.getArg! 0)}\nto{indentExpr (ty.getArg! 1)}\nthrough stores that miss its read regions \
      and frames they lie outside"

end X86Proofs.Refine
