import Lean

/-!
# Simp sets for `x86_refine`

Registered here because a simp attribute cannot be used in the file that registers it.

- `refine_layout`: what reads a layout (`VM/Refine/Layout.lean`): the simprocs that read one field
  of a layout constant at a literal label (`Refine/Tactic.lean`), the meaning of each atom, and the
  helper definitions a layout writes its atoms with, which a downstream layout tags
  (`attribute [refine_layout] stackAt`).
- `refine_norm`: the normal form `x86_refine` compares the two levels' values in, beyond the step
  equations' (`Lift/Eval.lean`): a comparison's flags as the comparison
  (`(cmpSpec x y).CF` as `x.toNat < y.toNat`), Boolean conditions as propositions.
-/

register_simp_attr refine_layout
register_simp_attr refine_norm
