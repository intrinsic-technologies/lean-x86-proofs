import Lean

/-!
# Simp set for `refine_arith`'s arithmetic

Registered here because a simp attribute cannot be used in the file that registers it.

- `refine_arith_simp`: lemmas and simprocs that turn what `omega` cannot read into what it can, for
  `refine_arith` (`Refine/Tactic.lean`) to apply before `omega`: bit masks as remainders and
  quotients (`Refine/Lemma/Masks.lean`). A simp attribute of its own, not core's `bitvec_to_nat`
  (which `bv_omega` and `refine_arith` read), because `bitvec_to_nat` has no simprocs and a mask is
  a literal a lemma cannot match.
-/

register_simp_attr refine_arith_simp
