import Lean

/-!
# Simp set for memory normalization

Registered here because a simp attribute cannot be used in the file that registers it.

- `store_norm`: what `x86_refine`'s normal form (`refine_norm`, `Refine/Tactic.lean`) rewrites
  with to read memory after a sequence of `memStore`s: a load of the stored value, or of bytes apart
  from a store (`Refine/Lemma/Store.lean`).
-/

register_simp_attr store_norm
