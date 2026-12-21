/-!
# Rotates both ways

A rotate right by `r` is a rotate left by `w - r`, for `0 < r < w`. Lifted code rotates left
(`rol`), a UIR may rotate right (SHA-2's `ROTR`), and `alignClose` (`Refine/Tactic.lean`) closes
such a pair by this lemma rather than by the whole-equation closers.
-/

namespace X86Proofs.Refine

theorem rotateRight_eq_rotateLeft {w : Nat} (x : BitVec w) (r : Nat) (h0 : 0 < r) (h : r < w) :
    x.rotateRight r = x.rotateLeft (w - r) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateLeft]
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega : w - r < w),
    show w - (w - r) = r by omega]

theorem rotateLeft_eq_rotateRight {w : Nat} (x : BitVec w) (r : Nat) (h0 : 0 < r) (h : r < w) :
    x.rotateLeft r = x.rotateRight (w - r) := by
  rw [rotateRight_eq_rotateLeft x (w - r) (by omega) (by omega), show w - (w - r) = r by omega]

end X86Proofs.Refine
