import X86Proofs.Refine.Lemma.Rotate
import X86Proofs.Refine.Lemma.Norm

/-!
# Lemmas for proof terms built natively

The lemmas the native tactic `bv_align` applies. A term built
outside Lean has no elaborator: so every argument here is explicit, no universe is a parameter
(the values are in `Type`), and every side condition is a `Bool` equation `b = true`, proved by
`Eq.refl true`, which the kernel checks by evaluating `b`.
-/

namespace X86Proofs.Refine.Native

theorem refl (α : Type) (a : α) : a = a := rfl

theorem symm (α : Type) (a b : α) (h : a = b) : b = a := h.symm

theorem trans (α : Type) (a b c : α) (h₁ : a = b) (h₂ : b = c) : a = c := h₁.trans h₂

theorem cong (α β : Type) (f : α → β) (a b : α) (h : a = b) : f a = f b := h ▸ rfl

/-! An operation's last two operands, or the first of them: with `f` the operation applied to what
comes before them, the statement is of the operation's own terms (no `fun`, which the kernel would
reduce at each use). -/

theorem cong₂ (α β γ : Type) (f : α → β → γ) (a a' : α) (b b' : β) (ha : a = a') (hb : b = b') :
    f a b = f a' b' := ha ▸ hb ▸ rfl

theorem congLeft (α β γ : Type) (f : α → β → γ) (a a' : α) (b : β) (ha : a = a') :
    f a b = f a' b := ha ▸ rfl

theorem xor_comm (w : Nat) (x y : BitVec w) : x ^^^ y = y ^^^ x := BitVec.xor_comm x y
theorem and_comm (w : Nat) (x y : BitVec w) : x &&& y = y &&& x := BitVec.and_comm x y
theorem or_comm (w : Nat) (x y : BitVec w) : x ||| y = y ||| x := BitVec.or_comm x y
theorem add_comm (w : Nat) (x y : BitVec w) : x + y = y + x := BitVec.add_comm x y
theorem mul_comm (w : Nat) (x y : BitVec w) : x * y = y * x := BitVec.mul_comm x y

theorem mul_one (w : Nat) (x k : BitVec w) (h : (k == 1#w) = true) : x * k = x := by
  rw [eq_of_beq h, BitVec.mul_one]
theorem one_mul (w : Nat) (x k : BitVec w) (h : (k == 1#w) = true) : k * x = x := by
  rw [eq_of_beq h, BitVec.one_mul]
theorem add_zero (w : Nat) (x k : BitVec w) (h : (k == 0#w) = true) : x + k = x := by
  rw [eq_of_beq h, BitVec.add_zero]
theorem zero_add (w : Nat) (x k : BitVec w) (h : (k == 0#w) = true) : k + x = x := by
  rw [eq_of_beq h, BitVec.zero_add]
theorem xor_zero (w : Nat) (x k : BitVec w) (h : (k == 0#w) = true) : x ^^^ k = x := by
  rw [eq_of_beq h, BitVec.xor_zero]
theorem zero_xor (w : Nat) (x k : BitVec w) (h : (k == 0#w) = true) : k ^^^ x = x := by
  rw [eq_of_beq h, BitVec.zero_xor]
theorem or_zero (w : Nat) (x k : BitVec w) (h : (k == 0#w) = true) : x ||| k = x := by
  rw [eq_of_beq h, BitVec.or_zero]
theorem zero_or (w : Nat) (x k : BitVec w) (h : (k == 0#w) = true) : k ||| x = x := by
  rw [eq_of_beq h, BitVec.zero_or]
theorem sub_zero (w : Nat) (x k : BitVec w) (h : (k == 0#w) = true) : x - k = x := by
  rw [eq_of_beq h, BitVec.sub_zero]

theorem rotl_rotr (w k j : Nat) (x : BitVec w)
    (h : (decide (0 < k) && decide (k < w) && (k + j == w)) = true) :
    x.rotateLeft k = x.rotateRight j := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h0, hk⟩, hj⟩ := h
  have : j = w - k := by omega
  subst this
  exact rotateLeft_eq_rotateRight x k h0 hk

theorem rotr_rotl (w k j : Nat) (x : BitVec w)
    (h : (decide (0 < k) && decide (k < w) && (k + j == w)) = true) :
    x.rotateRight k = x.rotateLeft j := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h0, hk⟩, hj⟩ := h
  have : j = w - k := by omega
  subst this
  exact rotateRight_eq_rotateLeft x k h0 hk

/-! ### The normal form's rules on widths (`bv_norm`)

`refine_norm`'s lemmas that a UIR's values on 64-bit carriers take most of the normal form's time
with (`BitVec.setWidth_eq`, `BitVec.setWidth_setWidth_of_le`, the `setWidth` of an operation as
the operation of the `setWidth`s, `extractLsb'_zero_eq_setWidth`), each with its side condition a
`Bool` equation. The right sides are read off these statements, so they are the terms `simp`
writes. -/

theorem setWidth_eq (n : Nat) (x : BitVec n) : x.setWidth n = x := BitVec.setWidth_eq x

theorem setWidth_setWidth (w l k : Nat) (x : BitVec w) (h : decide (k ≤ l) = true) :
    (x.setWidth l).setWidth k = x.setWidth k :=
  BitVec.setWidth_setWidth_of_le x (of_decide_eq_true h)

theorem setWidth_add (w k : Nat) (x y : BitVec w) (h : decide (k ≤ w) = true) :
    (x + y).setWidth k = x.setWidth k + y.setWidth k :=
  BitVec.setWidth_add x y (of_decide_eq_true h)

theorem setWidth_mul (w k : Nat) (x y : BitVec w) (h : decide (k ≤ w) = true) :
    (x * y).setWidth k = x.setWidth k * y.setWidth k :=
  BitVec.setWidth_mul x y (of_decide_eq_true h)

theorem setWidth_sub (w k : Nat) (x y : BitVec w) (h : decide (k ≤ w) = true) :
    (x - y).setWidth k = x.setWidth k - y.setWidth k :=
  X86Proofs.Refine.setWidth_sub x y (of_decide_eq_true h)

theorem setWidth_and (w k : Nat) (x y : BitVec w) (h : decide (k ≤ w) = true) :
    (x &&& y).setWidth k = x.setWidth k &&& y.setWidth k :=
  X86Proofs.Refine.setWidth_and_of_le x y (of_decide_eq_true h)

theorem setWidth_or (w k : Nat) (x y : BitVec w) (h : decide (k ≤ w) = true) :
    (x ||| y).setWidth k = x.setWidth k ||| y.setWidth k :=
  X86Proofs.Refine.setWidth_or_of_le x y (of_decide_eq_true h)

theorem setWidth_xor (w k : Nat) (x y : BitVec w) (h : decide (k ≤ w) = true) :
    (x ^^^ y).setWidth k = x.setWidth k ^^^ y.setWidth k :=
  X86Proofs.Refine.setWidth_xor_of_le x y (of_decide_eq_true h)

theorem setWidth_not (w k : Nat) (x : BitVec w) (h : decide (k ≤ w) = true) :
    (~~~x).setWidth k = ~~~x.setWidth k :=
  BitVec.setWidth_not (of_decide_eq_true h)

theorem setWidth_neg (w k : Nat) (x : BitVec w) (h : decide (k ≤ w) = true) :
    (-x).setWidth k = -x.setWidth k :=
  BitVec.setWidth_neg_of_le (of_decide_eq_true h)

theorem setWidth_shiftLeft (w k : Nat) (x : BitVec w) (y : Nat) (h : decide (k ≤ w) = true) :
    (x <<< y).setWidth k = x.setWidth k <<< y :=
  BitVec.setWidth_shiftLeft_of_le (of_decide_eq_true h)

theorem extractLsb'_zero (w n : Nat) (x : BitVec w) : x.extractLsb' 0 n = x.setWidth n :=
  X86Proofs.Refine.extractLsb'_zero_eq_setWidth x n

end X86Proofs.Refine.Native
