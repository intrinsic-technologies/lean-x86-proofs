import X86Proofs.Arith.Carry

/-!
# Division by a constant, as compilers emit it

A compiler turns `x / d` for a constant `d` into a multiplication by a "magic" number and a shift.
These theorems state when such code computes `x / d`. Their conditions are inequalities between
literals, closed by `decide`.

```lean
open X86Proofs in
example (x : BitVec 64) : (mulResult 0xCCCCCCCCCCCCCCCD x).2 >>> 3 = x / 10 :=
  mulResult_snd_shiftRight _ _ 3 10 (by decide) (by decide) (by decide)
```
-/

namespace X86Proofs

/-- Division by `d` as a multiplication by `m` and a division by `2 ^ (N + s)`: for `x < 2 ^ N`,
if `2 ^ (N + s) ≤ m * d ≤ 2 ^ (N + s) + 2 ^ s`, then `x * m / 2 ^ (N + s) = x / d`. -/
theorem div_eq_mul_div_pow {N s d m x : Nat} (hx : x < 2 ^ N)
    (h₁ : 2 ^ (N + s) ≤ m * d) (h₂ : m * d ≤ 2 ^ (N + s) + 2 ^ s) :
    x * m / 2 ^ (N + s) = x / d := by
  have hk : 0 < 2 ^ (N + s) := Nat.two_pow_pos _
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · rw [Nat.mul_zero] at h₁; omega
    · exact h
  obtain ⟨e, he⟩ : ∃ e, m * d = 2 ^ (N + s) + e := ⟨m * d - 2 ^ (N + s), by omega⟩
  have hes : e ≤ 2 ^ s := by omega
  have hxqr : d * (x / d) + x % d = x := Nat.div_add_mod x d
  have hr : x % d < d := Nat.mod_lt x hd
  generalize x / d = q at hxqr ⊢
  generalize x % d = r at hxqr hr
  subst hxqr
  -- `(d q + r) m = q 2^k + (q e + r m)`, and `q e + r m < 2^k`
  have key : (d * q + r) * m = q * 2 ^ (N + s) + (q * e + r * m) := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm q m, ← Nat.mul_assoc, Nat.mul_comm d m, he,
      Nat.add_mul]
    rw [Nat.mul_comm (2 ^ (N + s)) q, Nat.mul_comm e q, Nat.add_assoc]
  have small : q * e + r * m < 2 ^ (N + s) := by
    have hdm : d * (q * e + r * m) = (d * q + r) * e + r * 2 ^ (N + s) := by
      have a1 : d * (q * e + r * m) = d * q * e + r * (m * d) := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm d (r * m), Nat.mul_assoc r m d]
      have a2 : r * (m * d) = r * 2 ^ (N + s) + r * e := by rw [he, Nat.mul_add]
      have a3 : (d * q + r) * e = d * q * e + r * e := Nat.add_mul _ _ _
      omega
    have h1 : (d * q + r) * e ≤ (2 ^ N - 1) * 2 ^ s := Nat.mul_le_mul (by omega) hes
    have h2 : (2 ^ N - 1) * 2 ^ s < 2 ^ (N + s) := by
      rw [Nat.pow_add, Nat.sub_mul, Nat.one_mul]
      have : 0 < 2 ^ s := Nat.two_pow_pos _
      have : 2 ^ s ≤ 2 ^ N * 2 ^ s := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
      omega
    have h3 : r * 2 ^ (N + s) ≤ (d - 1) * 2 ^ (N + s) := Nat.mul_le_mul_right _ (by omega)
    have h4 : d * (q * e + r * m) < d * 2 ^ (N + s) := by
      rw [hdm]
      have : (d - 1) * 2 ^ (N + s) + 2 ^ (N + s) = d * 2 ^ (N + s) := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    exact Nat.lt_of_mul_lt_mul_left h4
  rw [key, Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt small, Nat.zero_add]

/-- The quotient with a magic number one bit wider than the word, `2 ^ N + m`: with `t` the high
word of `x * m`, `(t + (x - t) / 2) / 2 ^ (s - 1)` is `x / d`, for `1 ≤ s` and
`2 ^ (N + s) ≤ (2 ^ N + m) * d ≤ 2 ^ (N + s) + 2 ^ s`. -/
theorem div_eq_add_fixup {N s d m x : Nat} (hx : x < 2 ^ N) (hm : m < 2 ^ N) (hs : 1 ≤ s)
    (h₁ : 2 ^ (N + s) ≤ (2 ^ N + m) * d) (h₂ : (2 ^ N + m) * d ≤ 2 ^ (N + s) + 2 ^ s) :
    (x * m / 2 ^ N + (x - x * m / 2 ^ N) / 2) / 2 ^ (s - 1) = x / d := by
  have hN : 0 < 2 ^ N := Nat.two_pow_pos _
  have ht : x * m / 2 ^ N ≤ x :=
    Nat.div_le_of_le_mul (Nat.le_trans (Nat.mul_le_mul_left x (Nat.le_of_lt hm))
      (Nat.le_of_eq (Nat.mul_comm _ _)))
  generalize ht' : x * m / 2 ^ N = t at ht
  -- `t + (x - t) / 2 = (x + t) / 2`, and `x + t = x * (2 ^ N + m) / 2 ^ N`
  have half : t + (x - t) / 2 = (x + t) / 2 := by omega
  have wide : (x + t) = x * (2 ^ N + m) / 2 ^ N := by
    rw [Nat.mul_add, Nat.mul_comm x (2 ^ N), Nat.add_comm (2 ^ N * x) (x * m),
      Nat.add_mul_div_left _ _ hN, ht', Nat.add_comm]
  have hpow : 2 * 2 ^ (s - 1) = 2 ^ s := by
    rw [← Nat.pow_succ']; congr 1; omega
  rw [half, Nat.div_div_eq_div_mul, hpow, wide, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  exact div_eq_mul_div_pow hx h₁ h₂

variable {n : Nat}

/-- `mul` by a magic number, its high word shifted right by `s`: the quotient of `x` by `d`, if
`2 ^ (n + s) ≤ m * d ≤ 2 ^ (n + s) + 2 ^ s` (literals in a step equation: `decide`). -/
theorem mulResult_snd_shiftRight (m x : BitVec n) (s d : Nat) (hd : d < 2 ^ n)
    (h₁ : 2 ^ (n + s) ≤ m.toNat * d) (h₂ : m.toNat * d ≤ 2 ^ (n + s) + 2 ^ s) :
    (mulResult m x).2 >>> s = x / BitVec.ofNat n d := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, mulResult_snd_toNat, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_comm, BitVec.toNat_udiv, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hd]
  exact div_eq_mul_div_pow x.isLt h₁ h₂

/-- `mulResult_snd_shiftRight` with the factors the other way. -/
theorem mulResult_snd_shiftRight' (x m : BitVec n) (s d : Nat) (hd : d < 2 ^ n)
    (h₁ : 2 ^ (n + s) ≤ m.toNat * d) (h₂ : m.toNat * d ≤ 2 ^ (n + s) + 2 ^ s) :
    (mulResult x m).2 >>> s = x / BitVec.ofNat n d := by
  rw [← mulResult_snd_shiftRight m x s d hd h₁ h₂]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [mulResult_snd_toNat, mulResult_snd_toNat, Nat.mul_comm]

/-- A word widened to at least twice its size, multiplied there by `m < 2 ^ n` and shifted right
by `n`: the high word of `x * m`. -/
theorem mul_setWidth_shiftRight_toNat {w : Nat} (x : BitVec n) (m : BitVec w) (hw : 2 * n ≤ w)
    (hm : m.toNat < 2 ^ n) :
    ((x.setWidth w * m) >>> n).toNat = x.toNat * m.toNat / 2 ^ n := by
  have h2n : 2 ^ n * 2 ^ n ≤ 2 ^ w := by
    rw [← Nat.pow_add, ← Nat.two_mul]; exact Nat.pow_le_pow_right (by decide) hw
  have hx : x.toNat < 2 ^ w :=
    Nat.lt_of_lt_of_le x.isLt (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) h2n)
  have hlt : x.toNat * m.toNat < 2 ^ w := Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' x.isLt hm) h2n
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hlt, Nat.shiftRight_eq_div_pow]

/-- The quotient with a magic number one bit wider than the word, as the code computes it: `t`,
the high word of `x * m` in a register of `w ≥ 2 n` bits, then `(t + (x - t) >>> 1) >>> k`, is
`x / BitVec.ofNat n d` if `2 ^ (n + k + 1) ≤ (2 ^ n + m) * d ≤ 2 ^ (n + k + 1) + 2 ^ (k + 1)`. -/
theorem addFixup_eq_udiv {w : Nat} (x : BitVec n) (m : BitVec w) (k d : Nat) (hw : 2 * n ≤ w)
    (hm : m.toNat < 2 ^ n) (hd : d < 2 ^ n)
    (h₁ : 2 ^ (n + (k + 1)) ≤ (2 ^ n + m.toNat) * d)
    (h₂ : (2 ^ n + m.toNat) * d ≤ 2 ^ (n + (k + 1)) + 2 ^ (k + 1)) :
    (((x.setWidth w * m) >>> n).setWidth n +
        (x - ((x.setWidth w * m) >>> n).setWidth n) >>> 1) >>> k = x / BitVec.ofNat n d := by
  have hx := x.isLt
  have hlt : x.toNat * m.toNat / 2 ^ n ≤ x.toNat :=
    Nat.div_le_of_le_mul (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt hm))
      (Nat.le_of_eq (Nat.mul_comm _ _)))
  have ht : (((x.setWidth w * m) >>> n).setWidth n).toNat = x.toNat * m.toNat / 2 ^ n := by
    rw [BitVec.toNat_setWidth, mul_setWidth_shiftRight_toNat x m hw hm]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hlt hx)
  generalize ((x.setWidth w * m) >>> n).setWidth n = t at ht ⊢
  have hle : t ≤ x := by rw [BitVec.le_def, ht]; exact hlt
  have fix := div_eq_add_fixup (s := k + 1) hx hm (by omega) h₁ h₂
  rw [Nat.add_sub_cancel] at fix
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ushiftRight,
    BitVec.toNat_sub_of_le hle, ht, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd, Nat.pow_one, ← fix]
  congr 1
  apply Nat.mod_eq_of_lt
  omega

end X86Proofs
