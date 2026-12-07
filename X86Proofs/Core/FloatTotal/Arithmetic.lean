import X86Proofs.Core.FloatTotal.Rounding

/-!
Finite binary addition, multiplication and division reduce to `BinaryFloat_Round`.
For division the exact significand of a nonzero divisor still fits in the word passed to rounding.
-/

namespace X86Proofs.FloatTotal

open X86 X86.Machine X86.Helpers X86.Runtime
open scoped X86.Runtime.Syntax

def exponentBits (E N : Int) {n : Nat} (x : BitVec n) : Bits E :=
  x.extractLsb' (N - E - 1).toNat E.toNat

def fractionBits (E N : Int) {n : Nat} (x : BitVec n) : Bits (N - E - 1) :=
  x.extractLsb' 0 (N - E - 1).toNat

def significand (E N : Int) {n : Nat} (x : BitVec n) : Int :=
  Unsigned (fractionBits E N x) +
    (if Unsigned (exponentBits E N x) == 0 then 0 else ((2 ^ (N - E - 1).toNat : Nat) : Int))

def finite (E N : Int) {n : Nat} (x : BitVec n) : Prop :=
  Unsigned (exponentBits E N x) ≠ ((2 ^ E.toNat : Nat) : Int) - 1

private theorem finite_assert (hx : finite E N x) (hy : finite E N y) :
    ((Unsigned (exponentBits E N x) != ((2 ^ E.toNat : Nat) : Int) - 1) and
     (Unsigned (exponentBits E N y) != ((2 ^ E.toNat : Nat) : Int) - 1)) = true := by
  change (_ && _) = true
  simpa [finite] using And.intro hx hy

private theorem significand_lt (x : BitVec n) :
    significand E N x < ((2 ^ ((N - E - 1).toNat + 1) : Nat) : Int) := by
  have h := (fractionBits E N x).isLt
  simp only [significand, unsigned_eq]
  rw [Nat.pow_succ]
  split <;> omega

private theorem significand_nonneg (x : BitVec n) : 0 ≤ significand E N x := by
  simp only [significand, unsigned_eq]
  split <;> omega

private theorem fields_zero {w f e : Nat} (x : BitVec w) (hw : w = f + e)
    (hl : x.extractLsb' 0 f = 0) (hh : x.extractLsb' f e = 0) : x = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < f
  · have he := congrArg (fun a => BitVec.getLsbD a i) hl
    simpa [BitVec.getLsbD_extractLsb', h] using he
  · have he := congrArg (fun a => BitVec.getLsbD a (i - f)) hh
    simpa [BitVec.getLsbD_extractLsb', show i - f < e by omega, show f + (i - f) = i by omega] using he

theorem significand_ne_zero (hf : Format E N) (x : Bits (N - 1)) (hx : x ≠ 0) :
    significand E N x ≠ 0 := by
  have hpos := Nat.two_pow_pos (N - E - 1).toNat
  simp only [significand, beq_iff_eq]
  split <;> rename_i he
  · intro h
    have hz : fractionBits E N x = 0 := BitVec.toNat_inj.mp (by simpa [unsigned_eq] using h)
    have hez : exponentBits E N x = 0 := BitVec.toNat_inj.mp (by simpa [unsigned_eq] using he)
    apply hx
    exact fields_zero x (f := (N - E - 1).toNat) (e := E.toNat) (by cases hf <;> decide) hz hez
  · simp only [unsigned_eq]
    omega

theorem nonzero_word (hf : Format E N) (x : BitVec n) (hx : significand E N x ≠ 0) :
    BitVec.ofInt (N - E - 1 + 1).toNat (significand E N x) ≠ 0 := by
  have hp := significand_nonneg (E := E) (N := N) x
  have hl := significand_lt (E := E) (N := N) x
  have he : (N - E - 1 + 1).toNat = (N - E - 1).toNat + 1 := by cases hf <;> decide
  intro h
  have hh' := congrArg BitVec.toNat h
  change (BitVec.ofInt _ _).toNat = 0 at hh'
  rw [BitVec.toNat_ofInt, he] at hh'
  have hr : significand E N x % ((2 ^ ((N - E - 1).toNat + 1) : Nat) : Int) = significand E N x :=
    Int.emod_eq_of_lt hp (by exact_mod_cast hl)
  rw [hr] at hh'
  omega

private theorem exp_left (a b : Int) : 0 ≤ a - (if decide (a < b) then a else b) := by
  split <;> simp_all <;> omega

private theorem exp_right (a b : Int) : 0 ≤ b - (if decide (a < b) then a else b) := by
  split <;> simp_all <;> omega

private theorem field_exp (hf : Format E N) (x : Bits N) :
    (requireSliceLow x (N - E - 1) E : Result _) = pure (exponentBits E N x) := by
  cases hf <;> rfl

private theorem field_frac (hf : Format E N) (x : Bits N) :
    (requireSliceLow x 0 (N - E - 1) : Result _) = pure (fractionBits E N x) := by
  cases hf <;> rfl

private theorem implicit_bit (a : Int) (hf : Format E N) :
    (if (a == 0) = true then pure 0 else (do pure (← Std.Integer.Exp 2 (N - E - 1)))) =
    (pure (if a == 0 then 0 else ((2 ^ (N - E - 1).toNat : Nat) : Int)) : Result Int) := by
  split <;> cases hf <;> rfl

private theorem significand_eq (E N : Int) (x : BitVec n) :
    Unsigned (fractionBits E N x) +
      (if Unsigned (exponentBits E N x) == 0 then 0 else ((2 ^ (N - E - 1).toNat : Nat) : Int)) =
      significand E N x := rfl

private theorem round_bind (hf : Format E N) (hw : 0 < w) (hb : b ≠ 0) :
    Total (BinaryFloat_Round (E := E) (N := N) (width := w) a b exp s rc (context E N rm ftz om um)) :=
  round hf hw a b hb exp s rc rm ftz om um

theorem multiply (hf : Format E N) (x y : Bits N) (hx : finite E N x) (hy : finite E N y)
    (rc : Bits 2) (rm : Rounding_Mode) (ftz om um : Bool) :
    Total (BinaryFloat_Multiply x y rc (context E N rm ftz om um)) := by
  have hxy := finite_assert hx hy
  unfold BinaryFloat_Multiply
  simp only [field_exp hf, field_frac hf, implicit_bit _ hf, pure_bind]
  cases hf <;>
    simp (disch := decide) only [assert_of_true hxy, assert_of_true, stdExp_two_eq_ok,
      requireSliceLow_int_eq_pure, requireSliceLow_bitVec_eq_pure, ok_bind, pure_bind] <;>
    apply round_bind (by constructor) (by decide) (by decide)

theorem add (hf : Format E N) (x y : Bits N) (hx : finite E N x) (hy : finite E N y)
    (sub : Bool) (rc : Bits 2) (rm : Rounding_Mode) (ftz om um : Bool) :
    Total (BinaryFloat_Add x y sub rc (context E N rm ftz om um)) := by
  have hxy := finite_assert hx hy
  unfold BinaryFloat_Add
  simp only [field_exp hf, field_frac hf, implicit_bit _ hf, pure_bind]
  simp only [stdExp_two_eq_ok _ (exp_left _ _), stdExp_two_eq_ok _ (exp_right _ _), ok_bind]
  have hE : 2 ≤ E := by cases hf <;> decide
  have hF : E + 2 ≤ N := by cases hf <;> decide
  have hfmt : (E == 8 and N == 32 or E == 11 and N == 64) = true := by cases hf <;> decide
  let w : Int := ((2 ^ E.toNat : Nat) : Int) - 3 + (N - E - 1) + 2
  have hw : 0 < w := by cases hf <;> decide
  have hone : BitVec.ofInt w.toNat 1 ≠ 0 := by
    change (1 : BitVec w.toNat) ≠ 0
    exact fun h => (show w.toNat ≠ 0 by omega) (BitVec.one_eq_zero_iff.mp h)
  simp only [stdExp_two_eq_ok (E - 1) (by omega), stdExp_two_eq_ok E (by omega), ok_bind,
    assert_of_true hxy, assert_of_true hfmt, assert_of_true (c := decide (0 ≤ E)) (by simp; omega),
    assert_of_true (c := decide (0 ≤ N)) (by simp; omega),
    requireSliceLow_bitVec_eq_pure (n := N.toNat) (lo := N-1) (width := 1) _ (by omega)
      (by decide) (by omega) (by omega),
    pure_bind]
  have hw' : 0 ≤ ((2 ^ E.toNat : Nat) : Int) - 3 + (N - E - 1) + 2 := Int.le_of_lt hw
  simp only [requireSliceLow_int_eq_pure (lo := 0) _ (by decide) hw', pure_bind, Int.toNat_zero,
    Int.pow_zero, Int.ediv_one]
  cases sub <;> exact round hf hw _ _ hone _ _ _ _ _ _ _

theorem divide (hf : Format E N) (x y : Bits N) (hx : finite E N x) (hy : finite E N y)
    (hnz : significand E N y ≠ 0) (rc : Bits 2) (rm : Rounding_Mode) (ftz om um : Bool) :
    Total (BinaryFloat_Divide x y rc (context E N rm ftz om um)) := by
  have hxy := finite_assert hx hy
  have hcheck : (significand E N y != 0) = true := by simpa using hnz
  have hword := nonzero_word hf y hnz
  unfold BinaryFloat_Divide
  simp only [field_exp hf, field_frac hf, implicit_bit _ hf, pure_bind, significand_eq]
  cases hf <;>
    simp (disch := decide) only [assert_of_true hxy, assert_of_true hcheck, assert_of_true,
      stdExp_two_eq_ok, requireSliceLow_int_eq_pure, requireSliceLow_bitVec_eq_pure,
      ok_bind, pure_bind, Int.toNat_zero, Int.pow_zero, Int.ediv_one] <;>
    apply round_bind (by constructor) (by decide) hword

end X86Proofs.FloatTotal
