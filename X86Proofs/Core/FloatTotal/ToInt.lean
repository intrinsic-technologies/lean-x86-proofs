import X86Proofs.Core.FloatTotal.Rounding
import X86Proofs.Core.X87Mem

namespace X86Proofs.FloatTotal

open X86 X86.Machine X86.Helpers X86.Runtime
open scoped X86.Runtime.Syntax

private theorem exponent_setMantissa (x : F80_Type) (m : Bits 64) :
    F80_Type.Exponent (F80_Type.setMantissa x m) = F80_Type.Exponent x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (BitVec.extractLsb' 64 15 (setSlice x 0 64 m)).getLsbD i =
    (BitVec.extractLsb' 64 15 x).getLsbD i
  simp only [BitVec.getLsbD_extractLsb', getLsbD_setSlice _ _ _ _ _ (by omega : 64 + i < 80),
    show ¬ (0 ≤ 64 + i ∧ 64 + i < 0 + 64) by omega, ite_false]

private abbrev exp80 (x : F80_Type) : Int := Unsigned (F80_Type.Exponent x)

private theorem shiftR (x : Bits n) (h : 0 ≤ n) (hc : 0 ≤ k) :
    Std.Bits.Shift_Right_Logical (size := n) x k =
      .ok (if k.toNat < n.toNat then x >>> k.toNat else 0) := by
  simpa only [Int.toNat_of_nonneg hc] using shiftRightLogical_run (size := n) x k.toNat h

private theorem shiftL (x : Bits n) (h : 0 ≤ n) (hc : 0 ≤ k) :
    Std.Bits.Shift_Left_Logical (size := n) x k =
      .ok (if k.toNat < n.toNat then x <<< k.toNat else 0) := by
  simpa only [Int.toNat_of_nonneg hc] using shiftLeftLogical_run (size := n) x k.toNat h

set_option maxHeartbeats 1000000 in
private theorem truncate_finite (x : F80_Type)
    (h : fp87Class x = .FP87_Class_Normal ∨ fp87Class x = .FP87_Class_Denormal) :
    Returns (Emulate_FRNDINT x 3)
      (fun v => 16383 ≤ exp80 x → F80_Type.Exponent v.1 = F80_Type.Exponent x) := by
  have hc : ((fp87Class x == .FP87_Class_Normal) || (fp87Class x == .FP87_Class_Denormal)) = true := by
    rcases h with h | h <;> rw [h] <;> decide
  have fpOne : FP87.One 0 = .ok (0x3fff8000000000000000#80) := rfl
  have length : Std.Bits.Length (size := 64) (F80_Type.Mantissa x) = .ok 64 := rfl
  have remembered : (liftM (remember (Std.Bits.Length (size := 64) (F80_Type.Mantissa x))) :
      Result _) = .ok ⟨64, length⟩ := rfl
  unfold Emulate_FRNDINT
  rw [classify_eq, ok_bind, pure_bind, assert_of_true hc, pure_bind, fpOne, ok_bind]
  simp only [remembered, ok_bind]
  simp (disch := decide) only [shiftR, stdZero_eq_pure, pure_bind, ok_bind,
    show Unsigned (F80_Type.Exponent 0x3fff8000000000000000#80) = (16383 : Int) from rfl]
  split
  · exact ⟨_, rfl, fun _ => rfl⟩
  · rename_i small
    split
    · rename_i below
      exact ⟨_, rfl, by intro he; exact False.elim ((Int.not_lt_of_ge he) (of_decide_eq_true below))⟩
    · rename_i above
      have hcut : 0 < 16383 + 64 - 1 - exp80 x := by
        change ¬ decide (exp80 x ≥ 16383 + 64 - 1) = true at small
        have := of_decide_eq_false (Bool.eq_false_iff.mpr small)
        omega
      have hcut0 : 0 ≤ 16383 + 64 - 1 - Unsigned (F80_Type.Exponent x) := Int.le_of_lt hcut
      have hhalf : 0 ≤ 16383 + 64 - 1 - Unsigned (F80_Type.Exponent x) - 1 := by
        change 0 ≤ 16383 + 64 - 1 - exp80 x - 1
        omega
      have fa (b : Bool) : (false and b) = false := by cases b <;> rfl
      have fo (b : Bool) : (false or b) = b := by cases b <;> rfl
      simp (disch := first | exact hhalf | exact hcut0 | decide) only [shiftR, shiftL,
        stdAllOnes_eq_pure, stdIsZero_eq_ok, pure_bind, ok_bind, BitVec.reduceBEq, fa, fo,
        Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, fun _ => exponent_setMantissa _ _⟩

private theorem rounded_finite (x : F80_Type)
    (h : fp87Class x = .FP87_Class_Normal ∨ fp87Class x = .FP87_Class_Denormal) :
    Returns (FP87.Round_To_Integer x 3)
      (fun v => 16383 ≤ exp80 x → F80_Type.Exponent v.1 = F80_Type.Exponent x) := by
  obtain ⟨⟨r, up, flags⟩, hr, he⟩ := truncate_finite x h
  rcases h with hc | hc <;>
    simp (disch := decide) only [FP87.Round_To_Integer, stdZero_eq_pure, pure_bind, classify_eq,
      ok_bind, hc, hr] <;>
    exact ⟨_, rfl, he⟩

private theorem range_finite (x : F80_Type) (w : Int) (hw : w = 32 ∨ w = 64)
    (h : fp87Class x = .FP87_Class_Normal ∨ fp87Class x = .FP87_Class_Denormal) :
    Returns (FP87.In_Integer_Range x 3 w) (fun yes => yes = true → exp80 x ≤ 16383 + w - 1) := by
  obtain ⟨⟨r, up, flags⟩, hr, he⟩ := rounded_finite x h
  have hc : ((fp87Class x == .FP87_Class_Denormal) || (fp87Class x == .FP87_Class_Normal)) = true := by
    rcases h with h | h <;> rw [h] <;> decide
  have hw' : (w == 16 || w == 32 || w == 64) = true := by rcases hw with rfl | rfl <;> decide
  simp (disch := decide) only [FP87.In_Integer_Range, assert_of_true hw', pure_bind, classify_eq,
    ok_bind, assert_of_true hc, hr, stdIsZero_eq_ok]
  by_cases large : 16383 + w - 1 < exp80 x
  · have hx : 16383 ≤ exp80 x := by rcases hw with rfl | rfl <;> omega
    have hotter : (decide (Unsigned (F80_Type.Exponent r) > Unsigned (0x3fff : Bits 16) + w - 1)) = true := by
      rw [show F80_Type.Exponent r = F80_Type.Exponent x from he hx]
      exact decide_eq_true large
    simp only [hotter, show ∀ a : Bool, (true or a) = true by decide, ↓reduceIte]
    exact ⟨false, rfl, fun h => nomatch h⟩
  · split <;> exact ⟨_, rfl, fun _ => Int.le_of_not_gt large⟩

private theorem to_integer (x : F80_Type) (w : Int) (hw : w = 32 ∨ w = 64) :
    Total (FP87.Convert_To_Integer x 3 w true) := by
  have hw0 : 0 ≤ w := by rcases hw with rfl | rfl <;> decide
  have hw' : (w == 16 || w == 32 || w == 64) = true := by rcases hw with rfl | rfl <;> decide
  simp (disch := decide) only [FP87.Convert_To_Integer, assert_of_true hw', pure_bind, classify_eq,
    ok_bind, stdZero_eq_pure (size := 6)]
  cases hc : fp87Class x <;> try (rcases hw with rfl | rfl <;> exact ⟨_, rfl, trivial⟩)
  all_goals
    have hf : fp87Class x = .FP87_Class_Normal ∨ fp87Class x = .FP87_Class_Denormal := by simp [hc]
    obtain ⟨⟨r, up, flags⟩, hr, _⟩ := rounded_finite x hf
    obtain ⟨yes, hy, hb⟩ := range_finite x w hw hf
    rw [hr, ok_bind, hy, ok_bind]
    cases yes
    · rcases hw with rfl | rfl <;> exact ⟨_, rfl, trivial⟩
    · have he := hb rfl
      have hcount : 0 ≤ (if decide (exp80 x < 16383) then 16383 + w - exp80 x
          else 16383 + w - exp80 x - 1) := by split <;> omega
      dsimp only [exp80] at hcount
      rcases hw with rfl | rfl <;>
        simp (disch := first | exact hcount | decide) only [
          show Unsigned (0x3fff : Bits 16) = (16383 : Int) from rfl, shiftR, ok_bind,
          Bool.not_true, Bool.false_eq_true, ite_false, stdZero_eq_pure, pure_bind] <;>
        split <;> split <;> exact ⟨_, rfl, trivial⟩

/-- Truncation returns a value for every SSE floating-point bit pattern and both integer widths. -/
theorem truncate_lane (e w : Int) (he : e = 32 ∨ e = 64) (hw : w = 32 ∨ w = 64)
    (x : Bits e) (daz : Bool) :
    ∃ v, FP.To_Int x true w daz .Rounding_Mode_RTZ false = .ok v := by
  have finish (a : F80_Type) : ∃ v, (do
      let r ← FP87.Convert_To_Integer a 3 w true
      pure (r.1, r.2.2)) = .ok v := by
    obtain ⟨v, hv, _⟩ := to_integer a w hw
    rw [hv]
    exact ⟨_, rfl⟩
  have zero (sign : Runtime.Bit) : FP87.Zero sign = .ok (F80_Type.setSign 0 sign) := rfl
  rcases he with rfl | rfl <;> rcases hw with rfl | rfl <;>
    unfold FP.To_Int <;>
    simp (disch := decide) only [assert_of_true, pure_bind, ok_bind,
      fp87ConvertFromFloat_eq32, fp87ConvertFromFloat_eq64] <;>
    split <;> (try simp only [zero, ok_bind]) <;> apply finish

end X86Proofs.FloatTotal
