import X86Proofs.Core.FloatTotal.State

/-!
An integer magnitude enters binary rounding with denominator one. The rounded result carries
all five initialized status fields for each supported integer source width.
-/

namespace X86Proofs.FloatTotal

open X86 X86.Machine X86.Helpers X86.Runtime
open scoped X86.Runtime.Syntax

theorem integer_result (hf : Format E N) (hw : w = 16 ∨ w = 32 ∨ w = 64) (x : Bits w)
    (rm : Rounding_Mode) (ftz om um : Bool) :
    Returns (SignedToUFloat (context E N rm ftz om um) x) Initialized := by
  have hE : 0 ≤ E := by cases hf <;> decide
  have hN : 0 ≤ N := by cases hf <;> decide
  have hw' : 0 < w := by rcases hw with rfl | rfl | rfl <;> decide
  have hfmt : (E == 8 and N == 32 or E == 11 and N == 64) = true := by cases hf <;> decide
  have hwidth : (w == 16 or w == 32 or w == 64) = true := by rcases hw with rfl | rfl | rfl <;> decide
  have hone : (BitSlice.get (1 : Int) 0 w : Bits w) ≠ 0 := by
    rcases hw with rfl | rfl | rfl <;> decide
  have hround (a : Bits w) (s : Runtime.Bit) (rc : Bits 2) :=
    round hf hw' a (BitSlice.get (1 : Int) 0 w) hone 0 s rc rm ftz om um
  simp only [SignedToUFloat, IntegerToUFloat, assert_of_true hfmt, assert_of_true hwidth,
    assert_of_true (decide_eq_true hE), assert_of_true (decide_eq_true hN),
    assert_of_true (decide_eq_true (Int.le_of_lt hw')), pure_bind, context, readInitialized,
    bit_eq, ok_bind]
  repeat' first
    | apply Returns.bind (hround _ _ _) (fun r _ => ?_); exact produced hf _ _ _ _ _ _
    | split

end X86Proofs.FloatTotal
