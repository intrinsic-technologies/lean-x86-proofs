import X86Proofs.Core.Lanes
import X86Proofs.Core.Bits

/-!
`BinaryFloat_Round` accepts a positive-width numerator and a nonzero denominator.
The two calls to rational rounding preserve positivity when scaling the divisor by a power of two.
-/

namespace X86Proofs.FloatTotal

open X86 X86.Helpers X86.Runtime X86.Machine
open scoped X86.Runtime.Syntax

/-- The two IEEE formats implemented by the binary arithmetic primitives. -/
inductive Format : Int → Int → Prop where
  | single : Format 8 32
  | double : Format 11 64

abbrev Result (α : Type) := Except (Error Empty) α

def Returns {α : Type} (m : Result α) (P : α → Prop) : Prop :=
  ∃ v, m = .ok v ∧ P v

abbrev Total {α : Type} (m : Result α) := Returns m (fun _ => True)

theorem Returns.bind {m : Result α} {k : α → Result β} {P : α → Prop} {Q : β → Prop}
    (hm : Returns m P) (hk : ∀ v, P v → Returns (k v) Q) : Returns (m >>= k) Q := by
  obtain ⟨v, hv, hp⟩ := hm
  rw [hv]
  exact hk v hp

theorem ok_bind {α β : Type} (x : α) (k : α → Result β) :
    (Except.ok x >>= k) = k x := rfl

theorem pure_ite {α : Type} (c : Prop) [Decidable c] (a b : α) :
    (if c then (pure a : Result α) else pure b) = pure (if c then a else b) := by
  split <;> rfl

/-- Rounding initializes both optional controls before any arithmetic reads them. -/
def context (E N : Int) (rm : Rounding_Mode) (ftz om um : Bool) : RoundingContext E N :=
  ⟨some rm, some ftz, om, um⟩

/-- Every exception-status read on the result of a producer succeeds. -/
structure Initialized {E N : Int} (u : UFloat E N) : Prop where
  overflow : u.overflow.isSome
  underflow : u.underflow.isSome
  inexact : u.inexact.isSome
  significand : u.inexact_significand.isSome
  invalid : u.invalid.isSome

theorem produced (hf : Format E N) (bits : Bits N) (o u i s v : Bool) :
    Returns (BinaryFloat_Produced E N bits o u i s v) Initialized := by
  cases hf <;> exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem leading_ok {w : Int} (hw : 0 ≤ w) (x : Bits w) :
    Std.Bits.Count_Leading_Zero_Bits x = .ok (leadingZeros x : Int) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hw
  exact countLeadingZeroBits_run n x

private theorem rational_ok (n d c : Int) (rc : Bits 2) (s : Runtime.Bit) (hd : 0 < d) :
    Total (Emulate_Round_Rational n d c rc s) := by
  unfold Emulate_Round_Rational
  by_cases hc : c ≤ 0
  · have hn : 0 ≤ -c := by omega
    simp only [hd, hc, decide_true, assert_of_true, pure_bind, ↓reduceIte, stdExp_two_eq_ok _ hn,
      ok_bind, stdTruncatedDivide_eq_pure _ d (by omega),
      stdTruncatedRemainder_eq_pure _ d (by omega), stdTruncatedDivide_eq_pure _ 2 (by decide),
      stdTruncatedRemainder_eq_pure _ 2 (by decide)]
    split <;> exact ⟨_, rfl, trivial⟩
  · have hn : 0 ≤ c := by omega
    have hp : d * ((2 ^ c.toNat : Nat) : Int) ≠ 0 :=
      Int.ne_of_gt (Int.mul_pos hd (by exact_mod_cast Nat.two_pow_pos c.toNat))
    simp only [hd, hc, decide_true, decide_false, assert_of_true, pure_bind, ↓reduceIte,
      show ∀ b : Bool, (b &&& false) = false by decide, Bool.false_eq_true, stdExp_two_eq_ok _ hn, ok_bind,
      stdTruncatedDivide_eq_pure _ _ hp, stdTruncatedRemainder_eq_pure _ _ hp,
      stdTruncatedDivide_eq_pure _ 2 (by decide), stdTruncatedRemainder_eq_pure _ 2 (by decide)]
    exact ⟨_, rfl, trivial⟩

private def rational (n d c : Int) (rc : Bits 2) (s : Runtime.Bit) :=
  (Emulate_Round_Rational n d c rc s).toOption.getD default

private theorem rational_eq (n d c : Int) (rc : Bits 2) (s : Runtime.Bit) (hd : 0 < d) :
    Emulate_Round_Rational n d c rc s = .ok (rational n d c rc s) := by
  obtain ⟨v, hv, _⟩ := rational_ok n d c rc s hd
  unfold rational
  rw [hv]
  rfl

private theorem adjustLeading (n d l : Int) :
    (if decide (l ≥ 0) = true then (do pure (decide (n < d * (← Std.Integer.Exp 2 l))))
     else (do pure (decide (n * (← Std.Integer.Exp 2 (-l)) < d)))) =
    (pure (if l ≥ 0 then decide (n < d * (2 ^ l.toNat : Nat))
      else decide (n * (2 ^ (-l).toNat : Nat) < d)) : Result Bool) := by
  split <;> rename_i h <;>
    simp_all only [decide_eq_true_eq, ↓reduceIte, stdExp_two_eq_ok, ok_bind] <;>
    rw [stdExp_two_eq_ok _ (by omega)] <;> rfl

theorem round (hf : Format E N) {w : Int} (hw : 0 < w) (a b : Bits w) (hb : b ≠ 0)
    (exp : Int) (s : Runtime.Bit) (rc : Bits 2) (rm : Rounding_Mode) (ftz om um : Bool) :
    Total (BinaryFloat_Round a b exp s rc (context E N rm ftz om um)) := by
  have hw' : 0 ≤ w := by omega
  have hd : 0 < Unsigned b := by
    change 0 < (b.toNat : Int)
    have : b.toNat ≠ 0 := fun h => hb (BitVec.toNat_inj.mp (by simpa using h))
    omega
  have hz : (b == 0) = false := by simpa using hb
  have hE : 2 ≤ E := by cases hf <;> decide
  have hF : E + 2 ≤ N := by cases hf <;> decide
  have hfmt : (E == 8 and N == 32 or E == 11 and N == 64) = true := by
    cases hf <;> decide
  unfold BinaryFloat_Round
  simp only [assert_of_true (c := decide (0 ≤ E)) (by simp; omega),
    assert_of_true (c := decide (0 ≤ N)) (by simp; omega),
    assert_of_true (c := decide (0 ≤ w)) (by simp [hw']), assert_of_true hfmt,
    stdIsZero_eq_ok _ hw', hz, hw, decide_true, leading_ok hw', adjustLeading,
    stdExp_two_eq_ok (E - 1) (by omega), stdExp_two_eq_ok (N - E - 1 + 1) (by omega),
    stdExp_two_eq_ok E (by omega), stdExp_two_eq_ok (N - E - 1) (by omega),
    stdTruncatedDivide_eq_pure _ 2 (by decide), stdZero_eq_pure (size := N-1) (by omega),
    requireSliceLow_int_eq_pure (lo := 0) (width := N-1) _ (by decide) (by omega),
    rational_eq _ _ _ _ _ hd, ok_bind, pure_bind, context, readInitialized,
    assert_of_true (c := true and !false) rfl]
  repeat' first | exact ⟨_, rfl, trivial⟩ | split
end X86Proofs.FloatTotal
