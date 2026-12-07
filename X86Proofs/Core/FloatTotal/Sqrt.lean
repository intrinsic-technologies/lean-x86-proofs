import X86Proofs.Core.FloatTotal.State

/-!
Square root uses a nonzero significand on its finite positive path. Each index of the
root-selection loop is nonnegative, so its power of two exists on every iteration.
-/

namespace X86Proofs.FloatTotal

open X86 X86.Machine X86.Helpers X86.Runtime
open scoped X86.Runtime.Syntax

private theorem loop_total (l : List Int) (body : Int → α → Result (ForInStep α))
    (hb : ∀ i ∈ l, ∀ a, Total (body i a)) (a : α) : Total (forIn l a body) := by
  induction l generalizing a with
  | nil => exact ⟨_, rfl, trivial⟩
  | cons i l ih =>
    obtain ⟨v, hv, _⟩ := hb i (by simp) a
    rw [List.forIn_cons, hv]
    cases v with
    | done b => exact ⟨_, rfl, trivial⟩
    | yield b => exact ih (fun j hj => hb j (by simp [hj])) b

private theorem radical_loop (p n d root : Int) :
    Total (forIn (intRangeDown (p - 1) 0) root (fun bit root => do
      let v ← Std.Integer.Exp 2 bit
      let candidate := root + v
      if decide (candidate * candidate * d ≤ n) then pure (.yield candidate)
      else pure (.yield root))) := by
  apply loop_total
  intro i hi root
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  have hj' := List.mem_range.mp hj
  rw [stdExp_two_eq_ok _ (by omega), ok_bind]
  dsimp only
  split <;> exact ⟨_, rfl, trivial⟩

private def radical (p n d r : Int) : Int :=
  ((forIn (intRangeDown (p - 1) 0) r (fun bit root => do
    let v ← Std.Integer.Exp 2 bit
    let candidate := root + v
    if decide (candidate * candidate * d ≤ n) then pure (.yield candidate)
    else pure (.yield root))) : Result Int).toOption.getD 0

private theorem radical_eq (p n d r : Int) :
    (forIn (intRangeDown (p - 1) 0) r (fun bit root => do
      let v ← Std.Integer.Exp 2 bit
      let candidate := root + v
      if decide (candidate * candidate * d ≤ n) then pure (.yield candidate)
      else pure (.yield root))) = (Except.ok (radical p n d r) : Result _) := by
  obtain ⟨v, h, _⟩ := radical_loop p n d r
  unfold radical
  rw [h]; rfl

private theorem sqrt_round {w : Int} (a : Bits w) (exp p : Int) (rc : Bits 2)
    (hw : 0 ≤ w) (hp : 1 ≤ p ∧ p ≤ 64) (ha : a ≠ 0) :
    Total (Round_Square_Root a exp p rc) := by
  have hcheck : inRange p 1 64 = true := by simp [inRange, hp.1, hp.2]
  obtain ⟨w, rfl⟩ := Int.eq_ofNat_of_zero_le hw
  have hzero : (a == 0) = false := by simpa using ha
  unfold Round_Square_Root
  simp only [stdIsZero_eq_ok a hw, hzero, ok_bind, assert_of_true hcheck,
    assert_of_true (c := decide (0 ≤ (w : Int))) (by simp),
    assert_of_true (c := !false) rfl, countLeadingZeroBits_run w a,
    stdTruncatedDivide_eq_pure _ 2 (by decide), stdTruncatedRemainder_eq_pure _ 2 (by decide),
    stdExp_two_eq_ok p (by omega), radical_eq, pure_bind]
  have scale (k : Int) : (if decide (k ≥ 0) then Std.Integer.Exp 2 k else pure 1) =
      (pure ((2 ^ k.toNat : Nat) : Int) : Result Int) := by
    split <;> rename_i h
    · exact stdExp_two_eq_ok _ (by simpa using h)
    · simp [Int.toNat_of_nonpos (show k ≤ 0 by simp at h; omega)]
  simp only [scale, pure_bind, pure_ite]
  repeat' first
    | exact ⟨_, rfl, trivial⟩
    | split
    | rw [stdExp_two_eq_ok _ (by simp only [decide_eq_true_eq] at *; omega), ok_bind]

private def roundedRoot {w : Int} (a : Bits w) (exp p : Int) (rc : Bits 2) :=
  (Round_Square_Root a exp p rc).toOption.getD default

private theorem roundedRoot_eq (a : Bits w) (exp p : Int) (rc : Bits 2)
    (hw : 0 ≤ w) (hp : 1 ≤ p ∧ p ≤ 64) (ha : a ≠ 0) :
    Round_Square_Root a exp p rc = .ok (roundedRoot a exp p rc) := by
  obtain ⟨v, hv, _⟩ := sqrt_round a exp p rc hw hp ha
  unfold roundedRoot
  rw [hv]; rfl

private theorem mag_exp (hf : Format E N) (x : UFloat E N) :
    (requireSliceLow x.magnitude (N - E - 1) E : Result _) =
      pure (exponentBits E N x.magnitude) := by cases hf <;> rfl

private theorem mag_frac (hf : Format E N) (x : UFloat E N) :
    (requireSliceLow x.magnitude 0 (N - E - 1) : Result _) =
      pure (fractionBits E N x.magnitude) := by cases hf <;> rfl

theorem usqrt (hf : Format E N) (x : UFloat E N)
    (rm : Rounding_Mode) (ftz om um : Bool) :
    Returns (UFloatSqrt x (context E N rm ftz om um)) Initialized := by
  have hnan := nan_eq hf x
  have hsnan := snan_eq hf x
  have hinf := infinite_eq hf x
  have hzero := zero_eq hf x
  have hex := mag_exp hf x
  have hfr := mag_frac hf x
  have hpos : ∀ h : x.magnitude ≠ 0,
      BitVec.ofInt (N-E-1+1).toNat (significand E N x.magnitude) ≠ 0 :=
    fun h => nonzero_word hf _ (significand_ne_zero hf _ h)
  have hs : ∀ h : x.magnitude ≠ 0, ∀ exp rc,
      Round_Square_Root (width := N-E-1+1) (BitVec.ofInt _ (significand E N x.magnitude))
        exp (N-E-1+1) rc = .ok (roundedRoot (w := N-E-1+1) _ exp (N-E-1+1) rc) :=
    fun h exp rc => roundedRoot_eq _ exp _ rc (by cases hf <;> decide)
      (by cases hf <;> decide) (hpos h)
  have hE : 2 ≤ E := by cases hf <;> decide
  have hN : E + 2 ≤ N := by cases hf <;> decide
  have hfmt : (E == 8 and N == 32 or E == 11 and N == 64) = true := by cases hf <;> decide
  unfold UFloatSqrt
  simp only [hnan, hsnan, hinf, hzero, hex, hfr, bit_eq, ok_bind, pure_bind, context, readInitialized]
  have hassert (p : Prop) [Decidable p] (h : p) : (assert (decide p) : Result Unit) = pure () :=
    assert_of_true (decide_eq_true h)
  simp only [assert_of_true hfmt, hassert _ (show 0 ≤ E by omega), hassert _ (show 0 ≤ N by omega),
    hassert _ (show N-E-1+E ≤ N-1 by omega), hassert _ (show 0 ≤ N-E-1 by omega),
    hassert _ (show N-E-1 ≤ N-1 by omega), pure_bind,
    stdZero_eq_pure (size := E) (by omega), stdZero_eq_pure (size := N-E-1-1) (by omega),
    stdAllOnes_eq_pure (size := E+1) (by omega), stdExp_two_eq_ok (E-1) (by omega),
    stdExp_two_eq_ok (N-E-1) (by omega), ok_bind,
    requireSliceLow_int_eq_pure (lo := 0) (width := N-E-1+1) _ (by decide) (by omega),
    requireSliceLow_int_eq_pure (lo := 0) (width := N-E-1) _ (by decide) (by omega),
    Int.toNat_zero, Int.pow_zero, Int.ediv_one]
  split
  · apply produced hf
  · split <;> rename_i hz
    · apply produced hf
    · have hnz : x.magnitude ≠ 0 := by simpa using hz
      have hp (i : Int) : (if (i == 0) = true then (pure 0 : Result Int)
          else .ok ((2 ^ (N-E-1).toNat : Nat) : Int)) =
          pure (if i == 0 then 0 else ((2 ^ (N-E-1).toNat : Nat) : Int)) := by split <;> rfl
      simp only [significand] at hs
      simp only [hp, pure_bind, hs hnz, ok_bind]
      repeat' first | apply produced hf | split

theorem qnan_eq (hf : Format E N) (x : UFloat E N) :
    UFloatIsQNaN x = .ok (nan x and !snan x) := by cases hf <;> rfl

end X86Proofs.FloatTotal
