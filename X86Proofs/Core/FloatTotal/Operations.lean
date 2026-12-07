import X86Proofs.Core.FloatTotal.Arithmetic

/-!
Arithmetic dispatch classifies the magnitude before adding the sign bit back.
The exponent and fraction survive this packing, so the finite helpers receive the inputs they require.
Every returned arithmetic result satisfies `Initialized`.
-/

namespace X86Proofs.FloatTotal

open X86 X86.Machine X86.Helpers X86.Runtime
open scoped X86.Runtime.Syntax

def nan {E N} (u : UFloat E N) :=
  (exponentBits E N u.magnitude == BitVec.allOnes E.toNat) and !(fractionBits E N u.magnitude == 0)

def infinite {E N} (u : UFloat E N) :=
  (exponentBits E N u.magnitude == BitVec.allOnes E.toNat) and (fractionBits E N u.magnitude == 0)

theorem nan_eq (hf : Format E N) (u : UFloat E N) : UFloatIsNaN u = .ok (nan u) := by
  cases hf <;> rfl

theorem infinite_eq (hf : Format E N) (u : UFloat E N) : UFloatIsInfinite u = .ok (infinite u) := by
  cases hf <;> rfl

theorem zero_eq (hf : Format E N) (u : UFloat E N) : UFloatIsZero u = .ok (u.magnitude == 0) := by
  cases hf <;> rfl

theorem bit_eq (b : Bool) : Helpers.Bit b = .ok (if b then 1 else 0) := rfl

private def encoded {E N} (u : UFloat E N) : Bits N :=
  ((if u.sign then 1 else 0 : BitVec 1) ++ u.magnitude).setWidth N.toNat

private theorem encode_eq (hf : Format E N) (u : UFloat E N) :
    (requireSliceLow (concatBits (leftSize := 1) (rightSize := N - 1)
      (if u.sign then 1 else 0) u.magnitude) 0 N : Result _) = pure (encoded u) := by
  cases hf <;>
    simp (disch := decide) only [requireSliceLow_bitVec_eq_pure, concatBits_eq, encoded,
      Int.reduceSub, Int.reduceAdd, Int.reduceToNat, BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  all_goals exact congrArg pure (ofNat_shiftLeft_add_eq_append_any _ _)

private theorem encoded_fields (hf : Format E N) (u : UFloat E N) :
    exponentBits E N (encoded u) = exponentBits E N u.magnitude ∧
    fractionBits E N (encoded u) = fractionBits E N u.magnitude := by
  cases hf <;> constructor <;> apply BitVec.extractLsb'_append_eq_of_add_le (by decide)

private theorem finite_of (hf : Format E N) (u : UFloat E N)
    (hn : nan u = false) (hi : infinite u = false) : finite E N (encoded u) := by
  have hn' : exponentBits E N u.magnitude ≠ BitVec.allOnes E.toNat := by
    intro he
    unfold nan at hn
    unfold infinite at hi
    rw [he, beq_self_eq_true] at hn hi
    cases h : (fractionBits E N u.magnitude == 0) <;> rw [h] at hn hi <;> contradiction
  unfold finite
  rw [(encoded_fields hf u).1]
  intro h
  apply hn'
  apply BitVec.toNat_inj.mp
  rw [BitVec.toNat_allOnes]
  rw [unsigned_eq] at h
  omega

private theorem encoded_nonzero (hf : Format E N) (u : UFloat E N) (h : u.magnitude ≠ 0) :
    significand E N (encoded u) ≠ 0 := by
  simpa only [significand, (encoded_fields hf u).1, (encoded_fields hf u).2] using
    significand_ne_zero hf u.magnitude h

private theorem produced_after (hf : Format E N)
    {m : Result (Bits N × Bool × Bool × Bool × Bool)} (hm : Total m) :
    Returns (do let (b, o, u, i, s) ← m; BinaryFloat_Produced E N b o u i s false) Initialized := by
  obtain ⟨⟨b, o, u, i, s⟩, h, _⟩ := hm
  rw [h]
  exact produced hf b o u i s false

theorem round_nan (hf : Format E N) (u : UFloat E N) (ctx : RoundingContext E N) (h : nan u = true) :
    Returns (UFloatRound u ctx) Initialized := by
  have hn := nan_eq hf u
  cases hf <;>
    simp (config := { decide := true }) (disch := decide) only [UFloatRound, hn,
      h, ok_bind, bit_eq, assert_of_true, pure_bind, stdZero_eq_pure, requireSliceLow_bitVec_eq_pure,
      ↓reduceIte] <;>
    apply produced (by constructor)

private theorem format_guard (hf : Format E N) : (E == 8 and N == 32 or E == 11 and N == 64) = true := by
  cases hf <;> decide

private theorem and_not_nan (hx : nan x = false) (hy : nan y = false) :
    (!nan x and !nan y) = true := by rw [hx, hy]; rfl

private theorem or_false {a b : Bool} (h : ¬ (a or b) = true) : a = false ∧ b = false := by
  cases a <;> cases b <;> simp_all (config := { decide := true })

theorem umul (hf : Format E N) (x y : UFloat E N) (hx : nan x = false) (hy : nan y = false)
    (rm : Rounding_Mode) (ftz om um : Bool) :
    Returns (UFloatMul x y (context E N rm ftz om um)) Initialized := by
  have hE : 2 ≤ E := by cases hf <;> decide
  have hN : E + 2 ≤ N := by cases hf <;> decide
  unfold UFloatMul
  simp only [nan_eq hf, infinite_eq hf, zero_eq hf, ok_bind, and_not_nan hx hy, bit_eq,
    encode_eq hf, context, readInitialized, pure_bind]
  simp (disch := first | decide | omega) only [assert_of_true (format_guard hf),
    assert_of_true (c := decide (0 ≤ E)) (by simp; omega),
    assert_of_true (c := decide (0 ≤ N)) (by simp; omega), assert_of_true,
    stdAllOnes_eq_pure, stdZero_eq_pure, pure_bind]
  split <;> rename_i h
  · split <;> apply produced hf
  · obtain ⟨hi, hj⟩ := or_false h
    have hm := multiply hf (encoded x) (encoded y) (finite_of hf x hx hi) (finite_of hf y hy hj)
    repeat' first | exact produced_after hf (hm _ _ _ _ _) | split

theorem uaddsub (hf : Format E N) (x y : UFloat E N) (hx : nan x = false) (hy : nan y = false)
    (sub : Bool) (rm : Rounding_Mode) (ftz om um : Bool) :
    Returns (UFloatAddSub x y (context E N rm ftz om um) sub) Initialized := by
  have hE : 2 ≤ E := by cases hf <;> decide
  have hN : E + 2 ≤ N := by cases hf <;> decide
  unfold UFloatAddSub
  simp only [nan_eq hf, infinite_eq hf, ok_bind, and_not_nan hx hy, bit_eq,
    encode_eq hf, context, readInitialized, pure_bind]
  simp (disch := first | decide | omega) only [assert_of_true (format_guard hf),
    assert_of_true (c := decide (0 ≤ E)) (by simp; omega),
    assert_of_true (c := decide (0 ≤ N)) (by simp; omega), assert_of_true,
    stdAllOnes_eq_pure, stdZero_eq_pure, pure_bind]
  split <;> rename_i h
  · repeat' first | apply produced hf | split
  · obtain ⟨hi, hj⟩ := or_false h
    have hm := add hf (encoded x) (encoded y) (finite_of hf x hx hi) (finite_of hf y hy hj) sub
    repeat' first | exact produced_after hf (hm _ _ _ _ _) | split

theorem udiv (hf : Format E N) (x y : UFloat E N) (hx : nan x = false) (hy : nan y = false)
    (rm : Rounding_Mode) (ftz om um : Bool) :
    Returns (UFloatDiv x y (context E N rm ftz om um)) Initialized := by
  have hE : 2 ≤ E := by cases hf <;> decide
  have hN : E + 2 ≤ N := by cases hf <;> decide
  unfold UFloatDiv
  simp only [nan_eq hf, infinite_eq hf, zero_eq hf, ok_bind, and_not_nan hx hy, bit_eq,
    encode_eq hf, context, readInitialized, pure_bind]
  simp (disch := first | decide | omega) only [assert_of_true (format_guard hf),
    assert_of_true (c := decide (0 ≤ E)) (by simp; omega),
    assert_of_true (c := decide (0 ≤ N)) (by simp; omega), assert_of_true,
    stdAllOnes_eq_pure, stdZero_eq_pure, pure_bind]
  split
  · apply produced hf
  · split <;> rename_i ha
    · apply produced hf
    · split <;> rename_i hb
      · apply produced hf
      · obtain ⟨hi, hz⟩ := or_false ha
        have hj : infinite y = false := Bool.eq_false_iff.mpr hb
        have hnz : y.magnitude ≠ 0 := by simpa using hz
        have hm := divide hf (encoded x) (encoded y) (finite_of hf x hx hi) (finite_of hf y hy hj)
          (encoded_nonzero hf y hnz)
        repeat' first | exact produced_after hf (hm _ _ _ _ _) | split

end X86Proofs.FloatTotal
