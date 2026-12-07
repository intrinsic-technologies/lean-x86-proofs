import X86Proofs.Core.FloatTotal.State

namespace X86Proofs.FloatTotal

open X86 X86.Machine X86.Helpers X86.Runtime
open scoped X86.Runtime.Syntax

/-- FP.Convert reads these four status fields after rounding. -/
structure ConvertStatus {E N} (u : UFloat E N) : Prop where
  overflow : u.overflow.isSome
  underflow : u.underflow.isSome
  inexact : u.inexact.isSome
  significand : u.inexact_significand.isSome

private theorem produced_status (hf : Format E N) (bits : Bits N) (o u i s v : Bool) :
    Returns (BinaryFloat_Produced E N bits o u i s v) ConvertStatus := by
  obtain ⟨r, hr, h⟩ := produced hf bits o u i s v
  exact ⟨r, hr, h.overflow, h.underflow, h.inexact, h.significand⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem narrow (x : UFloat 11 64) (rm : Rounding_Mode) (ftz om um : Bool) :
    Returns (UFloatRound x (context 8 32 rm ftz om um)) ConvertStatus := by
  have hr (a : Bits 53) (e : Int) (s : Runtime.Bit) (rc : Bits 2) :=
    round .single (w := 53) (by decide) a 1 (by decide) e s rc rm ftz om um
  unfold UFloatRound
  iterate 4 rw [assert_of_true (by decide), pure_bind]
  rw [ite_eq_right (by decide), ite_eq_left (by decide)]
  rw [nan_eq .double, ok_bind, infinite_eq .double, ok_bind]
  split
  · simp (disch := decide) only [assert_of_true, pure_bind, ok_bind, bit_eq, stdZero_eq_pure,
      stdAllOnes_eq_pure]
    split <;> apply produced_status .single
  · have hsig (c : Bool) :
        (if c then pure (0 : Int) else Std.Integer.Exp 2 52 : Result Int) =
          pure (if c then 0 else (2 ^ 52 : Int)) := by cases c <;> rfl
    simp (disch := decide) only [assert_of_true, hsig, pure_bind, bit_eq, ok_bind]
    cases rm <;>
      simp (config := { decide := true }) only [context, readInitialized, pure_bind, ↓reduceIte] <;>
      refine Returns.bind (hr _ _ _ _) (fun ⟨_, _, _, _, _⟩ _ => ?_) <;>
      simp (disch := decide) only [pure_bind, ok_bind, stdIsZero_eq_ok,
        requireSliceLow_bitVec_eq_pure] <;> apply produced_status .single

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem widen (x : UFloat 8 32) (rm : Rounding_Mode) (ftz om um : Bool) :
    Returns (UFloatRound x (context 11 64 rm ftz om um)) ConvertStatus := by
  unfold UFloatRound
  iterate 4 rw [assert_of_true (by decide), pure_bind]
  rw [ite_eq_right (by decide), ite_eq_right (by decide), assert_of_true (by decide), pure_bind]
  simp (disch := decide) only [assert_of_true, stdExp_two_eq_ok, stdIsZero_eq_ok, pure_bind,
    requireSliceLow_bitVec_eq_pure, requireSliceLow_int_eq_pure, ok_bind, Int.reduceSub,
    Int.reduceAdd, countLeadingZeroBits_run]
  repeat' first | exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩ | split
  rename_i hn
  let f : BitVec 23 := x.magnitude.extractLsb' 0 23
  have hne : f ≠ 0 := by simpa [f] using hn
  obtain ⟨hpos, hzeros⟩ := highestSetBit_of_ne_zero f hne
  have lo : 0 ≤ 22 - (leadingZeros f : Int) := by omega
  have hi : 0 ≤ 52 - (22 - (leadingZeros f : Int)) := by omega
  simp only [Int.reduceToNat] at *
  dsimp only [f] at lo hi
  simp only [stdExp_two_eq_ok _ lo, stdExp_two_eq_ok _ hi, ok_bind]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

private theorem converted_inexact (hf : Format E N) (u : UFloat E N) (hu : ConvertStatus u) :
    UFloatIsInexact u = .ok (u.inexact.getD false) := by
  cases hf <;>
    simp (disch := decide) only [UFloatIsInexact, assert_of_true, pure_bind, read_ok _ hu.inexact] <;>
    change (if u.inexact.getD false then (pure true : Result _) else pure false) = .ok (u.inexact.getD false) <;>
    cases u.inexact.getD false <;> rfl

theorem convert_lane (hs : Format E N) (hd : Format F M) (x : Bits N) (daz : Bool)
    (rm : Rounding_Mode) (ftz : Bool) (s : RamState)
    (hr : ∀ (u : UFloat E N) om um, Returns (UFloatRound u (context F M rm ftz om um)) ConvertStatus) :
    StateReturns s (FP.Convert x M daz rm ftz) (fun _ => True) := by
  have hE := format_exp hs
  have hF := format_exp hd
  subst E F
  simp only [FP.Convert, assert_of_true (format_size hs), assert_of_true (format_size hd), pure_bind]
  refine StateReturns.after (rounding_context hd s rm ftz) ?_
  refine StateReturns.bind (unpack hs s x daz) (fun u _ => ?_)
  refine StateReturns.bind (StateReturns.lifted s (hr u _ _)) (fun r h => ?_)
  simp only [lift_ok (pack_eq hd _), lift_ok (snan_eq hs _), lift_ok (subnormal_eq hs _),
    lift_ok (bit_eq _), read_ok _ h.overflow, read_ok _ h.underflow, read_ok _ h.significand,
    lift_ok (converted_inexact hd r h), pure_bind]
  refine StateReturns.after (m := X86.MXCSR.OM) (v := s.MXCSR.extractLsb' 10 1) rfl ?_
  refine StateReturns.after (m := X86.MXCSR.UM) (v := s.MXCSR.extractLsb' 11 1) rfl ?_
  split <;> exact ⟨_, rfl, trivial⟩

end X86Proofs.FloatTotal
