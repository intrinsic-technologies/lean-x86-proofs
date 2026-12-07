import X86Proofs.Core.FloatTotal.State

/-!
Ordered comparisons use the result of `UFloatCompare`. Both min/max helpers check that their
operands are ordered, a condition established by the SSE caller after handling NaNs.
-/

namespace X86Proofs.FloatTotal

open X86 X86.Machine X86.Helpers X86.Runtime
open scoped X86.Runtime.Syntax

def comparison {E N} (x y : UFloat E N) := (UFloatCompare x y).toOption.getD default

theorem comparison_eq (hf : Format E N) (x y : UFloat E N) :
    UFloatCompare x y = .ok (comparison x y) := by
  have ht : Total (UFloatCompare x y) := by
    have hx := nan_eq hf x
    have hy := nan_eq hf y
    cases hf <;>
      simp (disch := decide) only [UFloatCompare, assert_of_true, pure_bind, hx, hy, ok_bind] <;>
      repeat' first | exact ⟨_, rfl, trivial⟩ | split
  obtain ⟨v, hv, _⟩ := ht
  unfold comparison
  rw [hv]; rfl

theorem ordered_eq (hf : Format E N) (x y : UFloat E N) :
    UFloatOrdered x y = .ok (!nan x and !nan y) := by
  have hx := nan_eq hf x
  have hy := nan_eq hf y
  cases hf <;> simp (disch := decide) only [UFloatOrdered, assert_of_true, hx, hy, pure_bind, ok_bind] <;> rfl

theorem lt_eq (hf : Format E N) (x y : UFloat E N) :
    UFloatLessThan x y = .ok (comparison x y == .FPCompare_LESS) := by
  have hc := comparison_eq hf x y
  cases hf <;> simp (disch := decide) only [UFloatLessThan, assert_of_true, hc, pure_bind, ok_bind] <;> rfl

theorem gt_eq (hf : Format E N) (x y : UFloat E N) :
    UFloatGreaterThan x y = .ok (comparison x y == .FPCompare_GREATER) := by
  have hc := comparison_eq hf x y
  cases hf <;> simp (disch := decide) only [UFloatGreaterThan, assert_of_true, hc, pure_bind, ok_bind] <;> rfl

theorem mm_total (hf : Format E N) (x y : UFloat E N) (hx : nan x = false) (hy : nan y = false) :
    Total (UFloatMin x y) ∧ Total (UFloatMax x y) := by
  have ho := ordered_eq hf x y
  have hl := lt_eq hf x y
  have hg := gt_eq hf x y
  cases hf <;> constructor <;>
    simp (disch := decide) only [UFloatMin, UFloatMax, assert_of_true, ho, hl, hg, hx, hy,
      ok_bind, pure_bind] <;> exact ⟨_, rfl, trivial⟩

def equal (a : FloatCompare) :=
  (a == .FPCompare_EQUAL) || (a == .FPCompare_ZERO_GREATER) || (a == .FPCompare_ZERO_LESS)

theorem eq_eq (hf : Format E N) (x y : UFloat E N) :
    UFloatEqual x y = .ok (equal (comparison x y)) := by
  have hc := comparison_eq hf x y
  cases hf <;> simp (disch := decide) only [UFloatEqual, assert_of_true, hc, pure_bind, ok_bind] <;> rfl

theorem neq_eq (hf : Format E N) (x y : UFloat E N) :
    UFloatNotEqual x y = .ok (!equal (comparison x y)) := by
  have hc := eq_eq hf x y
  cases hf <;> simp (disch := decide) only [UFloatNotEqual, assert_of_true, hc, pure_bind, ok_bind] <;> rfl

theorem le_eq (hf : Format E N) (x y : UFloat E N) :
    UFloatLessEqual x y = .ok ((comparison x y == .FPCompare_LESS) or equal (comparison x y)) := by
  have he := eq_eq hf x y
  have hl := lt_eq hf x y
  cases hf <;> simp (disch := decide) only [UFloatLessEqual, assert_of_true, he, hl, pure_bind, ok_bind] <;> rfl

theorem ge_eq (hf : Format E N) (x y : UFloat E N) :
    UFloatGreaterEqual x y = .ok ((comparison x y == .FPCompare_GREATER) or equal (comparison x y)) := by
  have he := eq_eq hf x y
  have hg := gt_eq hf x y
  cases hf <;> simp (disch := decide) only [UFloatGreaterEqual, assert_of_true, he, hg, pure_bind, ok_bind] <;> rfl

end X86Proofs.FloatTotal
