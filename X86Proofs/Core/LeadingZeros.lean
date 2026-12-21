import X86Proofs.Core.Bits

set_option autoImplicit false

namespace X86Proofs

open X86 X86.Helpers X86.Runtime

private theorem highestBit {k : Nat} (x : BitVec k) {n : Nat} (bound : x.toNat<2^n) :
    (List.range n).reverse.find? x.getLsbD =
      if x.toNat=0 then none else some x.toNat.log2 := by
  induction n with
  | zero =>
    rw [Nat.pow_zero] at bound
    simp [show x.toNat=0 by omega]
  | succ n ih =>
    rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,List.find?_cons]
    by_cases low : x.toNat<2^n
    · rw [show x.getLsbD n=false from Nat.testBit_lt_two_pow low]
      exact ih low
    have nz : x.toNat≠0 := by have := Nat.two_pow_pos n; omega
    have hi := (Nat.log2_lt nz).mpr bound
    have eq : x.toNat.log2=n := by
      have h := (Nat.le_log2 nz).mpr (Nat.le_of_not_gt low)
      omega
    rw [show x.getLsbD n=true by
          change x.toNat.testBit n = true
          rw [←eq]
          exact Nat.testBit_log2 nz, ite_eq_right nz, eq]

theorem leadingZeros_log2 {n : Nat} (x : BitVec n) :
    leadingZeros x=if x.toNat=0 then n else n-1-x.toNat.log2 := by
  have range : (List.range n).map (fun i => n-1-i)=(List.range n).reverse := by
    simpa [List.range_eq_range'] using (List.reverse_range' (s:=0) (n:=n)).symm
  unfold leadingZeros highestSetBit?
  rw [range,highestBit x x.isLt]
  by_cases h : x.toNat=0 <;> simp [h]

def countLeading {width : Int} (x : Bits width) : Except (Runtime.Error Empty) Int :=
  if 0≤width then
    .ok (if x.toNat=0 then width.toNat else width.toNat-1-x.toNat.log2 : Nat)
  else Std.Bits.Count_Leading_Zero_Bits x

theorem countLeading_eq {width : Int} (x : Bits width) :
    Std.Bits.Count_Leading_Zero_Bits x=countLeading x := by
  unfold countLeading
  split
  · rename_i h
    obtain ⟨w,rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [countLeadingZeroBits_run w x,leadingZeros_log2]
    rfl
  · rfl

end X86Proofs
