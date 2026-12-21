import X86Proofs.Refine.Store

/-!
# A store inside a region, by its offset

`InRegion ⟨b.toNat, len⟩ a n` for `a = b + k` with `k.toNat + n ≤ len`, from the region's bound
below 4 GiB (`Readable.low`): no `omega` per store. `x86_refine`'s frame proof (`frameProof?`,
with the engine `rust`) proves a store's `InRegions` side goal so, a literal offset decided, where
its address and a region hypothesis's share a base; the kernel checks one small term per store
rather than an `omega` proof.
-/

namespace X86Proofs.Refine

open Prelude

theorem InRegion.of_base {a b k : BitVec 64} {n len : Nat} (hlow : b.toNat + len ≤ 2 ^ 32)
    (ha : a = b + k) (hk : k.toNat + n ≤ len) : InRegion ⟨b.toNat, len⟩ a n := by
  subst ha
  have hb := b.isLt
  have hk' := k.isLt
  have : (b + k).toNat = b.toNat + k.toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  simp only [InRegion]
  omega

/-- The bytes inside region `r`, one of `regions`. -/
theorem InRegions.of_mem_inRegion {r : MemoryRegion} {regions : List MemoryRegion} {a : BitVec 64}
    {n : Nat} (hr : r ∈ regions) (h : InRegion r a n) : InRegions regions a n :=
  ⟨r, hr, h⟩

end X86Proofs.Refine
