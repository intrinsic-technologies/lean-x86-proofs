import X86Proofs.Instructions.Cmp.Operation
import X86Proofs.Lift.Rep
import X86Proofs.Program.ReadWrite.Store

/-!
# Copies and fills, byte by byte, and joined

What `memcpy` and `memset` contracts need of `memCopy` and `memFill` (`X86Proofs/Lift/Rep.lean`),
the memories a `rep movs` and a `rep stos` leave, from the bytes of the result
(`memCopy_getElem?_inside`, `memCopy_getElem?_outside` and `memFill`'s, in `Lift/Rep.lean`, which
alone unfolds the two): two copies or fills one after the other over adjacent ranges as one
(`memCopy_memCopy`, `memFill_memFill`), and loads apart from them (`loadOk_memCopy`,
`memLoad_memCopy`, and `memFill`'s). A fill of quadwords that repeat one
byte is a fill of that byte (`memFill_broadcast`), the quadword `0x0101010101010101` times the byte
as compilers write `memset`'s, whose low byte is the byte (`broadcast_byte_low`).

A range here does not wrap around 2^64 (`dst.toNat + n ≤ 2 ^ 64`); the contracts ask for ranges below
4 GiB, which gives it.
-/

namespace X86Proofs.UserProofs

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift

/-- A byte of RAM is its entry, or 0 where there is none. -/
theorem memByte_ram (m : Ram) (x : BitVec 64) : memByte m x = (m[x]?).getD 0 := rfl

/-- Two memories that agree on the `n` bytes from `dst` and at every address outside them are
equal. -/
theorem ram_ext_range {m m' : Ram} (dst : BitVec 64) (n : Nat)
    (hin : ∀ i < n, m[dst + BitVec.ofNat 64 i]? = m'[dst + BitVec.ofNat 64 i]?)
    (hout : ∀ x, (∀ i < n, dst + BitVec.ofNat 64 i ≠ x) → m[x]? = m'[x]?) : m = m' := by
  apply Std.ExtHashMap.ext_getElem?
  intro x
  by_cases h : (x - dst).toNat < n
  · have hx : x = dst + BitVec.ofNat 64 (x - dst).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      bv_omega
    rw [hx]
    exact hin _ h
  · apply hout
    intro i hi he
    apply h
    subst he
    have : dst + BitVec.ofNat 64 i - dst = BitVec.ofNat 64 i := by bv_omega
    rw [this, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

/-- `dst + i + j` is `dst + (i + j)`. -/
theorem add_ofNat_add (dst : BitVec 64) (i j : Nat) :
    dst + BitVec.ofNat 64 i + BitVec.ofNat 64 j = dst + BitVec.ofNat 64 (i + j) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

/-- Two offsets from one address below `2 ^ 64` are different addresses if they are different. -/
theorem add_ofNat_ne (dst : BitVec 64) {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64)
    (h : i ≠ j) : dst + BitVec.ofNat 64 i ≠ dst + BitVec.ofNat 64 j :=
  fun he => h (add_ofNat_inj dst hj hi he)

/-- Two copies one after the other, of `a` and then `b` bytes from where the first stopped, are one
copy of `a + b` bytes, when the source and the destination are apart and neither wraps. -/
theorem memCopy_memCopy (mem : Ram) (dst src : BitVec 64) (a b : Nat)
    (hdst : dst.toNat + (a + b) ≤ 2 ^ 64) (hsrc : src.toNat + (a + b) ≤ 2 ^ 64)
    (hdisj : src.toNat + (a + b) ≤ dst.toNat ∨ dst.toNat + (a + b) ≤ src.toNat) :
    memCopy (memCopy mem dst src a) (dst + BitVec.ofNat 64 a) (src + BitVec.ofNat 64 a) b =
      memCopy mem dst src (a + b) := by
  apply ram_ext_range dst (a + b)
  · intro i hi
    rw [memCopy_getElem?_inside mem dst src (by omega) hi]
    by_cases hia : i < a
    · rw [memCopy_getElem?_outside, memCopy_getElem?_inside mem dst src (by omega) hia]
      intro j hj
      rw [add_ofNat_add]
      exact add_ofNat_ne dst (by omega) (by omega) (by omega)
    · obtain ⟨j, rfl⟩ : ∃ j, i = a + j := ⟨i - a, by omega⟩
      rw [← add_ofNat_add, memCopy_getElem?_inside _ _ _ (by omega) (by omega), add_ofNat_add,
        memByte_ram, memByte_ram, memCopy_getElem?_outside]
      intro k hk he
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (a := k) (by omega), Nat.mod_eq_of_lt (a := a + j) (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
  · intro x hx
    rw [memCopy_getElem?_outside, memCopy_getElem?_outside, memCopy_getElem?_outside _ _ _ _ hx]
    · intro i hi
      exact hx i (by omega)
    · intro j hj
      rw [add_ofNat_add]
      exact hx _ (by omega)

/-- Two byte fills one after the other, of `a` and then `b` bytes from where the first stopped,
are one fill of `a + b` bytes, when the range does not wrap. -/
theorem memFill_memFill (mem : Ram) (dst : BitVec 64) (c : BitVec 8) (a b : Nat)
    (hdst : dst.toNat + (a + b) ≤ 2 ^ 64) :
    memFill (memFill mem dst c a) (dst + BitVec.ofNat 64 a) c b = memFill mem dst c (a + b) := by
  apply ram_ext_range dst (a + b)
  · intro i hi
    rw [memFill_getElem?_inside mem dst c (by omega) hi]
    by_cases hia : i < a
    · rw [memFill_getElem?_outside_of_bytes (by decide),
        memFill_getElem?_inside mem dst c (by omega) hia]
      intro j hj
      rw [add_ofNat_add]
      exact add_ofNat_ne dst (by omega) (by omega) (by omega)
    · obtain ⟨j, rfl⟩ : ∃ j, i = a + j := ⟨i - a, by omega⟩
      rw [← add_ofNat_add, memFill_getElem?_inside _ _ _ (by omega) (by omega)]
  · intro x hx
    rw [memFill_getElem?_outside_of_bytes (by decide),
      memFill_getElem?_outside_of_bytes (by decide),
      memFill_getElem?_outside_of_bytes (by decide) _ _ _ _ fun i hi => hx i (by omega)]
    · intro i hi
      exact hx i (by omega)
    · intro j hj
      rw [add_ofNat_add]
      exact hx _ (by omega)

/-- Each of the eight bytes of `0x0101010101010101` times a byte, as numbers. -/
theorem broadcast_nat :
    ∀ a < 2 ^ 8, ∀ k < 8, 72340172838076673 * a / 2 ^ (8 * k) % 2 ^ 8 = a := by
  decide +kernel

/-- Each of the eight bytes of `0x0101010101010101` times a byte is the byte. -/
theorem broadcast_storedByte (c : BitVec 8) {k : Nat} (hk : k < 8) :
    storedByte (72340172838076673 * c.setWidth 64) k = UInt8.ofBitVec c := by
  apply UInt8.toNat_inj.mp
  have hc := c.isLt
  have hK : (72340172838076673 : BitVec 64).toNat = 72340172838076673 := rfl
  simp only [storedByte, UInt8.toNat_ofNat', UInt8.toNat_ofBitVec, BitVec.toNat_mul,
    BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow, hK]
  rw [Nat.mod_eq_of_lt (a := c.toNat) (by omega),
    Nat.mod_eq_of_lt (a := 72340172838076673 * c.toNat) (by omega)]
  exact broadcast_nat _ hc k hk

/-- A fill of `q` quadwords `0x0101010101010101 * c`, the byte `c` eight times, is a fill of
`8 * q` bytes `c`, when the range does not wrap. -/
theorem memFill_broadcast (mem : Ram) (dst : BitVec 64) (c : BitVec 8) (q : Nat)
    (hdst : dst.toNat + 8 * q ≤ 2 ^ 64) :
    memFill mem dst (72340172838076673 * c.setWidth 64) q = memFill mem dst c (8 * q) := by
  apply ram_ext_range dst (8 * q)
  · intro i hi
    rw [memFill_getElem?_inside mem dst c (by omega) hi,
      memFill_getElem?_of_lt _ _ _ (by omega) (by omega),
      storedByte_replicate _ (by decide) q i (by omega), broadcast_storedByte c (by omega)]
  · intro x hx
    rw [memFill_getElem?_outside_of_bytes (by decide) _ _ _ _ fun i hi => hx i (by omega),
      memFill_getElem?_outside_of_bytes (by decide)]
    intro i hi
    exact hx i (by omega)

/-- The low byte of `0x0101010101010101` times a byte is the byte. -/
theorem broadcast_byte_low (c : BitVec 8) :
    (72340172838076673 * c.setWidth 64).setWidth 8 = c := by
  apply BitVec.eq_of_toNat_eq
  have h := congrArg UInt8.toNat (broadcast_storedByte c (k := 0) (by decide))
  simp only [storedByte, Nat.mul_zero, Nat.shiftRight_zero, UInt8.toNat_ofNat',
    UInt8.toNat_ofBitVec] at h
  rw [BitVec.toNat_setWidth]
  exact h

/-- A load apart from a copy's destination is as before it: present. -/
theorem loadOk_memCopy {mem : Ram} {dst src a : BitVec 64} {n len : Nat} (h : LoadOk mem a len)
    (hap : RangeApart dst n a len) : LoadOk (memCopy mem dst src n) a len :=
  ⟨h.low, fun i hi => by
    rw [memCopy_getElem?_outside]
    · exact h.present i hi
    · intro k hk
      exact hap k hk i hi⟩

/-- A quadword load apart from a copy's destination reads what it did before. -/
theorem memLoad_memCopy {mem : Ram} {dst src a : BitVec 64} {n : Nat}
    (hap : RangeApart dst n a 8) : memLoad (memCopy mem dst src n) a 64 = memLoad mem a 64 := by
  rw [memCopy_eq_memStore]
  exact memLoad_memStore_of_rangeApart mem dst a _ 64 (by simpa using hap)

/-- A load apart from a byte fill's destination is as before it: present. -/
theorem loadOk_memFill {mem : Ram} {dst a : BitVec 64} {c : BitVec 8} {n len : Nat}
    (h : LoadOk mem a len) (hap : RangeApart dst n a len) : LoadOk (memFill mem dst c n) a len :=
  ⟨h.low, fun i hi => by
    rw [memFill_getElem?_outside_of_bytes (by decide)]
    · exact h.present i hi
    · intro k hk
      exact hap k (by omega) i hi⟩

/-- A quadword load apart from a byte fill's destination reads what it did before. -/
theorem memLoad_memFill {mem : Ram} {dst a : BitVec 64} {c : BitVec 8} {n : Nat}
    (hap : RangeApart dst n a 8) : memLoad (memFill mem dst c n) a 64 = memLoad mem a 64 := by
  rw [memFill_eq_memStore]
  exact memLoad_memStore_of_rangeApart mem dst a _ 64 (by simpa using hap)

/-- The head that `memcpy` and `memset` store byte by byte (`cmp`, `cmovb`: `n`, or `d`, the
distance to the destination's next multiple of 8, when that is at most `n`) is at most `n`. -/
theorem head_le (n d : BitVec 64) :
    (if (cmpSpec n d).CF = true then n else d).toNat ≤ n.toNat := by
  have hcf : (cmpSpec n d).CF = decide (n.toNat < d.toNat) := rfl
  split
  · exact Nat.le_refl _
  · rename_i h
    rw [hcf] at h
    simp only [decide_eq_true_eq, Nat.not_lt] at h
    exact h

/-- A head of `h` bytes, the quadwords after it (`(n - h) >>> 3`) and the tail (the low three bits
of `n - h`) make up the `n` bytes. -/
theorem head_quads_tail {n h : BitVec 64} (hh : h.toNat ≤ n.toNat) :
    h.toNat + 8 * ((n - h) >>> 3).toNat +
      (BitVec.setWidth 64 (BitVec.setWidth 32 (n - h) &&& 7)).toNat = n.toNat := by
  have h7 : (7 : BitVec 32).toNat = 2 ^ 3 - 1 := rfl
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_sub_of_le (BitVec.le_def.mpr hh), h7,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- An offset from an address that does not wrap, as a number. -/
theorem toNat_add_ofNat (a : BitVec 64) {i : Nat} (h : a.toNat + i < 2 ^ 64) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt h]

end X86Proofs.UserProofs
