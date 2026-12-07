import X86Proofs.Lift.Rep
import X86Proofs.Program.ReadWrite.LE
import X86Proofs.Refine.Lemma.Frames

/-!
# Copies, fills and loads, as bytes

The memories a `rep movs` and a `rep stos` leave (`memCopy`, `memFill`, `Lift/Rep.lean`), and a
load, stated as bytes: byte windows (`Bytes`, `Program/ReadWrite/Bytes.lean`) and lean-x86's
regions' bytes (`Prelude.MemoryRegion.HasBytes`), as a specification states a buffer.

- **Copies.** `Bytes.memCopy`: after a copy of `n` bytes, the destination holds the source's
  window; `Bytes.memCopy_apart`, a window apart from the destination is kept. `HasBytes.memCopy`:
  the same for a region's bytes.
- **Fills.** `Bytes.memFill`: after a fill of `n` bytes `c`, the destination holds `c` `n` times
  (`Bytes.memFill_of_bytes`: of `n` elements of whole bytes, `rep stosq`'s and `rep stosd`'s, each
  byte the element's at its offset in the element);
  `Bytes.memFill_apart`; `HasBytes.memFill`, the region's bytes `ByteArray.replicate`-like
  (`fillBytes n b`).
- **Nothing copied or filled.** `memCopy_zero`, `memFill_zero`: a count of 0 leaves the memory as
  it was.
- **Regions.** `Readable.memCopy`, `Writable.memCopy`, `Readable.memFill`, `Writable.memFill`: a
  region readable or writable (`Refine/Store.lean`) is so after a copy or a fill, wherever it
  writes.
- **Guards.** The bare machine's whole-loop equations use `RepMovsOk` and `RepStosOk` when the
  count is nonzero. With DF clear, `RepStosOk.of_regions` needs a writable destination apart from
  the instruction. `RepMovsOk.of_regions` also needs a readable source apart from the destination.
  Their `of_byteRegions` forms take the byte length directly. LinuxUser lifts one iteration per
  step and permits either direction for `rep movsb` (`LinuxUserProofs/Lift/Eval.lean`).
  `LoadOk.memStore` and `StoreOk.memStore` carry a guard through any store. `StoreOk.loadOk`
  gives the load guard for the same bytes.
- **Loads.** `HasBytes.memLoad_leNat`: `8 * k` bits at `off` bytes into a region with bytes, as the
  little-endian number of those bytes (`leNat`, `Program/ReadWrite/LE.lean`).
- **Fields.** `Refine.Field.memCopy`: a field (`Refine/Field.lean`) across a copy whose bytes miss
  its read regions, what `x86_refine` carries a `.field` atom through a copy by (`fieldOn`).

A byte window of length `len ≤ 2 ^ 64` has distinct 64-bit addresses for all offsets `i < len`,
even when the window wraps through address zero. The bare-machine region guards
(`Refine.Readable` and `Refine.Writable`) require `base.toNat + len ≤ 2 ^ 32`, so their windows
stay below 4 GiB. The proofs use the byte lemmas in `Lift/Rep.lean` (`memCopy_getElem?_inside`,
…) for the two opaque operations (`tools/lint/unfold_opaque.py`).
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86Proofs.Lift

variable {mem : Ram}

/-! ### Copies -/

/-- **After a copy** of `n` bytes from `src` to `dst`, the destination holds the source's window
(as it was before the copy). -/
theorem Bytes.memCopy {src : BitVec 64} {n : Nat} {f : Nat → UInt8} (h : Bytes mem src n f)
    (dst : BitVec 64) (hn : n ≤ 2 ^ 64) : Bytes (Lift.memCopy mem dst src n) dst n f := by
  intro i hi
  rw [memCopy_getElem?_inside mem dst src hn hi]
  change some ((mem[src + BitVec.ofNat 64 i]?).getD 0) = some (f i)
  rw [h i hi]
  rfl

/-- A window apart from a copy's destination is kept by it. -/
theorem Bytes.memCopy_apart {a : BitVec 64} {len : Nat} {f : Nat → UInt8} (h : Bytes mem a len f)
    (dst src : BitVec 64) {n : Nat} (hap : RangeApart dst n a len) :
    Bytes (Lift.memCopy mem dst src n) a len f := by
  rw [memCopy_eq_memStore]
  exact h.store_disjoint dst _ (by rwa [Nat.mul_div_cancel_left _ (by decide)])

/-- A copy of no byte leaves the memory as it was. -/
theorem memCopy_zero (mem : Ram) (dst src : BitVec 64) : Lift.memCopy mem dst src 0 = mem :=
  Std.ExtHashMap.ext_getElem? fun x =>
    memCopy_getElem?_outside mem dst src x fun _ hi => absurd hi (Nat.not_lt_zero _)

/-! ### Fills -/

/-- **After a fill** of `n` bytes `c` from `dst`, the destination holds `c` `n` times. -/
theorem Bytes.memFill (dst : BitVec 64) (c : BitVec 8) {n : Nat} (hn : n ≤ 2 ^ 64) :
    Bytes (Lift.memFill mem dst c n) dst n (fun _ => UInt8.ofBitVec c) :=
  fun _ hi => memFill_getElem?_inside mem dst c hn hi

/-- A window apart from a fill's destination (the `w / 8 * n` bytes of `n` copies of `v`) is kept
by it. -/
theorem Bytes.memFill_apart {a : BitVec 64} {len : Nat} {f : Nat → UInt8} (h : Bytes mem a len f)
    (dst : BitVec 64) {w : Nat} (v : BitVec w) (hw : w % 8 = 0) {n : Nat}
    (hap : RangeApart dst (w / 8 * n) a len) : Bytes (Lift.memFill mem dst v n) a len f := by
  rw [memFill_eq_memStore]
  refine h.store_disjoint dst _ ?_
  obtain ⟨k, rfl⟩ : ∃ k, w = 8 * k := ⟨w / 8, by omega⟩
  rw [Nat.mul_div_cancel_left _ (by decide)] at hap
  rwa [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]

/-- **After a fill of elements of whole bytes** (`rep stosd`'s doublewords, `rep stosq`'s
quadwords): `n` copies of `v` from `dst` leave, at byte `i` of the destination, the byte of `v` at
its offset `i % (w / 8)` in the element. The bound `w / 8 * n ≤ 2 ^ 64` allows a fill to wrap.
For example, filling one 16-bit `0x1234` at `2 ^ 64 - 1` puts `0x12` at address zero. -/
theorem Bytes.memFill_of_bytes (dst : BitVec 64) {w : Nat} (v : BitVec w) (hw : w % 8 = 0)
    {n : Nat} (hn : w / 8 * n ≤ 2 ^ 64) :
    Bytes (Lift.memFill mem dst v n) dst (w / 8 * n) (fun i => storedByte v (i % (w / 8))) := by
  have hbytes : w * n / 8 = w / 8 * n := by
    obtain ⟨k, rfl⟩ : ∃ k, w = 8 * k := ⟨w / 8, by omega⟩
    rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
  intro i hi
  rw [memFill_getElem?_of_lt mem dst v (by omega) (by omega),
    storedByte_replicate v hw n i (by omega)]

/-- A fill of no element leaves the memory as it was. -/
theorem memFill_zero {w : Nat} (mem : Ram) (dst : BitVec 64) (v : BitVec w) :
    Lift.memFill mem dst v 0 = mem :=
  Std.ExtHashMap.ext_getElem? fun x =>
    memFill_getElem?_outside mem dst v x fun i hi => by
      rw [Nat.mul_zero, Nat.zero_div] at hi
      exact absurd hi (Nat.not_lt_zero i)

/-! ### Regions through a copy or a fill -/

/-- A region readable before a copy is readable after it, wherever the copy writes: a copy keeps
every byte present. -/
theorem Refine.Readable.memCopy {a : BitVec 64} {len : Nat} (h : Refine.Readable mem a len)
    (dst src : BitVec 64) (n : Nat) : Refine.Readable (Lift.memCopy mem dst src n) a len :=
  ⟨h.low, fun i hi => memCopy_isSome mem dst src n _ (h.present i hi)⟩

/-- A region writable before a copy is writable after it. -/
theorem Refine.Writable.memCopy {code : CodeMap} {a : BitVec 64} {len : Nat}
    (h : Refine.Writable code mem a len) (dst src : BitVec 64) (n : Nat) :
    Refine.Writable code (Lift.memCopy mem dst src n) a len :=
  ⟨h.readable.memCopy dst src n, h.tables, h.notCode⟩

/-- A region readable before a fill is readable after it, wherever the fill writes. -/
theorem Refine.Readable.memFill {a : BitVec 64} {len : Nat} (h : Refine.Readable mem a len)
    (dst : BitVec 64) {w : Nat} (v : BitVec w) (n : Nat) :
    Refine.Readable (Lift.memFill mem dst v n) a len :=
  ⟨h.low, fun i hi => memFill_isSome mem dst v n _ (h.present i hi)⟩

/-- A region writable before a fill is writable after it. -/
theorem Refine.Writable.memFill {code : CodeMap} {a : BitVec 64} {len : Nat}
    (h : Refine.Writable code mem a len) (dst : BitVec 64) {w : Nat} (v : BitVec w) (n : Nat) :
    Refine.Writable code (Lift.memFill mem dst v n) a len :=
  ⟨h.readable.memFill dst v n, h.tables, h.notCode⟩

/-! ### Guards: of `rep movs` and `rep stos` from regions, of a load and a store after a store -/

section Guards

variable {code : CodeMap} {df : BitVec 1} {src dst count p : BitVec 64} {size codeLen : Nat}

/-- **The guard of a `rep movs`** of `count` elements of `size` bytes, as a step equation states it
(`RepMovsOk`): DF clear, the source readable, the destination writable, the two apart, and the
destination apart from the instruction (the `codeLen` bytes at `p`). -/
theorem Lift.RepMovsOk.of_regions (hdf : df = 0)
    (hr : Refine.Readable mem src (size * count.toNat))
    (hw : Refine.Writable code mem dst (size * count.toNat))
    (hd : src.toNat + size * count.toNat ≤ dst.toNat ∨ dst.toNat + size * count.toNat ≤ src.toNat)
    (hap : RangeApart dst (size * count.toNat) p codeLen) :
    RepMovsOk code mem df src dst count size p codeLen :=
  ⟨hdf, hr.low, hw.readable.low, hr.present, hw.readable.present, hd, hw.tables, hap, hw.notCode⟩

/-- **The guard of a `rep stos`** of `count` elements of `size` bytes (`RepStosOk`): DF clear, the
destination writable and apart from the instruction. -/
theorem Lift.RepStosOk.of_regions (hdf : df = 0)
    (hw : Refine.Writable code mem dst (size * count.toNat))
    (hap : RangeApart dst (size * count.toNat) p codeLen) :
    RepStosOk code mem df dst count size p codeLen :=
  ⟨hdf, hw.readable.low, hw.readable.present, hw.tables, hap, hw.notCode⟩

/-- `RepMovsOk.of_regions` for bytes (`rep movsb`), the length as it is (`count.toNat`, not
`1 * count.toNat`). -/
theorem Lift.RepMovsOk.of_byteRegions (hdf : df = 0) (hr : Refine.Readable mem src count.toNat)
    (hw : Refine.Writable code mem dst count.toNat)
    (hd : src.toNat + count.toNat ≤ dst.toNat ∨ dst.toNat + count.toNat ≤ src.toNat)
    (hap : RangeApart dst count.toNat p codeLen) :
    RepMovsOk code mem df src dst count 1 p codeLen := by
  refine Lift.RepMovsOk.of_regions hdf ?_ ?_ ?_ ?_ <;> rw [Nat.one_mul] <;> assumption

/-- `RepStosOk.of_regions` for bytes (`rep stosb`), the length as it is. -/
theorem Lift.RepStosOk.of_byteRegions (hdf : df = 0)
    (hw : Refine.Writable code mem dst count.toNat)
    (hap : RangeApart dst count.toNat p codeLen) :
    RepStosOk code mem df dst count 1 p codeLen := by
  refine Lift.RepStosOk.of_regions hdf ?_ ?_ <;> rw [Nat.one_mul] <;> assumption

/-- A load's guard holds after any store: a store keeps every byte present. -/
theorem Lift.LoadOk.memStore {a : BitVec 64} {len : Nat} (h : LoadOk mem a len) (b : BitVec 64)
    {w : Nat} (v : BitVec w) : LoadOk (memStore mem b v) a len :=
  ⟨h.low, fun i hi => memStore_isSome mem b v _ (h.present i hi)⟩

/-- A store's guard holds after any other store. -/
theorem Lift.StoreOk.memStore {a : BitVec 64} {len : Nat}
    (h : StoreOk code mem a len p codeLen) (b : BitVec 64) {w : Nat} (v : BitVec w) :
    StoreOk code (memStore mem b v) a len p codeLen :=
  ⟨h.low, fun i hi => memStore_isSome mem b v _ (h.present i hi), h.tables, h.apart, h.notCode⟩

/-- The bytes a store may write can be loaded. -/
theorem Lift.StoreOk.loadOk {a : BitVec 64} {len : Nat} (h : StoreOk code mem a len p codeLen) :
    LoadOk mem a len :=
  ⟨h.low, h.present⟩

end Guards

/-! ### Fields -/

/-- **A field across a copy** whose `len` bytes at `dst` miss each of its read regions:
`Field.memStore` of the copy's store form, what `x86_refine` carries a `.field` atom through a copy
by (`fieldOn`; a copy is opaque, to the kernel too). -/
theorem Refine.Field.memCopy (F : Refine.Field) {m : Ram} (h : F.holds m) (dst src : BitVec 64)
    {len : Nat} (hmiss : Refine.ReadsMiss F.reads dst len) :
    F.holds (Lift.memCopy m dst src len) := by
  rw [memCopy_eq_memStore]
  exact F.memStore h _ (by rwa [Nat.mul_div_cancel_left _ (by decide : 0 < 8)])

/-- `n` bytes `b`. -/
def fillBytes (n : Nat) (b : UInt8) : ByteArray := ⟨Array.replicate n b⟩

/-- `fillBytes n b` has `n` bytes. -/
@[simp] theorem fillBytes_size (n : Nat) (b : UInt8) : (fillBytes n b).size = n :=
  Array.size_replicate

/-- Every byte of `fillBytes n b` is `b`. -/
@[simp] theorem fillBytes_getElem (n : Nat) (b : UInt8) {i : Nat} (hi : i < (fillBytes n b).size) :
    (fillBytes n b)[i] = b := by
  rw [ByteArray.getElem_eq_getElem_data]
  exact Array.getElem_replicate _

end X86Proofs

namespace Prelude.MemoryRegion.HasBytes

open X86 X86.Machine X86Proofs X86Proofs.Lift

/-- A copy from a non-wrapping source region gives the destination the same bytes, even when the
destination wraps through address zero. -/
theorem memCopy {mem : Ram} {src : BitVec 64} {bytes : ByteArray}
    (h : (⟨src.toNat, bytes.size⟩ : MemoryRegion).HasBytes mem bytes) (dst : BitVec 64)
    (hsrc : src.toNat + bytes.size ≤ 2 ^ 64) :
    (⟨dst.toNat, bytes.size⟩ : MemoryRegion).HasBytes (Lift.memCopy mem dst src bytes.size)
      bytes := by
  have hs : Bytes mem (BitVec.ofNat 64 src.toNat) bytes.size
      (fun i => if hi : i < bytes.size then bytes[i] else 0) := Bytes.of_hasBytes h
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hs
  exact (hs.memCopy dst (by omega)).hasBytes fun i hi => by simp only [hi, ↓reduceDIte]

/-- A fill leaves `n` copies of byte `c` at `dst`, even when the region wraps through address zero. -/
theorem memFill {mem : Ram} (dst : BitVec 64) (c : BitVec 8) {n : Nat} (hn : n ≤ 2 ^ 64) :
    (⟨dst.toNat, (fillBytes n (UInt8.ofBitVec c)).size⟩ : MemoryRegion).HasBytes
      (Lift.memFill mem dst c n) (fillBytes n (UInt8.ofBitVec c)) := by
  refine Bytes.hasBytes ?_ fun i hi => (fillBytes_getElem n _ hi).symm
  rw [fillBytes_size]
  exact Bytes.memFill dst c hn

/-- **A load from a region's bytes**: `8 * k` bits at `off` bytes into the region at `a` with
`bytes`, inside them, are the little-endian number of bytes `off` to `off + k - 1`. -/
theorem memLoad_leNat {mem : Ram} {a : BitVec 64} {bytes : ByteArray}
    (h : (⟨a.toNat, bytes.size⟩ : MemoryRegion).HasBytes mem bytes) {off k : Nat}
    (hk : off + k ≤ bytes.size) :
    X86Proofs.memLoad mem (a + BitVec.ofNat 64 off) (8 * k) = BitVec.ofNat (8 * k)
      (leNat k fun i => if hi : off + i < bytes.size then bytes[off + i] else 0) := by
  have hs : Bytes mem (BitVec.ofNat 64 a.toNat) bytes.size
      (fun i => if hi : i < bytes.size then bytes[i] else 0) := Bytes.of_hasBytes h
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hs
  exact (hs.sub off k hk).memLoad_leNat

end Prelude.MemoryRegion.HasBytes
