import X86Proofs.Refine.Lemma.Region

/-!
# A statement's output in the final memory

A routine statement reads its output from the final state's memory with lean-x86's terms: the
bytes of a region (`readRegion`) or a
64-bit word (`MemoryRegion.Word64At`). A contract states it of the VM's output store, which
`ThreadRetRel.store` makes the final memory, as bytes (`MemoryRegion.HasBytes`, or a layout's
words through `Refine.WordsAt.hasBytes`, `Refine/Lemma/Region.lean`) or as a load (`memLoad`).
This file turns the second into the first:

- `readRegion`, the statements' reader with the same body, so that `readRegion_of_hasBytes`, a
  region holding bytes read as them, closes a goal about a statement's own `readRegion` (and its
  `readOutput`, which unfolds to it);
- `readBytes`, another source-level reader, which returns a `Vector` of the
  region's size, and `readBytes_of_hasBytes`, its counterpart;
- `Refine.word64At_of_memLoad`: a 64-bit load of 8 present bytes below 4 GiB as their `Word64At`;
- `Refine.RamWriteFrame.allocated`: a region present at a call is present at its return.
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess Prelude

/-- Reads the bytes of `region` from final memory in address order; fails at a missing byte.
A statement's `readRegion` has the same body, so it unfolds to this one. -/
def readRegion (final : RamState) (region : MemoryRegion) : Except Fault ByteArray :=
  (List.range region.size).foldlM (init := ByteArray.empty) fun bytes offset =>
    let address := BitVec.ofNat 64 (region.start + offset)
    match final.external[address]? with
    | some byte => .ok (bytes.push byte)
    | none => .error (.unmappedMemory address)

/-- A fold over the first `k` offsets that pushes byte `i` of `bytes` at offset `i` gives the
first `k` bytes. -/
private theorem foldlM_range_push {bytes : ByteArray}
    {f : ByteArray → Nat → Except Fault ByteArray}
    (hf : ∀ acc i (hi : i < bytes.size), f acc i = .ok (acc.push bytes[i])) :
    ∀ k ≤ bytes.size,
      (List.range k).foldlM f ByteArray.empty = .ok ⟨(bytes.data.toList.take k).toArray⟩
  | 0, _ => rfl
  | k + 1, hk => by
    rw [List.range_succ, List.foldlM_append, foldlM_range_push hf k (by omega)]
    change (f ⟨(bytes.data.toList.take k).toArray⟩ k >>= fun b => pure b) = _
    rw [hf _ k hk]
    have hk' : k < bytes.data.toList.length := by
      rw [Array.length_toList]
      exact hk
    change Except.ok (ByteArray.mk ((bytes.data.toList.take k).toArray.push bytes.data[k])) = _
    rw [List.push_toArray, List.take_add_one, List.getElem?_eq_getElem hk', Array.getElem_toList]
    rfl

/-- **A region holding `bytes` reads as them** (`readRegion`), in the final memory. -/
theorem readRegion_of_hasBytes {final : RamState} {region : MemoryRegion} {bytes : ByteArray}
    (h : region.HasBytes final.external bytes) : readRegion final region = .ok bytes := by
  obtain ⟨hsize, hb⟩ := h
  replace hsize : bytes.size = region.size := hsize
  unfold readRegion
  rw [← hsize, foldlM_range_push (fun acc i hi => ?_) _ (Nat.le_refl _)]
  · rw [List.take_of_length_le (l := bytes.data.toList) (i := bytes.size)
      (Nat.le_of_eq Array.length_toList)]
  · have hbi : final.external[BitVec.ofNat 64 (region.start + i)]? = some bytes[i] :=
      hb ⟨i, hi⟩
    dsimp only
    rw [hbi]

/-- Reads the bytes of `region` from final memory in address order, as a vector of the region's
size; fails at the first missing byte. The source-level `readBytes`
(its specification's), with the same body, so that a statement's `readBytes` (and
its `readOutput`, which unfolds to it) unfolds to it. -/
def readBytes (region : MemoryRegion) (final : RamState) :
    Except Fault (Vector UInt8 region.size) :=
  Vector.ofFnM fun j : Fin region.size =>
    let address := BitVec.ofNat 64 (region.start + j.val)
    match final.external[address]? with
    | some byte => .ok byte
    | none => .error (.unmappedMemory address)

/-- **A region holding the bytes of a vector reads as it** (`readBytes`), in the final memory. -/
theorem readBytes_of_hasBytes {final : RamState} {region : MemoryRegion}
    {bytes : Vector UInt8 region.size} (h : region.HasBytes final.external ⟨bytes.toArray⟩) :
    readBytes region final = .ok bytes := by
  have hb (j : Fin region.size) :
      final.external[BitVec.ofNat 64 (region.start + j.val)]? = some bytes[j.val] :=
    h.2 ⟨j.val, by show j.val < bytes.toArray.size; rw [Vector.size_toArray]; exact j.isLt⟩
  unfold readBytes
  simp only [hb]
  exact (Vector.ofFnM_pure (f := fun j : Fin region.size => bytes[j.val])).trans
    (congrArg pure Vector.ofFn_getElem)

end X86Proofs

namespace X86Proofs.Refine

open X86 X86.Machine X86.UserProcess X86Proofs Prelude

variable {mem : Ram}

/-- **A 64-bit load as a `Word64At`**: the 8 bytes of a region below 4 GiB, all present, hold the
word a 64-bit load at its start reads. -/
theorem word64At_of_memLoad {region : MemoryRegion} {v : BitVec 64} (hsize : region.size = 8)
    (hbound : region.Bounded) (halloc : region.Allocated mem)
    (hload : memLoad mem (BitVec.ofNat 64 region.start) 64 = v) : region.Word64At mem v := by
  have hlow : region.start + 8 < 2 ^ 32 := by
    have : region.start + region.size < 2 ^ 32 := hbound
    omega
  have hp : ∀ i < 64 / 8, (mem[BitVec.ofNat 64 region.start + BitVec.ofNat 64 i]?).isSome := by
    intro i hi
    obtain ⟨b, hb⟩ := halloc (BitVec.ofNat 64 region.start + BitVec.ofNat 64 i) (by
      rw [contains_iff, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (a := region.start) (by omega), Nat.mod_eq_of_lt (a := i) (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega)
    rw [hb]
    rfl
  have hb := Bytes.of_memLoad hp
  rw [hload] at hb
  exact ⟨hsize.symm, Bytes.loadBytes64 hb⟩

/-- A region present in memory at a call is present at a return that wrote only `rs`
(`RamWriteFrame.present`). -/
theorem RamWriteFrame.allocated {original : Ram} {rs : List MemoryRegion} {region : MemoryRegion}
    (h : RamWriteFrame original mem rs) (halloc : region.Allocated original) :
    region.Allocated mem := by
  intro a ha
  obtain ⟨b, hb⟩ := halloc a ha
  exact Option.isSome_iff_exists.1 (h.present a (by rw [hb]; rfl))

end X86Proofs.Refine
