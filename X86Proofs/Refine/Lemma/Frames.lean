import X86Proofs.Refine.Lemma.Store
import X86Proofs.Refine.Lemma.Region
import X86Proofs.Refine.Atom

/-!
# Regions, frames and bytes: the memory lemma pack

What a proof that composes calls does with the memory facts of `Refine/Store.lean` (`Outside`,
`RegionsWithin`, `RamWriteFrame`) and lean-x86's regions (`Prelude.MemoryRegion.HasBytes`): a
callee's frame read off its footprint, bytes carried across it, bytes joined and split. A separate
module, so that the widely imported `Refine/Lemma/Store.lean` and `Region.lean` do not change.

- **Regions.** `RegionsWithin.refl`, `.of_subset`, `.trans`, `.cons_cons`, `.append_left`;
  `Outside` over a list (`outside_nil`, `outside_cons`, `outside_append`, simp lemmas),
  `Outside.append`, `Outside.sub` (a part of the bytes), `Outside.of_within` (fewer regions),
  `Outside.byte` (one byte of them).
- **Frames.** `RamWriteFrame.mono` (more regions), `RamWriteFrame.trans_append` (two runs, the
  regions of both), `RamWriteFrame.merge_adjacent` (two runs writing adjacent ranges: one range).
- **Bytes** (lean-x86's `HasBytes`, a region's bytes): `HasBytes.of_frame`, bytes outside a
  frame's regions are as before it; `HasBytes.append`, `.extract`, `.of_chunks`, bytes joined, a
  part of them, and bytes from equal chunks.
- **Atoms and read-only bytes.** `Atom.Apart regions a`: atom `a` reads no byte of `regions`
  (a load, words, read-only bytes, a field's read regions outside them; any other atom reads none,
  or only whether bytes are present, which a frame keeps); `Atom.All.of_frame`, atoms apart from a
  frame's regions hold after it. `ReadOnlyIn.of_frame`, `ReadOnlyAt.of_frame`: the image's bytes
  outside a frame's regions.
-/

namespace X86Proofs.Refine

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift Prelude

/-- An offset of an address that does not wrap, as a number. -/
private theorem toNat_add_ofNat' (a : BitVec 64) {i : Nat} (h : a.toNat + i < 2 ^ 64) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt h]

/-! ### Regions -/

/-- Regions lie within themselves. -/
theorem RegionsWithin.refl (rs : List MemoryRegion) : RegionsWithin rs rs :=
  fun r hr => ⟨r, hr, Nat.le_refl _, Nat.le_refl _⟩

/-- Some of the regions lie within all of them. -/
theorem RegionsWithin.of_subset {small big : List MemoryRegion} (h : small ⊆ big) :
    RegionsWithin small big :=
  fun r hr => ⟨r, h hr, Nat.le_refl _, Nat.le_refl _⟩

/-- Regions within regions within others lie within those. -/
theorem RegionsWithin.trans {a b c : List MemoryRegion} (h₁ : RegionsWithin a b)
    (h₂ : RegionsWithin b c) : RegionsWithin a c := by
  intro r hr
  obtain ⟨r', hr', h1, h2⟩ := h₁ r hr
  obtain ⟨r'', hr'', h3, h4⟩ := h₂ r' hr'
  exact ⟨r'', hr'', by omega, by omega⟩

/-- One region more on both sides (an activation's stack region before two footprints). -/
theorem RegionsWithin.cons_cons {small big : List MemoryRegion} (r : MemoryRegion)
    (h : RegionsWithin small big) : RegionsWithin (r :: small) (r :: big) := by
  intro r' hr'
  rcases List.mem_cons.mp hr' with rfl | hr'
  · exact ⟨r', List.mem_cons_self, Nat.le_refl _, Nat.le_refl _⟩
  · obtain ⟨r'', hr'', h1, h2⟩ := h r' hr'
    exact ⟨r'', List.mem_cons_of_mem _ hr'', h1, h2⟩

/-- Two lists of regions within the same ones. -/
theorem RegionsWithin.append_left {a b c : List MemoryRegion} (ha : RegionsWithin a c)
    (hb : RegionsWithin b c) : RegionsWithin (a ++ b) c := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact ha r hr
  · exact hb r hr

/-- Apart from no region: not wrapping. -/
@[simp] theorem outside_nil {a : BitVec 64} {n : Nat} : Outside [] a n ↔ a.toNat + n ≤ 2 ^ 64 := by
  simp [Outside]

/-- Apart from a region and from others. -/
@[simp] theorem outside_cons {r : MemoryRegion} {rs : List MemoryRegion} {a : BitVec 64} {n : Nat} :
    Outside (r :: rs) a n ↔
      (a.toNat + n ≤ r.start ∨ r.start + r.size ≤ a.toNat) ∧ Outside rs a n := by
  simp only [Outside, List.mem_cons, forall_eq_or_imp]
  constructor
  · rintro ⟨hw, hr, hrs⟩
    exact ⟨hr, hw, hrs⟩
  · rintro ⟨hr, hw, hrs⟩
    exact ⟨hw, hr, hrs⟩

/-- Apart from the regions of two lists. -/
@[simp] theorem outside_append {rs rs' : List MemoryRegion} {a : BitVec 64} {n : Nat} :
    Outside (rs ++ rs') a n ↔ Outside rs a n ∧ Outside rs' a n := by
  simp only [Outside, List.mem_append]
  constructor
  · rintro ⟨hw, h⟩
    exact ⟨⟨hw, fun r hr => h r (.inl hr)⟩, ⟨hw, fun r hr => h r (.inr hr)⟩⟩
  · rintro ⟨⟨hw, h⟩, ⟨-, h'⟩⟩
    exact ⟨hw, fun r hr => hr.elim (h r) (h' r)⟩

/-- Apart from the regions of two lists (`outside_append`). -/
theorem Outside.append {rs rs' : List MemoryRegion} {a : BitVec 64} {n : Nat} (h : Outside rs a n)
    (h' : Outside rs' a n) : Outside (rs ++ rs') a n :=
  outside_append.mpr ⟨h, h'⟩

/-- A part of bytes apart from the regions is apart from them: the `m` bytes at `b`, inside the
`n` at `a`. -/
theorem Outside.sub {rs : List MemoryRegion} {a b : BitVec 64} {n m : Nat} (h : Outside rs a n)
    (h₁ : a.toNat ≤ b.toNat) (h₂ : b.toNat + m ≤ a.toNat + n) : Outside rs b m := by
  have := h.1
  refine ⟨by omega, fun r hr => ?_⟩
  rcases h.2 r hr with h' | h' <;> omega

/-- Bytes apart from regions are apart from regions within them. -/
theorem Outside.of_within {small big : List MemoryRegion} {a : BitVec 64} {n : Nat}
    (h : Outside big a n) (hw : RegionsWithin small big) : Outside small a n := by
  refine ⟨h.1, fun r hr => ?_⟩
  obtain ⟨r', hr', h1, h2⟩ := hw r hr
  rcases h.2 r' hr' with h' | h' <;> omega

/-- Byte `i` of bytes apart from the regions. -/
theorem Outside.byte {rs : List MemoryRegion} {a : BitVec 64} {n i : Nat} (h : Outside rs a n)
    (hi : i < n) : Outside rs (a + BitVec.ofNat 64 i) 1 := by
  have := h.1
  have hx := toNat_add_ofNat' a (i := i) (by omega)
  exact h.sub (by omega) (by omega)

/-! ### Frames -/

/-- A frame of some regions is a frame of regions they lie within. -/
theorem RamWriteFrame.mono {o m : Ram} {rs rs' : List MemoryRegion} (h : RamWriteFrame o m rs)
    (hw : RegionsWithin rs rs') : RamWriteFrame o m rs' :=
  ⟨fun x hx => h.outside x (hx.of_within hw), h.present⟩

/-- Two runs one after the other: a frame of the regions of both. -/
theorem RamWriteFrame.trans_append {o m m' : Ram} {rs rs' : List MemoryRegion}
    (h₁ : RamWriteFrame o m rs) (h₂ : RamWriteFrame m m' rs') :
    RamWriteFrame o m' (rs ++ rs') where
  outside x hx := by
    obtain ⟨h, h'⟩ := outside_append.mp hx
    rw [h₂.outside x h', h₁.outside x h]
  present x hx := h₂.present x (h₁.present x hx)

/-- Two runs one after the other, the first writing `[s, s + n)` and the second the `k` bytes
after it (besides `rs` each): one run writing `[s, s + n + k)` (a buffer written a part at a
time). -/
theorem RamWriteFrame.merge_adjacent {o m m' : Ram} {rs : List MemoryRegion} {s n k : Nat}
    (h₁ : RamWriteFrame o m (⟨s, n⟩ :: rs)) (h₂ : RamWriteFrame m m' (⟨s + n, k⟩ :: rs)) :
    RamWriteFrame o m' (⟨s, n + k⟩ :: rs) := by
  refine (h₁.trans_append h₂).mono fun r hr => ?_
  simp only [List.cons_append, List.mem_cons, List.mem_append] at hr
  rcases hr with rfl | hr | rfl | hr
  · exact ⟨_, List.mem_cons_self, Nat.le_refl s, show s + n ≤ s + (n + k) by omega⟩
  · exact ⟨r, List.mem_cons_of_mem _ hr, Nat.le_refl _, Nat.le_refl _⟩
  · exact ⟨_, List.mem_cons_self, show s ≤ s + n by omega, show s + n + k ≤ s + (n + k) by omega⟩
  · exact ⟨r, List.mem_cons_of_mem _ hr, Nat.le_refl _, Nat.le_refl _⟩

end X86Proofs.Refine

/-! ### Bytes -/

namespace Prelude.MemoryRegion.HasBytes

open X86 X86.Machine X86Proofs X86Proofs.Refine

/-- **Bytes outside a frame's regions** are as before it: the `bytes` at `dst`, apart from the
regions a run writes, are there after it. -/
theorem of_frame {before after : Ram} {regions : List MemoryRegion} {dst : BitVec 64}
    {bytes : ByteArray} (hb : (⟨dst.toNat, bytes.size⟩ : MemoryRegion).HasBytes before bytes)
    (hf : RamWriteFrame before after regions) (ha : Outside regions dst bytes.size) :
    (⟨dst.toNat, bytes.size⟩ : MemoryRegion).HasBytes after bytes := by
  refine ⟨rfl, fun i => ?_⟩
  show after[BitVec.ofNat 64 (dst.toNat + i.val)]? = some bytes[i.val]
  rw [ofNat_toNat_add, hf.outside _ (ha.byte i.isLt), ← ofNat_toNat_add]
  exact hb.2 i

/-- Two regions' bytes, the second right after the first: the region of both, their bytes
appended. -/
theorem append {mem : Ram} {start : Nat} {b₁ b₂ : ByteArray}
    (h₁ : (⟨start, b₁.size⟩ : MemoryRegion).HasBytes mem b₁)
    (h₂ : (⟨start + b₁.size, b₂.size⟩ : MemoryRegion).HasBytes mem b₂) :
    (⟨start, (b₁ ++ b₂).size⟩ : MemoryRegion).HasBytes mem (b₁ ++ b₂) := by
  refine ⟨rfl, fun ⟨i, hi⟩ => ?_⟩
  show mem[BitVec.ofNat 64 (start + i)]? = some (b₁ ++ b₂)[i]
  by_cases hlt : i < b₁.size
  · rw [ByteArray.getElem_append_left hlt]
    exact h₁.2 ⟨i, hlt⟩
  · have hi' : i - b₁.size < b₂.size := by
      rw [ByteArray.size_append] at hi
      omega
    rw [ByteArray.getElem_append_right (by omega)]
    have h : mem[BitVec.ofNat 64 (start + b₁.size + (i - b₁.size))]? = some (b₂[i - b₁.size]'hi') :=
      h₂.2 ⟨i - b₁.size, hi'⟩
    rwa [Nat.add_assoc, Nat.add_sub_cancel' (by omega)] at h

/-- A part of a region's bytes (`ByteArray.extract`, from byte `i` up to byte `j`): the region of
those bytes. -/
theorem extract {mem : Ram} {start : Nat} {bytes : ByteArray}
    (h : (⟨start, bytes.size⟩ : MemoryRegion).HasBytes mem bytes) (i j : Nat) :
    (⟨start + i, (bytes.extract i j).size⟩ : MemoryRegion).HasBytes mem (bytes.extract i j) := by
  refine ⟨rfl, fun ⟨k, hk⟩ => ?_⟩
  show mem[BitVec.ofNat 64 (start + i + k)]? = some (bytes.extract i j)[k]
  rw [ByteArray.getElem_extract, Nat.add_assoc]
  exact h.2 ⟨i + k, ByteArray.getElem_extract_aux hk⟩

/-- A region's bytes from its `n` chunks of `c` bytes each: chunk `k`, at `start + c * k`, holds
bytes `c * k` to `c * k + c` (a buffer written a block at a time). -/
theorem of_chunks {mem : Ram} {start c n : Nat} {bytes : ByteArray} (hsize : bytes.size = c * n)
    (h : ∀ k < n, (⟨start + c * k, (bytes.extract (c * k) (c * k + c)).size⟩ :
      MemoryRegion).HasBytes mem (bytes.extract (c * k) (c * k + c))) :
    (⟨start, bytes.size⟩ : MemoryRegion).HasBytes mem bytes := by
  refine ⟨rfl, fun ⟨i, hi⟩ => ?_⟩
  show mem[BitVec.ofNat 64 (start + i)]? = some bytes[i]
  have hc : 0 < c := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.zero_mul] at hsize
    omega
  have hk : i / c < n := (Nat.div_lt_iff_lt_mul hc).2 (by rw [Nat.mul_comm]; omega)
  have hdm : c * (i / c) + i % c = i := Nat.div_add_mod i c
  have hle : c * (i / c) + c ≤ bytes.size := by
    rw [hsize, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hk
  have hlt : i % c < (bytes.extract (c * (i / c)) (c * (i / c) + c)).size := by
    rw [ByteArray.size_extract]
    have := Nat.mod_lt i hc
    omega
  have hb : mem[BitVec.ofNat 64 (start + c * (i / c) + i % c)]? =
      some ((bytes.extract (c * (i / c)) (c * (i / c) + c))[i % c]'hlt) :=
    (h (i / c) hk).2 ⟨i % c, hlt⟩
  have he : (bytes.extract (c * (i / c)) (c * (i / c) + c))[i % c]'hlt = bytes[i] := by
    simp only [ByteArray.getElem_extract, hdm]
  rwa [he, Nat.add_assoc, hdm] at hb

end Prelude.MemoryRegion.HasBytes

namespace X86Proofs.Refine

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift Prelude

/-! ### Atoms -/

/-- Atom `a` reads no byte of `regions`: a load, words, read-only bytes or a field's read regions
outside them. Another atom reads no byte (a register, a fact) or only whether bytes are present
(`readable`, `writable`), which a frame keeps. Words are of at least a byte each. -/
def Atom.Apart (regions : List MemoryRegion) : Atom → Prop
  | .mem a w _ => Outside regions a (w / 8)
  | .words a w (n := n) _ => 0 < w / 8 ∧ Outside regions a (w / 8 * n)
  | .readOnly s => ∀ x ∈ s.toCodeMap, Outside regions x.1 1
  | .field F => ReadsOutside regions F.reads
  | _ => True

end X86Proofs.Refine

namespace X86Proofs

open X86 X86.Machine X86.UserProcess

/-- **Read-only bytes outside a frame's regions** are kept by it. -/
theorem ReadOnlyIn.of_frame {code : CodeMap} {o m : Ram}
    {regions : List Prelude.MemoryRegion} (h : ReadOnlyIn code o)
    (hf : Refine.RamWriteFrame o m regions) (hout : ∀ x ∈ code, Refine.Outside regions x.1 1) :
    ReadOnlyIn code m :=
  fun x hx => (hf.outside x.1 (hout x hx)).trans (h x hx)

/-- A section of read-only bytes outside a frame's regions is kept by it (a layout's `readOnly`
atom across a call). -/
theorem ReadOnlyAt.of_frame {s : Prelude.ImageSection} {code : CodeMap} {o m : Ram}
    {regions : List Prelude.MemoryRegion} (h : ReadOnlyAt s code o)
    (hf : Refine.RamWriteFrame o m regions)
    (hout : ∀ x ∈ s.toCodeMap, Refine.Outside regions x.1 1) : ReadOnlyAt s code m :=
  ⟨h.sub, h.held.of_frame hf hout⟩

end X86Proofs

namespace X86Proofs.Refine

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift Prelude

variable {code : CodeMap} {args : CFG.Values Value Reg.count} {o m : Ram}
  {regions : List MemoryRegion}

/-- An atom apart from a frame's regions holds after it. -/
theorem Atom.Holds.of_frame {a : Atom} (h : a.Holds code args o) (hf : RamWriteFrame o m regions)
    (hap : a.Apart regions) : a.Holds code args m := by
  cases a with
  | reg _ _ | low _ _ _ | fact _ => exact h
  | mem a w v =>
    show memLoad m a w = v
    rw [hf.memLoad_eq hap]
    exact h
  | words a w vs => exact WordsAt.of_frame h hf hap.1 hap.2
  | readable a len => exact Readable.of_frame h hf
  | writable a len => exact Writable.of_frame h hf
  | readOnly s => exact ReadOnlyAt.of_frame h hf hap
  | field F => exact F.produce h hf hap

/-- **Atoms across a frame**: atoms each apart from a frame's regions hold after it (a caller's
atoms across a call, apart from the callee's footprint). -/
theorem Atom.All.of_frame {as : List Atom} (h : Atom.All code args o as)
    (hf : RamWriteFrame o m regions) (hap : ∀ a ∈ as, a.Apart regions) :
    Atom.All code args m as := by
  induction as with
  | nil => trivial
  | cons a as ih =>
    obtain ⟨ha, has⟩ := h
    exact ⟨ha.of_frame hf (hap a List.mem_cons_self),
      ih has fun a' ha' => hap a' (List.mem_cons_of_mem _ ha')⟩

end X86Proofs.Refine
