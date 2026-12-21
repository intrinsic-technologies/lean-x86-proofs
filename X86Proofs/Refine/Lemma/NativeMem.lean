import X86Proofs.Refine.Lemma.Store
import X86Proofs.Refine.Lemma.InRegion
import X86Proofs.Refine.Lemma.Placed
import X86Proofs.Refine.ReadOnly

/-!
# Lemmas for the native memory model

The lemmas the native tactics `mem_load`, `mem_guard` and `mem_frame` apply. As in
`Refine/Lemma/Native.lean`, every argument is
explicit, no universe is a parameter, and every side condition is one `Bool` equation `b = true`
proved by `Eq.refl true`, which the kernel checks by evaluating `b`.

**Addresses.** The tactics read an address as a base plus a literal offset, the offset a number
below `2 ^ 64`: `a = x + BitVec.ofNat 64 c` (`addr_self`, `addr_add`, `addr_sub`, `addr_lit`, and
`addr_add'`, `addr_sub'` for an offset of an offset). The one evaluation of bit-vector arithmetic
is there, once per address; every other side condition is arithmetic on `Nat` literals, which the
kernel computes with its built-in operations (`Nat.ble`, `Nat.mod`, …).

**Loads.** `load_same`, `load_eq`, `load_within`: a load of what a store wrote; `load_skip` (two
offsets of one base, apart by evaluation) and `load_skip_apart` (any two apart ranges): a load
after a store apart from it, stated with the load of the earlier memory as a premise, so that a
load through `n` stores is `n` nested applications. `apart_regions`: two addresses inside two
regions that are apart (`RegionsApart`, a hypothesis, or `stack_apart` for a buffer that a fact
puts below or above a stack frame).

**Guards.** `loadOk`, `storeOk`, `storeOk_placed` (the store apart from its own instruction, from
the function's placement), the region carried through stores and frames by `readable_store`, …;
`loadOk_at`, `storeOk_at`: a guard at an address that is a load, once the load is read.

**Frames.** `frame_store` with `inRegions`, `inRegion_base` (the region of a region hypothesis),
`inRegion_span` (the region between two pointers, as a stack frame's `⟨low, rsp - low⟩`).
-/

namespace X86Proofs.Refine.NativeMem

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM Prelude

/-! ### Addresses -/

private theorem eq_ofNat_of_toNat {c : BitVec 64} {k : Nat} (h : c.toNat = k) :
    c = BitVec.ofNat 64 k := by
  subst h
  simp

theorem addr_self (a : BitVec 64) : a = a + BitVec.ofNat 64 0 := by simp

theorem addr_add (x c : BitVec 64) (k : Nat) (h : Nat.beq c.toNat k = true) :
    x + c = x + BitVec.ofNat 64 k := by
  rw [eq_ofNat_of_toNat (Nat.eq_of_beq_eq_true h)]

theorem addr_sub (x c : BitVec 64) (k : Nat) (h : Nat.beq ((2 ^ 64 - c.toNat) % 2 ^ 64) k = true) :
    x - c = x + BitVec.ofNat 64 k := by
  have h := Nat.eq_of_beq_eq_true h
  subst h
  bv_omega

theorem addr_lit (c : BitVec 64) (k : Nat) (h : Nat.beq c.toNat k = true) :
    c = BitVec.ofNat 64 0 + BitVec.ofNat 64 k := by
  rw [← eq_ofNat_of_toNat (Nat.eq_of_beq_eq_true h)]; simp

theorem addr_add' (e x c : BitVec 64) (j k : Nat) (he : e = x + BitVec.ofNat 64 j)
    (h : Nat.beq ((j + c.toNat) % 2 ^ 64) k = true) : e + c = x + BitVec.ofNat 64 k := by
  have h := Nat.eq_of_beq_eq_true h
  subst h he
  bv_omega

theorem addr_sub' (e x c : BitVec 64) (j k : Nat) (he : e = x + BitVec.ofNat 64 j)
    (h : Nat.beq ((j % 2 ^ 64 + (2 ^ 64 - c.toNat)) % 2 ^ 64) k = true) :
    e - c = x + BitVec.ofNat 64 k := by
  have h := Nat.eq_of_beq_eq_true h
  subst h he
  bv_omega

/-! ### Offsets, as numbers -/

/-- The distance from offset `d` to offset `c`, modulo `2 ^ 64` (both below it). -/
private theorem toNat_ofNat_sub {c d : Nat} (hc : c < 2 ^ 64) (hd : d < 2 ^ 64) :
    (BitVec.ofNat 64 c - BitVec.ofNat 64 d).toNat = (c + 2 ^ 64 - d) % 2 ^ 64 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hd]
  congr 1
  omega

/-- An offset is another plus the distance between them. -/
private theorem ofNat_dist {c d : Nat} (hc : c < 2 ^ 64) (hd : d < 2 ^ 64) :
    BitVec.ofNat 64 c + BitVec.ofNat 64 ((d + 2 ^ 64 - c) % 2 ^ 64) = BitVec.ofNat 64 d := by
  rw [← toNat_ofNat_sub hd hc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  generalize BitVec.ofNat 64 c = x
  generalize BitVec.ofNat 64 d = y
  bv_omega

/-- The side condition of an address inside a region, by offsets. -/
private theorem inside_of {c d n len : Nat}
    (h : (Nat.blt c (2 ^ 64) && Nat.blt d (2 ^ 64) && Nat.ble ((c + 2 ^ 64 - d) % 2 ^ 64 + n) len)
      = true) :
    (BitVec.ofNat 64 c - BitVec.ofNat 64 d).toNat + n ≤ len := by
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  rw [toNat_ofNat_sub h.1.1 h.1.2]
  exact h.2

/-! ### Loads after stores -/

theorem load_refl (m : Ram) (b : BitVec 64) (w : Nat) : memLoad m b w = memLoad m b w := rfl

/-- A load at a store's address and width. -/
theorem load_same (m : Ram) (a : BitVec 64) (n : Nat) (v : BitVec n)
    (h : (Nat.beq (n % 8) 0 && Nat.ble n 128) = true) : memLoad (memStore m a v) a n = v := by
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  exact memLoad_memStore_same m a v (Nat.eq_of_beq_eq_true h.1) h.2

/-- A load at an address equal to a store's (the same offset of the same base), at its width. -/
theorem load_eq (m : Ram) (a b x : BitVec 64) (c : Nat) (n : Nat) (v : BitVec n)
    (ha : a = x + BitVec.ofNat 64 c) (hb : b = x + BitVec.ofNat 64 c)
    (h : (Nat.beq (n % 8) 0 && Nat.ble n 128) = true) : memLoad (memStore m a v) b n = v := by
  subst hb
  rw [← ha]
  exact load_same m a n v h

/-- A narrower load inside a store, `off` bytes into it: the stored value's bits there (`s` the
first, `8 * off`). -/
theorem load_within (m : Ram) (a b x : BitVec 64) (c d : Nat) (n : Nat) (v : BitVec n)
    (w off s : Nat) (ha : a = x + BitVec.ofNat 64 c) (hb : b = x + BitVec.ofNat 64 d)
    (h : (Nat.blt c (2 ^ 64) && Nat.blt d (2 ^ 64) && Nat.beq (w % 8) 0 && Nat.ble n 128 &&
      Nat.beq ((d + 2 ^ 64 - c) % 2 ^ 64) off && Nat.beq (8 * off) s &&
      Nat.ble (off + w / 8) (n / 8)) = true) :
    memLoad (memStore m a v) b w = v.extractLsb' s w := by
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hc, hd⟩, hw⟩, h128⟩, hoff⟩, hs⟩, hin⟩ := h
  have hw := Nat.eq_of_beq_eq_true hw
  have hs := Nat.eq_of_beq_eq_true hs
  have hoff := Nat.eq_of_beq_eq_true hoff
  subst hs
  have hb' : b = a + BitVec.ofNat 64 off := by
    rw [ha, hb, BitVec.add_assoc, ← hoff, ofNat_dist hc hd]
  exact memLoad_memStore_within m v w off hb' hw hin h128

/-- A load after a store apart from it, both offsets of one base: the load of the memory before,
whose value `r` the premise `hr` gives. -/
theorem load_skip (m : Ram) (a b x : BitVec 64) (c d : Nat) (n : Nat) (v : BitVec n) (w : Nat)
    (r : BitVec w) (ha : a = x + BitVec.ofNat 64 c) (hb : b = x + BitVec.ofNat 64 d)
    (h : (Nat.blt c (2 ^ 64) && Nat.blt d (2 ^ 64) && Nat.ble (n / 8) ((d + 2 ^ 64 - c) % 2 ^ 64) &&
      Nat.ble (w / 8) ((c + 2 ^ 64 - d) % 2 ^ 64)) = true)
    (hr : memLoad m b w = r) : memLoad (memStore m a v) b w = r := by
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨hc, hd⟩, h1⟩, h2⟩ := h
  rw [memLoad_memStore_of_rangeApart m a b v w
    (RangeApart.of_offsets ha hb ⟨by rw [toNat_ofNat_sub hd hc]; exact h1,
      by rw [toNat_ofNat_sub hc hd]; exact h2⟩)]
  exact hr

/-- A load after a store apart from it. -/
theorem load_skip_apart (m : Ram) (a b : BitVec 64) (n : Nat) (v : BitVec n) (w : Nat)
    (r : BitVec w) (hap : RangeApart a (n / 8) b (w / 8)) (hr : memLoad m b w = r) :
    memLoad (memStore m a v) b w = r := by
  rw [memLoad_memStore_of_rangeApart m a b v w hap]
  exact hr

/-- A load whose address is that of a hypothesis's load, written another way. -/
theorem load_hyp (m : Ram) (b b' x : BitVec 64) (c : Nat) (w : Nat) (r : BitVec w)
    (hb : b = x + BitVec.ofNat 64 c) (hb' : b' = x + BitVec.ofNat 64 c)
    (h : memLoad m b' w = r) : memLoad m b w = r := by
  rw [hb, ← hb']; exact h

/-! ### Regions apart -/

/-- The `l₁` bytes at `r` and the `l₂` bytes at `s` are apart, as numbers: what a hypothesis of
two regions states (it is this proposition unfolded), and what `apart_regions` asks. -/
abbrev RegionsApart (r : BitVec 64) (l₁ : Nat) (s : BitVec 64) (l₂ : Nat) : Prop :=
  r.toNat + l₁ ≤ s.toNat ∨ s.toNat + l₂ ≤ r.toNat

theorem regionsApart_symm (r : BitVec 64) (l₁ : Nat) (s : BitVec 64) (l₂ : Nat)
    (h : RegionsApart r l₁ s l₂) : RegionsApart s l₂ r l₁ := Or.symm h

/-- Two regions apart, from a region that holds the second and is apart from the first. -/
theorem regionsApart_of_inside (r : BitVec 64) (l₁ : Nat) (s : BitVec 64) (l₂ : Nat)
    (R : BitVec 64) (L : Nat) (hap : r.toNat + l₁ ≤ R.toNat ∨ R.toNat + L ≤ r.toNat)
    (h₁ : R.toNat ≤ s.toNat) (h₂ : s.toNat + l₂ ≤ R.toNat + L) : RegionsApart r l₁ s l₂ := by
  unfold RegionsApart
  omega

theorem readable_low (m : Ram) (a : BitVec 64) (len : Nat) (h : Readable m a len) :
    a.toNat + len ≤ 2 ^ 32 := h.low

theorem writable_low (code : CodeMap) (m : Ram) (a : BitVec 64) (len : Nat)
    (h : Writable code m a len) : a.toNat + len ≤ 2 ^ 32 := h.readable.low

/-- Two addresses inside two regions that are apart, each by its offset from its region's. -/
theorem apart_regions (a b r s x y : BitVec 64) (c d e f n k len₁ len₂ : Nat)
    (ha : a = x + BitVec.ofNat 64 c) (hr : r = x + BitVec.ofNat 64 d)
    (hb : b = y + BitVec.ofNat 64 e) (hs : s = y + BitVec.ofNat 64 f)
    (hlr : r.toNat + len₁ ≤ 2 ^ 32) (hls : s.toNat + len₂ ≤ 2 ^ 32)
    (hap : RegionsApart r len₁ s len₂)
    (hin : ((Nat.blt c (2 ^ 64) && Nat.blt d (2 ^ 64) &&
        Nat.ble ((c + 2 ^ 64 - d) % 2 ^ 64 + n) len₁) &&
      (Nat.blt e (2 ^ 64) && Nat.blt f (2 ^ 64) &&
        Nat.ble ((e + 2 ^ 64 - f) % 2 ^ 64 + k) len₂)) = true) : RangeApart a n b k := by
  rw [Bool.and_eq_true] at hin
  exact RangeApart.of_regions ha hr hb hs hlr hls hap ⟨inside_of hin.1, inside_of hin.2⟩

/-- A buffer of `L` bytes at `p` and the `len` bytes at `top - K`, apart: from a fact that puts
`L'` bytes at `p` below `low` or `H` bytes above `top` (`hF`, as a layout states a buffer apart
from a stack frame) and `low` at least `K'` bytes below `top` (`hG`). -/
theorem stack_apart (p low top K : BitVec 64) (L L' H K' len : Nat)
    (hF : p.toNat + L' ≤ low.toNat ∨ top.toNat + H ≤ p.toNat) (hG : low.toNat + K' ≤ top.toNat)
    (h : (Nat.ble L L' && Nat.ble K.toNat K' && Nat.ble len K.toNat) = true) :
    RegionsApart p L (top - K) len := by
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have : (top - K).toNat = top.toNat - K.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
  unfold RegionsApart
  rw [this]
  omega

/-! ### Regions through stores and frames -/

theorem writable_readable (code : CodeMap) (m : Ram) (a : BitVec 64) (len : Nat)
    (h : Writable code m a len) : Readable m a len := h.readable

theorem readable_store (m : Ram) (a : BitVec 64) (len : Nat) (b : BitVec 64) (w : Nat)
    (v : BitVec w) (h : Readable m a len) : Readable (memStore m b v) a len := h.memStore b v

theorem writable_store (code : CodeMap) (m : Ram) (a : BitVec 64) (len : Nat) (b : BitVec 64)
    (w : Nat) (v : BitVec w) (h : Writable code m a len) :
    Writable code (memStore m b v) a len := h.memStore b v

theorem readable_frame (o m : Ram) (regions : List MemoryRegion) (a : BitVec 64) (len : Nat)
    (h : Readable o a len) (hf : RamWriteFrame o m regions) : Readable m a len := h.of_frame hf

theorem writable_frame (code : CodeMap) (o m : Ram) (regions : List MemoryRegion) (a : BitVec 64)
    (len : Nat) (h : Writable code o a len) (hf : RamWriteFrame o m regions) :
    Writable code m a len := h.of_frame hf

/-! ### Guards -/

/-- A load inside a readable region, by its offset from the region's. -/
theorem loadOk (m : Ram) (s a x : BitVec 64) (c d n len : Nat) (h : Readable m s len)
    (ha : a = x + BitVec.ofNat 64 c) (hs : s = x + BitVec.ofNat 64 d)
    (hin : (Nat.blt c (2 ^ 64) && Nat.blt d (2 ^ 64) &&
      Nat.ble ((c + 2 ^ 64 - d) % 2 ^ 64 + n) len) = true) : LoadOk m a n :=
  LoadOk.of_offsets h ha hs (inside_of hin)

/-- A store inside a writable region, by its offset, apart from its instruction (`hap`). -/
theorem storeOk (code : CodeMap) (m : Ram) (s a x : BitVec 64) (c d n len : Nat) (p : BitVec 64)
    (k : Nat) (h : Writable code m s len)
    (ha : a = x + BitVec.ofNat 64 c) (hs : s = x + BitVec.ofNat 64 d)
    (hin : (Nat.blt c (2 ^ 64) && Nat.blt d (2 ^ 64) &&
      Nat.ble ((c + 2 ^ 64 - d) % 2 ^ 64 + n) len) = true)
    (hap : RangeApart a n p k) : StoreOk code m a n p k :=
  StoreOk.of_offsets h ha hs (inside_of hin) hap

/-- A store inside a writable region, by its offset; it misses its own instruction, the `k` bytes
`off` bytes into the code `fc` placed at `π`, since the region misses every byte of the code
(`FuncCode.Placed.rangeApart`). -/
theorem storeOk_placed (code : CodeMap) (m : Ram) (s a x : BitVec 64) (c d n len : Nat)
    (p : BitVec 64) (k : Nat) (fc : FuncCode) (π : Placement) (off N : Nat)
    (h : Writable code m s len)
    (ha : a = x + BitVec.ofNat 64 c) (hs : s = x + BitVec.ofNat 64 d)
    (hpl : fc.Placed π code) (hp : p = π.base + BitVec.ofNat 64 off) (hN : N ≤ fc.bytes.length)
    (hin : ((Nat.blt c (2 ^ 64) && Nat.blt d (2 ^ 64) &&
      Nat.ble ((c + 2 ^ 64 - d) % 2 ^ 64 + n) len) && Nat.ble (off + k) N) = true) :
    StoreOk code m a n p k := by
  rw [Bool.and_eq_true, Nat.ble_eq] at hin
  have hw := Writable.of_offsets h ha hs (inside_of hin.1)
  exact StoreOk.of_offsets h ha hs (inside_of hin.1) (hpl.rangeApart hw.notCode hp hN hin.2)

/-! A guard at an address that is loaded from memory (a pointer kept on the stack): the address
with the load read (`cong_add`, `cong_sub` under its offsets), and the guard there. -/

theorem cong_add (x y c : BitVec 64) (h : x = y) : x + c = y + c := h ▸ rfl

theorem cong_sub (x y c : BitVec 64) (h : x = y) : x - c = y - c := h ▸ rfl

theorem loadOk_at (m : Ram) (a a' : BitVec 64) (n : Nat) (ha : a = a') (h : LoadOk m a' n) :
    LoadOk m a n := ha ▸ h

theorem storeOk_at (code : CodeMap) (m : Ram) (a a' : BitVec 64) (n : Nat) (p : BitVec 64)
    (k : Nat) (ha : a = a') (h : StoreOk code m a' n p k) : StoreOk code m a n p k := ha ▸ h

/-- Instruction `j`'s address as the base plus its offset, read off the code's table. -/
theorem pc_eq (π : Placement) (fc : FuncCode) (j off : Nat)
    (h : Nat.beq (fc.offsets.get j) off = true) :
    π.pc fc j = π.base + BitVec.ofNat 64 off :=
  π.pc_eq_base_add (Nat.eq_of_beq_eq_true h)

/-- A closed address as a closed base plus an offset, by evaluation (a literal instruction address
at a literal placement). -/
theorem addr_base_off (p b : BitVec 64) (off : Nat)
    (h : Nat.beq p.toNat ((b.toNat + off) % 2 ^ 64) = true) : p = b + BitVec.ofNat 64 off := by
  apply BitVec.eq_of_toNat_eq
  rw [Nat.eq_of_beq_eq_true h, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]

/-- The code's bytes are at least `N`. -/
theorem code_length (fc : FuncCode) (N : Nat) (h : Nat.ble N fc.bytes.length = true) :
    N ≤ fc.bytes.length := Nat.le_of_ble_eq_true h

/-! ### Frames -/

theorem frame_refl (m : Ram) (regions : List MemoryRegion) : RamWriteFrame m m regions :=
  RamWriteFrame.refl m regions

/-- A store inside the regions keeps a frame. -/
theorem frame_store (o m : Ram) (regions : List MemoryRegion) (a : BitVec 64) (n : Nat)
    (v : BitVec n) (h : RamWriteFrame o m regions) (hin : InRegions regions a (n / 8)) :
    RamWriteFrame o (memStore m a v) regions := h.memStore v hin

theorem mem_head (r : MemoryRegion) (rs : List MemoryRegion) : r ∈ r :: rs := List.Mem.head rs

theorem mem_tail (r r' : MemoryRegion) (rs : List MemoryRegion) (h : r ∈ rs) : r ∈ r' :: rs :=
  List.Mem.tail r' h

theorem inRegions (r : MemoryRegion) (regions : List MemoryRegion) (a : BitVec 64) (n : Nat)
    (hr : r ∈ regions) (h : InRegion r a n) : InRegions regions a n := ⟨r, hr, h⟩

/-- Bytes at an offset of a base inside the region `⟨s.toNat, len⟩`, `s` an offset of the base and
its `len'` bytes below 4 GiB (a region hypothesis's bound). -/
theorem inRegion_base (a s x : BitVec 64) (c d n len len' : Nat)
    (hlow : s.toNat + len' ≤ 2 ^ 32)
    (ha : a = x + BitVec.ofNat 64 c) (hs : s = x + BitVec.ofNat 64 d)
    (h : (Nat.ble len len' && (Nat.blt c (2 ^ 64) && Nat.blt d (2 ^ 64) &&
      Nat.ble ((c + 2 ^ 64 - d) % 2 ^ 64 + n) len)) = true) : InRegion ⟨s.toNat, len⟩ a n := by
  rw [Bool.and_eq_true, Nat.ble_eq] at h
  have hin := inside_of h.2
  have := toNat_of_offsets (len := len) ha hs (by omega) hin
  simp only [InRegion]
  omega

/-- Bytes below `top`, at most `K'` bytes below it, inside the region from `low` to `top`
(a stack frame's region, `low` at least `K'` bytes below `top`: `hG`). The address is `top` plus
the offset `c`, `2 ^ 64 - c` bytes below `top`. -/
theorem inRegion_span (a low top : BitVec 64) (c n K' : Nat)
    (ha : a = top + BitVec.ofNat 64 c) (hG : low.toNat + K' ≤ top.toNat)
    (h : (Nat.blt 0 c && Nat.blt c (2 ^ 64) && Nat.ble (2 ^ 64 - c) K' && Nat.ble n (2 ^ 64 - c))
      = true) :
    InRegion ⟨low.toNat, top.toNat - low.toNat⟩ a n := by
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨h0, hc⟩, hK⟩, hn⟩ := h
  have ht := top.isLt
  have : a.toNat = top.toNat - (2 ^ 64 - c) := by
    subst ha
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  simp only [InRegion]
  omega

/-! ### Read-only sections, at an address whose value is known -/

/-- The value of a sum of two closed terms, from theirs. -/
theorem closed_add (x y : BitVec 64) (xv yv v : Nat) (hx : x = BitVec.ofNat 64 xv)
    (hy : y = BitVec.ofNat 64 yv) (h : ((xv + yv) % 2 ^ 64 == v % 2 ^ 64) = true) :
    x + y = BitVec.ofNat 64 v := by
  subst hx hy
  have h : (xv + yv) % 2 ^ 64 = v % 2 ^ 64 := by simpa using h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- `ReadOnlyAt.loadOk` at an address whose value is known (`ha`: one fact per address, which its
guard and its load share, so that the kernel evaluates the address once): the rest is one
evaluation on numbers. -/
theorem readOnly_loadOk {s : Prelude.ImageSection} {code : CodeMap} {mem : Ram}
    (h : ReadOnlyAt s code mem) (a : BitVec 64) (av off n : Nat) (ha : a = BitVec.ofNat 64 av)
    (hchk : (decide (n ≤ s.bytes.chunkSize) && decide (off + n ≤ s.bytes.size) &&
      decide (s.address + BitVec.ofNat 64 off = BitVec.ofNat 64 av) &&
      decide (av + n ≤ 2 ^ 32)) = true) : LoadOk mem a n := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hc, hle⟩, hadr⟩, hlow⟩ := hchk
  refine h.loadOk off hc hle (hadr.trans ha.symm) ?_
  subst ha
  have : (BitVec.ofNat 64 av).toNat ≤ av := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_le _ _
  omega

/-- `ReadOnlyAt.memLoad` at an address whose value is known (`ha`), the section's bytes compared
and the bounds checked in one evaluation. -/
theorem readOnly_memLoad {s : Prelude.ImageSection} {code : CodeMap} {mem : Ram}
    (h : ReadOnlyAt s code mem) (a : BitVec 64) (av off w : Nat) (v : BitVec w)
    (ha : a = BitVec.ofNat 64 av)
    (hchk : (bytesMatch (chunkedRead s.bytes off (w / 8)) v && decide (w / 8 ≤ s.bytes.chunkSize) &&
      decide (off + w / 8 ≤ s.bytes.size) &&
      decide (s.address + BitVec.ofNat 64 off = BitVec.ofNat 64 av)) = true) :
    memLoad mem a w = v := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hv, hc⟩, hle⟩, hadr⟩ := hchk
  exact h.memLoad off (bytesMatch_spec hv) hc hle (hadr.trans ha.symm)

end X86Proofs.Refine.NativeMem
