import X86Proofs.Refine.Store
import X86Proofs.Program.Entry

/-!
# The image's read-only bytes in a store, and loads from them

A bare-metal image's code map (`Image.code`) holds every byte no store may write: the functions'
code and, from `tools/lift`, the binary's read-only data (an extraction's data sections; `.rodata`,
`.got`, `.data.rel.ro`: constant tables and the pointer slots of calls through the GOT). The lifted
IR's write guard (`WriteGuard Ram`), a step equation's `StoreOk` and a layout's `writable` atom all
keep a store off them, and the machine's states hold them (`CodeIn`). So a load from them is a
constant of the image. This module is what a load needs, light enough for a generated `M.Image` to
import (the VM's part, that every execution keeps the bytes, is `VM/ReadOnlyData.lean`):

- `ReadOnlyIn code mem`: every byte of `code` is the store's at its address. The machine gives it
  at an entry (`CodeIn.readOnlyIn`, `EntryReady.readOnlyIn`).
- **Loads.** `ReadOnlyIn.memLoad_of_section`: `w` bits at `off` bytes into a section of the image,
  compared with the section's bytes by the kernel (`decide +kernel` on `chunkedRead`, a chunk or
  two); `ReadOnlyIn.wordsAt_of_section` a table of words (`Refine.WordsAt`);
  `ReadOnlyIn.memLoad_of_codeRange` from any bytes of the code. `tools/lift` writes `slot_<addr>`
  in `M.Image` for each pointer slot a call or jump goes through.
- **Stores.** `ReadOnlyIn.memStore`: a store whose `StoreOk` holds keeps the bytes.
- **For `x86_refine`.** `ReadOnlyAt s code mem`: section `s` is part of the code `code` (so no
  store the VM allows writes it) and its bytes are the store's; a layout's `readOnly s` atom
  (`Refine/Atom.lean`). A store inside a `writable` region keeps it (`ReadOnlyAt.memStore`), and a
  load inside the section is the section's bytes (`ReadOnlyAt.memLoad`): `x86_refine` carries the
  atom through a block's stores and reads loads from it (`Refine/Tactic.lean`, `forwardLoad`), so
  a layout states one atom per label, not its constants. At an entry it comes from the image's
  bytes (`ReadOnlyAt.of_sections`).
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86Proofs.Lift

/-- Every byte of `code` (an image's: its code and read-only data) is the store's byte at its
address. -/
def ReadOnlyIn (code : CodeMap) (mem : Ram) : Prop :=
  ∀ x ∈ code, mem[x.1]? = some x.2

variable {code : CodeMap} {mem : Ram}

/-- The code in a machine state's memory is in its store. -/
theorem CodeIn.readOnlyIn {s : RamState} (h : CodeIn code s) : ReadOnlyIn code s.external :=
  fun x hx => (h x hx).2

/-- A program's entry (`EntryReady`, `Satisfies.routine`'s `hready`) has its code and read-only
data in memory. -/
theorem EntryReady.readOnlyIn [Bindings] {s : RamState} (h : EntryReady code s) :
    ReadOnlyIn code s.external :=
  h.code.readOnlyIn

/-- Fewer bytes. -/
theorem ReadOnlyIn.mono {code' : CodeMap} (hsub : ∀ x ∈ code', x ∈ code)
    (h : ReadOnlyIn code mem) : ReadOnlyIn code' mem :=
  fun x hx => h x (hsub x hx)

/-! ### Loads -/

/-- A load of `w` bits at `a` of bytes of the code: `v`, when those bytes are `v`'s
(`storedByte`, little-endian). -/
theorem ReadOnlyIn.memLoad_of_codeRange (h : ReadOnlyIn code mem) {a : BitVec 64}
    {bytes : List UInt8} (hin : ∀ x ∈ codeRange a bytes, x ∈ code) {w : Nat} {v : BitVec w}
    (hw : w % 8 = 0) (hlen : w / 8 ≤ bytes.length)
    (hv : ∀ i < w / 8, bytes.getD i 0 = storedByte v i) : memLoad mem a w = v := by
  apply memLoad_eq_of_memByte hw
  intro i hi
  have hb := h _ (hin _ (mem_codeRange a bytes i (by omega)))
  simp only [memByte, PhysicalMemory.read] at hb ⊢
  rw [hb, Option.getD_some, ← hv i hi, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega), Option.getD_some]

/-- The bytes `chunkedRead` reads are as many as it is asked for, within a chunk and the bytes. -/
theorem chunkedRead_length (d : Prelude.Bytes.Chunked) {off len : Nat} (hc : len ≤ d.chunkSize)
    (hle : off + len ≤ d.size) : (chunkedRead d off len).length = len := by
  rw [← chunked_toListFrom_eq_read d hc hle, chunked_toListFrom_length]

/-- The `len` bytes `chunkedRead` reads from byte `off` of a section, at their addresses, are
bytes of the section. -/
theorem codeRange_chunkedRead_sub (s : Prelude.ImageSection) {off len : Nat}
    (hc : len ≤ s.bytes.chunkSize) (hle : off + len ≤ s.bytes.size) :
    ∀ x ∈ codeRange (s.address + BitVec.ofNat 64 off) (chunkedRead s.bytes off len),
      x ∈ s.toCodeMap := by
  rw [← chunked_toListFrom_eq_read _ hc hle, ← chunked_toList_slice _ _ _ hle]
  exact codeRange_slice_subset _ _ off len

/-- A section's bytes are bytes of the sections. -/
theorem ImageSections.sub_toCodeMap {sections : Prelude.ImageSections}
    {s : Prelude.ImageSection} (hs : s ∈ sections) : ∀ x ∈ s.toCodeMap, x ∈ sections.toCodeMap :=
  fun _ hx => List.mem_flatMap.2 ⟨s, hs, hx⟩

/-- **A load from a section of the image.** `w` bits at `off` bytes into section `s` of the image
whose code is `sections.toCodeMap` (a generated image's `code`): `v`, when the section's bytes there
are `v`'s, which the kernel compares (`hv` by `decide +kernel`: `chunkedRead` reads a chunk or two
of the section's bytes, at most a chunk, `hc`). -/
theorem ReadOnlyIn.memLoad_of_section {sections : Prelude.ImageSections}
    (h : ReadOnlyIn sections.toCodeMap mem) {s : Prelude.ImageSection} (hs : s ∈ sections)
    (off : Nat) {w : Nat} {v : BitVec w} {a : BitVec 64}
    (hv : w % 8 = 0 ∧ ∀ i < w / 8, (chunkedRead s.bytes off (w / 8)).getD i 0 = storedByte v i)
    (hc : w / 8 ≤ s.bytes.chunkSize) (hle : off + w / 8 ≤ s.bytes.size)
    (ha : s.address + BitVec.ofNat 64 off = a) : memLoad mem a w = v := by
  subst ha
  exact h.memLoad_of_codeRange
    (fun x hx => ImageSections.sub_toCodeMap hs x (codeRange_chunkedRead_sub s hc hle x hx)) hv.1
    (Nat.le_of_eq (chunkedRead_length _ hc hle).symm) hv.2

/-- **A table of words in a section of the image** (`Refine.WordsAt`, a layout's `words` atom):
the `n` words of `w` bits at `off` bytes into section `s`, each compared by the kernel (`hv`,
`decide +kernel`). -/
theorem ReadOnlyIn.wordsAt_of_section {sections : Prelude.ImageSections}
    (h : ReadOnlyIn sections.toCodeMap mem) {s : Prelude.ImageSection} (hs : s ∈ sections)
    (off : Nat) {w n : Nat} {vals : Vector (BitVec w) n} {a : BitVec 64}
    (hv : w % 8 = 0 ∧ ∀ i (hi : i < n), ∀ j < w / 8,
      (chunkedRead s.bytes (off + w / 8 * i) (w / 8)).getD j 0 = storedByte vals[i] j)
    (hc : w / 8 ≤ s.bytes.chunkSize) (hle : off + w / 8 * n ≤ s.bytes.size)
    (ha : s.address + BitVec.ofNat 64 off = a) : Refine.WordsAt mem a w vals := by
  intro i hi
  have hle' : off + w / 8 * i + w / 8 ≤ s.bytes.size := by
    have : w / 8 * i + w / 8 ≤ w / 8 * n := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ hi
    omega
  refine h.memLoad_of_section hs (off + w / 8 * i) ⟨hv.1, hv.2 i hi⟩ hc hle' ?_
  rw [Refine.wordAddr, ← ha, BitVec.ofNat_add, BitVec.add_assoc]

/-- The bytes of the code are present in the store: a load's guard (`LoadOk`) inside them holds
below 4 GiB. -/
theorem ReadOnlyIn.present (h : ReadOnlyIn code mem) {x : BitVec 64 × UInt8} (hx : x ∈ code) :
    (mem[x.1]?).isSome := by
  rw [h x hx]
  rfl

/-! ### Stores -/

/-- A store that misses the code (`StoreOk`, a step equation's guard, `len` at least its bytes)
keeps the bytes of the code. -/
theorem ReadOnlyIn.memStore {a p : BitVec 64} {len codeLen n : Nat} (v : BitVec n)
    (hs : StoreOk code mem a len p codeLen) (hn : n / 8 ≤ len) (h : ReadOnlyIn code mem) :
    ReadOnlyIn code (memStore mem a v) := fun x hx => by
  rw [memStore_getElem?_of_ne mem a v x.1 fun i hi he => hs.notCode x hx i (by omega) he.symm]
  exact h x hx

/-! ### A section's bytes, for `x86_refine` -/

/-- Section `s` of read-only bytes: its bytes are bytes of the code `code` (an image's, which no
store the VM allows writes), and the store's at their addresses. A layout's `readOnly s` atom. -/
structure ReadOnlyAt (s : Prelude.ImageSection) (code : CodeMap) (mem : Ram) : Prop where
  sub : ∀ x ∈ s.toCodeMap, x ∈ code
  held : ReadOnlyIn s.toCodeMap mem

/-- A section of an image whose bytes are in the store (an entry's, `EntryReady.readOnlyIn`). -/
theorem ReadOnlyAt.of_sections {sections : Prelude.ImageSections} {s : Prelude.ImageSection}
    (hs : s ∈ sections) (h : ReadOnlyIn sections.toCodeMap mem) :
    ReadOnlyAt s sections.toCodeMap mem :=
  ⟨ImageSections.sub_toCodeMap hs, h.mono (ImageSections.sub_toCodeMap hs)⟩

/-- A store inside a writable region (`Refine.Writable`, apart from the code) keeps a section. -/
theorem ReadOnlyAt.memStore {s : Prelude.ImageSection} (h : ReadOnlyAt s code mem) {a : BitVec 64}
    {n : Nat} (v : BitVec n) (hw : Refine.Writable code mem a (n / 8)) :
    ReadOnlyAt s code (memStore mem a v) :=
  ⟨h.sub, fun x hx => by
    rw [memStore_getElem?_of_ne mem a v x.1 fun i hi he => hw.notCode x (h.sub x hx) i hi he.symm]
    exact h.held x hx⟩

/-- Whether `bytes` are `v`'s, little-endian (`storedByte`), `w` a multiple of 8: the comparison the
kernel evaluates for a load from read-only bytes (`x86_refine`'s, `ReadOnlyAt.memLoad`). -/
def bytesMatch (bytes : List UInt8) {w : Nat} (v : BitVec w) : Bool :=
  w % 8 == 0 && (List.range (w / 8)).all fun i => bytes.getD i 0 == storedByte v i

theorem bytesMatch_spec {bytes : List UInt8} {w : Nat} {v : BitVec w}
    (h : bytesMatch bytes v = true) : w % 8 = 0 ∧ ∀ i < w / 8, bytes.getD i 0 = storedByte v i := by
  simp only [bytesMatch, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1, fun i hi => h.2 i hi⟩

/-- **A load from a section of read-only bytes**: `w` bits at `off` bytes into `s`, the section's
bytes there (`hv`, compared by the kernel). -/
theorem ReadOnlyAt.memLoad {s : Prelude.ImageSection} (h : ReadOnlyAt s code mem) (off : Nat)
    {w : Nat} {v : BitVec w} {a : BitVec 64}
    (hv : w % 8 = 0 ∧ ∀ i < w / 8, (chunkedRead s.bytes off (w / 8)).getD i 0 = storedByte v i)
    (hc : w / 8 ≤ s.bytes.chunkSize) (hle : off + w / 8 ≤ s.bytes.size)
    (ha : s.address + BitVec.ofNat 64 off = a) : memLoad mem a w = v := by
  subst ha
  exact h.held.memLoad_of_codeRange (codeRange_chunkedRead_sub s hc hle) hv.1
    (Nat.le_of_eq (chunkedRead_length _ hc hle).symm) hv.2

/-- **A load's guard inside a section of read-only bytes**: the `n` bytes at `off` bytes into `s`
are present (below 4 GiB, `hlow`). -/
theorem ReadOnlyAt.loadOk {s : Prelude.ImageSection} (h : ReadOnlyAt s code mem) (off : Nat)
    {n : Nat} {a : BitVec 64} (hc : n ≤ s.bytes.chunkSize) (hle : off + n ≤ s.bytes.size)
    (ha : s.address + BitVec.ofNat 64 off = a) (hlow : a.toNat + n ≤ 2 ^ 32) : LoadOk mem a n := by
  subst ha
  refine ⟨hlow, fun i hi => ?_⟩
  have hx := codeRange_chunkedRead_sub s hc hle _ (mem_codeRange _ _ i
    (by rw [chunkedRead_length _ hc hle]; exact hi))
  rw [h.held _ hx]
  rfl

end X86Proofs
