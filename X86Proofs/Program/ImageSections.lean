import X86Proofs.Program.Entry

/-!
# A program's sections: `fetchByte` against the code map

lean-x86 gives a program's image two ways (`Prelude/ImageSections.lean`): `ImageSections.toCodeMap`,
the code map the library's code facts are over (`CodeIn`, `EntryReady.of_sections`), and
`ImageSections.fetchByte`, a byte by its offset in the first section that holds it, which
statements load the program with (`ProgramLoaded`,
`∀ address byte, programSections.fetchByte address = some byte → s.external[address]? = some
byte`) and name its addresses with (`InProgram address`,
`∃ byte, programSections.fetchByte address = some byte`). This file says how the two meet:

- `ImageSections.exists_fetchByte_of_mem_toCodeMap`: an address of the code map has a byte by
  `fetchByte`, for sections below 4 GiB (`SectionsLow`);
- `ImageSections.fetchByte_of_mem_toCodeMap`: it is the code map's byte, for sections also apart
  from one another (`SectionsApart`, decidable, one comparison per pair of sections), so that the
  first section that holds an address is the only one;
- `CodeSections code sections`: an image's code is the code map of sections below 4 GiB and apart
  (`by decide` but for the equation, which a lift states as its `Image.code_eq`).
  `CodeSections.loaded` turns a `fetchByte` loading into the code map's, `CodeSections.inProgram`
  says each code byte's address is in the program, and `CodeSections.entryReady` gives
  `EntryReady` from a statement's machine hypotheses (`EntryReady.of_decodable`).
-/

/-! ### One section -/

namespace Prelude.ImageSection

open X86 X86.Machine X86.UserProcess X86Proofs

/-- An address of a section's code map is inside the section, when the section does not wrap
around the address space. -/
theorem contains_of_mem_toCodeMap {s : ImageSection}
    (hlow : s.address.toNat + s.bytes.size ≤ 2 ^ 64)
    {x : BitVec 64 × UInt8} (h : x ∈ s.toCodeMap) :
    s.address.toNat ≤ x.1.toNat ∧ x.1.toNat < s.address.toNat + s.bytes.size := by
  obtain ⟨i, hi, hx⟩ := exists_of_mem_codeRange h
  rw [chunked_toList_length] at hi
  rw [hx, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- A byte of a section's code map is `fetchByte`'s at its address. -/
theorem fetchByte_of_mem_toCodeMap {s : ImageSection}
    (hlow : s.address.toNat + s.bytes.size ≤ 2 ^ 64)
    {a : BitVec 64} {b : UInt8} (h : (a, b) ∈ s.toCodeMap) : s.fetchByte a = some b := by
  obtain ⟨i, hi⟩ := (mem_codeRange_iff _ _ _).1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
  have hlen : i.val < s.bytes.size := chunked_toList_length s.bytes ▸ i.isLt
  rw [ImageSection.fetchByte, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), chunked_get?_eq_some hlen, chunked_getElem_toList]

/-- `fetchByte` has no byte outside a section that does not wrap around the address space. -/
theorem fetchByte_eq_none {s : ImageSection} (hlow : s.address.toNat + s.bytes.size ≤ 2 ^ 64)
    {a : BitVec 64}
    (h : ¬ (s.address.toNat ≤ a.toNat ∧ a.toNat < s.address.toNat + s.bytes.size)) :
    s.fetchByte a = none := by
  rw [ImageSection.fetchByte]
  refine chunked_get?_eq_none ?_
  rw [BitVec.toNat_sub]
  have := a.isLt
  by_cases hle : s.address.toNat ≤ a.toNat
  · rw [show 2 ^ 64 - s.address.toNat + a.toNat = 2 ^ 64 + (a.toNat - s.address.toNat) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

end Prelude.ImageSection

namespace X86Proofs

open X86 X86.Machine X86.UserProcess Prelude

/-! ### Sections -/

/-- No two sections share an address: each pair lies one before the other. Decidable, one
comparison per pair. -/
def SectionsApart (sections : ImageSections) : Prop :=
  sections.Pairwise fun s t =>
    s.address.toNat + s.bytes.size ≤ t.address.toNat ∨
      t.address.toNat + t.bytes.size ≤ s.address.toNat

instance (sections : ImageSections) : Decidable (SectionsApart sections) :=
  inferInstanceAs (Decidable (List.Pairwise _ sections))

end X86Proofs

namespace Prelude.ImageSections

open X86 X86.Machine X86.UserProcess X86Proofs

/-- An entry of the sections' code map is an entry of one section's (`toCodeMap` is the sections'
concatenation; this module owns its unfolding, `tools/lint/unfold_once.py`). -/
theorem mem_toCodeMap {sections : ImageSections} {x : BitVec 64 × UInt8} :
    x ∈ sections.toCodeMap ↔ ∃ s, s ∈ sections ∧ x ∈ s.toCodeMap := by
  simp only [ImageSections.toCodeMap, List.mem_flatMap]

/-- An address of the sections' code map has a byte by `fetchByte`, for sections below 4 GiB:
the address is in the program as a statement's `InProgram` says. -/
theorem exists_fetchByte_of_mem_toCodeMap {sections : ImageSections} (hlow : SectionsLow sections)
    {x : BitVec 64 × UInt8} (h : x ∈ sections.toCodeMap) :
    ∃ b, sections.fetchByte x.1 = some b := by
  induction sections with
  | nil => exact absurd h List.not_mem_nil
  | cons s rest ih =>
    have hs : s.address.toNat + s.bytes.size ≤ 2 ^ 64 := by
      have := hlow s List.mem_cons_self
      simp only [userAddressLimit_eq] at this
      omega
    simp only [ImageSections.toCodeMap, List.flatMap_cons, List.mem_append] at h
    rcases h with h | h
    · exact ⟨x.2, by
        rw [ImageSections.fetchByte, ImageSection.fetchByte_of_mem_toCodeMap hs h]; rfl⟩
    · obtain ⟨b, hb⟩ := ih (fun t ht => hlow t (List.mem_cons_of_mem s ht)) h
      rw [ImageSections.fetchByte, hb]
      cases s.fetchByte x.1 with
      | none => exact ⟨b, rfl⟩
      | some b' => exact ⟨b', rfl⟩

/-- **A byte of the sections' code map is `fetchByte`'s at its address**, for sections below 4 GiB
and apart: the code map's bytes are what a `fetchByte` loading (a statement's `ProgramLoaded`)
puts in memory. -/
theorem fetchByte_of_mem_toCodeMap {sections : ImageSections} (hlow : SectionsLow sections)
    (hapart : SectionsApart sections) {a : BitVec 64} {b : UInt8}
    (h : (a, b) ∈ sections.toCodeMap) : sections.fetchByte a = some b := by
  induction sections with
  | nil => exact absurd h List.not_mem_nil
  | cons s rest ih =>
    have low (t : ImageSection) (ht : t ∈ s :: rest) :
        t.address.toNat + t.bytes.size ≤ 2 ^ 64 := by
      have := hlow t ht
      simp only [userAddressLimit_eq] at this
      omega
    obtain ⟨hs, hrest⟩ := List.pairwise_cons.1 hapart
    simp only [ImageSections.toCodeMap, List.flatMap_cons, List.mem_append] at h
    rcases h with h | h
    · rw [ImageSections.fetchByte, ImageSection.fetchByte_of_mem_toCodeMap (low s
        List.mem_cons_self) h]
      rfl
    · obtain ⟨t, ht, htm⟩ := List.mem_flatMap.1 h
      have hin := ImageSection.contains_of_mem_toCodeMap (low t (List.mem_cons_of_mem s ht)) htm
      have hnone : s.fetchByte a = none :=
        ImageSection.fetchByte_eq_none (low s List.mem_cons_self) fun hc => by
          rcases hs t ht with hst | hts <;> simp only at hin <;> omega
      rw [ImageSections.fetchByte, hnone,
        ih (fun t ht => hlow t (List.mem_cons_of_mem s ht)) hrest h]
      rfl

end Prelude.ImageSections

namespace X86Proofs

open X86 X86.Machine X86.UserProcess Prelude

/-! ### An image's code as sections -/

/-- An image's code `code` is the code map of the sections `sections`, which lie below 4 GiB and
apart. For a lift with `--sections-namespace` of an extraction,
`⟨Lifted.code_eq, by decide, by decide⟩`. -/
structure CodeSections (code : CodeMap) (sections : ImageSections) : Prop where
  /-- The code is the sections' code map. -/
  code : code = sections.toCodeMap
  /-- The sections lie below 4 GiB. -/
  low : SectionsLow sections
  /-- No two sections share an address. -/
  apart : SectionsApart sections

namespace CodeSections

variable {code : CodeMap} {sections : ImageSections}

/-- The code lies below 4 GiB. -/
theorem codeLow (h : CodeSections code sections) : CodeLow code :=
  h.code ▸ h.low.codeLow

/-- A `fetchByte` loading of the sections (a statement's `ProgramLoaded`) loads the code. -/
theorem loaded (h : CodeSections code sections) {mem : Ram}
    (hloaded : ∀ a b, sections.fetchByte a = some b → mem[a]? = some b) :
    ∀ a b, (a, b) ∈ code → mem[a]? = some b := fun a b hx =>
  hloaded a b (ImageSections.fetchByte_of_mem_toCodeMap h.low h.apart (h.code ▸ hx))

/-- Every byte of the code is at an address of the sections (a statement's `InProgram`). -/
theorem inProgram (h : CodeSections code sections) :
    ∀ x ∈ code, ∃ b, sections.fetchByte x.1 = some b := fun _ hx =>
  ImageSections.exists_fetchByte_of_mem_toCodeMap h.low (h.code ▸ hx)

end CodeSections

/-! ### Entry from a statement's machine hypotheses -/

/-- `EntryReady` from what statements assume of the machine
(`SupportedIntegerMachineState`, `MachineRamUnitStrideDecodable`: no SMRR range blocking memory,
write-back RAM, the decoder's LZCNT query answered) and a code in memory below 4 GiB. -/
theorem EntryReady.of_decodable [bindings : Bindings] {code : CodeMap} {s : RamState}
    (hMachine : SupportedIntegerMachineState bindings.processor s)
    (hBindings : MachineRamUnitStrideDecodable bindings s)
    (hloaded : ∀ a b, (a, b) ∈ code → s.external[a]? = some b) (hlow : CodeLow code) :
    EntryReady code s :=
  EntryReady.of_supported hMachine hBindings.smrr hBindings.memoryType hBindings.leadingZeroCount
    hloaded hlow

/-- `EntryReady` from a statement's machine hypotheses and its `fetchByte` loading of the sections
(ChaCha20Poly1305's and P256's `ProgramLoaded`). -/
theorem CodeSections.entryReady [bindings : Bindings] {code : CodeMap} {sections : ImageSections}
    {s : RamState} (h : CodeSections code sections)
    (hMachine : SupportedIntegerMachineState bindings.processor s)
    (hBindings : MachineRamUnitStrideDecodable bindings s)
    (hloaded : ∀ a b, sections.fetchByte a = some b → s.external[a]? = some b) :
    EntryReady code s :=
  EntryReady.of_decodable hMachine hBindings (h.loaded hloaded) h.codeLow

end X86Proofs
