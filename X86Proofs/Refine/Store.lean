import X86Proofs.Lift.IR
import X86Proofs.Refine.StoreAttr

/-!
# Memory facts for refinement

The lifted IR's store is the machine's memory (`Ram`, `Lift/IR.lean`), and a block leaves it as a
chain of `memStore`s (and `memCopy`, `memFill`) on the store it started with. A layout
(`VM/Refine/Layout.lean`) states what an upper level's values are in it, and `x86_refine`
(`Refine/Tactic.lean`) proves these facts after the blocks' stores. The facts:

- **Regions.** `InRegion r a n`: the `n` bytes at `a` lie inside the region `r`, as numbers, without
  wrapping past `2 ^ 64`; `InRegions regions a n`: inside one of them; `Outside regions a n`: apart
  from all of them; `RegionsWithin small big`: each of `small` inside one of `big`.
- **Frames.** `RamWriteFrame original mem regions`: `mem` agrees with `original` outside
  `regions`, and keeps every byte present in it: what a run that writes only inside `regions`
  leaves (lean-x86's `Prelude.MemoryWriteFrame` of two states, stated of their memories, with the
  regions a list; `RamWriteFrame.memoryWriteFrame` converts). A store
  inside the regions keeps it, frames compose when the second's regions lie inside the first's,
  and a load outside the regions reads `original` (`Refine/Lemma/Store.lean`).
- **Accesses.** `Readable mem a len`: the `len` bytes at `a` are present and below 4 GiB, so the
  guard of a load inside them holds (`LoadOk`); `Writable code mem a len`: also apart from the
  page-table entries (`PageTableEntriesApart`) and the code, so the guard of a store inside them
  holds (`StoreOk`) once the store misses its own instruction, which is arithmetic on the address.
- **Arrays.** `WordsAt mem base w vs`: the words of `vs`, of `w` bits each, at `base`, word `i` at
  `wordAddr base w i`.

`x86_refine`'s normal form (`refine_norm`, `Refine/Tactic.lean`, by the lemmas of the simp set
`store_norm` and `RamWriteFrame.memLoad_eq` of `Refine/Lemma/Store.lean`) reads loads after stores:
the stored value at the same address and width, the store skipped where the bytes are apart
(`RangeApart`: offsets of one base by evaluation, two regions apart, else by `omega` from the facts
in context), and a call's frame skipped where the load lies outside its regions.
-/

namespace X86Proofs.Refine

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift Prelude

/-! ### Regions -/

/-- The `n` bytes at `a` lie inside the region `r`, as numbers, not wrapping past `2 ^ 64`. -/
def InRegion (r : MemoryRegion) (a : BitVec 64) (n : Nat) : Prop :=
  r.start ≤ a.toNat ∧ a.toNat + n ≤ r.start + r.size ∧ a.toNat + n ≤ 2 ^ 64

/-- The `n` bytes at `a` lie inside one of `regions`. -/
def InRegions (regions : List MemoryRegion) (a : BitVec 64) (n : Nat) : Prop :=
  ∃ r ∈ regions, InRegion r a n

/-- The `n` bytes at `a`, not wrapping past `2 ^ 64`, lie apart from each of `regions`. -/
def Outside (regions : List MemoryRegion) (a : BitVec 64) (n : Nat) : Prop :=
  a.toNat + n ≤ 2 ^ 64 ∧ ∀ r ∈ regions, a.toNat + n ≤ r.start ∨ r.start + r.size ≤ a.toNat

/-- Each of the regions `small` lies inside one of `big`. -/
def RegionsWithin (small big : List MemoryRegion) : Prop :=
  ∀ r ∈ small, ∃ r' ∈ big, r'.start ≤ r.start ∧ r.start + r.size ≤ r'.start + r'.size

/-! ### Frames -/

/-- Memory `mem` agrees with `original` outside `regions`, and every byte present in `original` is
present in `mem`: what a run that writes only inside `regions` leaves. `Prelude.MemoryWriteFrame`
at the level of `Ram` (`RamWriteFrame.memoryWriteFrame`). -/
structure RamWriteFrame (original mem : Ram) (regions : List MemoryRegion) : Prop where
  outside : ∀ x : BitVec 64, Outside regions x 1 → mem[x]? = original[x]?
  present : ∀ x : BitVec 64, (original[x]?).isSome → (mem[x]?).isSome

/-! ### Accesses -/

/-- The `len` bytes at `a` of `mem` are present and below 4 GiB: the guard of a load inside them
holds. It states what `LoadOk` does, but as a region (an atom of a layout, `x86_refine`'s
hypotheses of regions, which it finds by this head) rather than a guard (a lifted block's goal, by
`LoadOk`); `LoadOk.of_region` reads a part of one as the other. -/
structure Readable (mem : Ram) (a : BitVec 64) (len : Nat) : Prop where
  low : a.toNat + len ≤ 2 ^ 32
  present : ∀ i < len, (mem[a + BitVec.ofNat 64 i]?).isSome

/-- The `len` bytes at `a` of `mem` are readable, apart from the page-table entries and from every
byte of the code `code`: the guard of a store inside them holds once the store misses its own
instruction. -/
structure Writable (code : CodeMap) (mem : Ram) (a : BitVec 64) (len : Nat) : Prop where
  readable : Readable mem a len
  tables : PageTableEntriesApart a.toNat len
  notCode : ∀ x ∈ code, ∀ i < len, x.1 ≠ a + BitVec.ofNat 64 i

/-! ### Arrays -/

/-- The address of word `i` of an array of `width`-bit words at `base`. -/
def wordAddr (base : BitVec 64) (width i : Nat) : BitVec 64 :=
  base + BitVec.ofNat 64 (width / 8 * i)

/-- The `n` words of `width` bits at `base` in `mem` are `vals`. -/
def WordsAt (mem : Ram) (base : BitVec 64) (width : Nat) {n : Nat}
    (vals : Vector (BitVec width) n) : Prop :=
  ∀ i (h : i < n), memLoad mem (wordAddr base width i) width = vals[i]

end X86Proofs.Refine
