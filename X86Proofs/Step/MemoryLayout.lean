import X86.Machine.Ram
import X86.Machine.State

/-!
# The layout of a memory

What the library asks of a memory `σ` by itself, with no processor in sight: `MemoryLayout σ`.
The machine models (`MemoryModel`, `DataModel`) extend it with what the processor does; the
program layer's frame conditions (`AgreesExcept`) need only this.

- `limit`: the addresses the library's lemmas cover lie below it (4 GiB on the bare machine, the
  user address limit for a LinuxUser process).
- `CodeByte m a b`: byte `a` of `m` is `b` and may be fetched as code.
- **Storage cells.** A byte write changes one cell, and a linear address resolves to a cell. On
  the bare machine a cell is a physical address, which is the linear address. In a LinuxUser
  process a cell is a byte of a backing page, and two linear addresses may resolve to the same
  cell (two mappings of one page), so what a write leaves alone is stated over cells:
  `cellByte m c` is the byte in cell `c`, and `Touches m P c` says some linear address in the set
  `P` resolves to `c`.
- `Grows m m'`: `m'` has the layout of `m` (the same cells behind the same addresses) and every
  byte present in `m`; only cell contents differ. Layout facts carry over (`touches_of_grows`).
- **Writes.** A byte write keeps the layout (`grows_write`) and leaves every cell its address does
  not resolve to (`cellByte_write`), whichever other addresses resolve to it.
-/

namespace X86Proofs

open X86 X86.Machine

/-- What the library asks of a memory `σ` by itself: its address limit, its code bytes and its
storage cells. Each law is proved once per memory. -/
class MemoryLayout (σ : Type) [PhysicalMemory σ] where
  /-- The addresses the library's lemmas cover lie below `limit`. -/
  limit : Nat
  /-- The limit is an address bound: adding an offset below it does not wrap. -/
  limit_le : limit ≤ 2 ^ 64
  /-- 4 GiB of addresses lie above the limit, so a byte string that starts below it and is
  shorter than 4 GiB does not wrap. -/
  limit_room : limit + 2 ^ 32 ≤ 2 ^ 64
  /-- Byte `address` of the memory is `byte`, and may be fetched as an instruction byte. -/
  CodeByte : σ → BitVec 64 → UInt8 → Prop
  /-- A byte write removes no byte of memory. -/
  write_present : ∀ (m : σ) (a a' : BitVec 64) (b : UInt8),
    (PhysicalMemory.read m a').isSome → (PhysicalMemory.read (PhysicalMemory.write m a b) a').isSome
  /-- The storage cells of the memory: what one byte write changes. -/
  Cell : Type
  /-- The byte in a cell, if the cell holds one. -/
  cellByte : σ → Cell → Option UInt8
  /-- Some linear address in the set `addresses` resolves to `cell`. -/
  Touches : σ → (BitVec 64 → Prop) → Cell → Prop
  /-- `m'` has the layout of `m` and every byte present in `m`. -/
  Grows : σ → σ → Prop
  grows_refl : ∀ m, Grows m m
  grows_trans : ∀ {a b c : σ}, Grows a b → Grows b c → Grows a c
  /-- The cell an address resolves to is a fact of the layout. -/
  touches_of_grows : ∀ {m m' : σ}, Grows m m' → ∀ (addresses : BitVec 64 → Prop) (cell : Cell),
    Touches m' addresses cell → Touches m addresses cell
  /-- More addresses touch more cells. -/
  touches_mono : ∀ {m : σ} {addresses addresses' : BitVec 64 → Prop} {cell : Cell},
    (∀ x, addresses x → addresses' x) → Touches m addresses cell → Touches m addresses' cell
  /-- A byte write keeps the layout. -/
  grows_write : ∀ (m : σ) (a : BitVec 64) (b : UInt8), Grows m (PhysicalMemory.write m a b)
  /-- A byte write leaves every cell its address does not resolve to. -/
  cellByte_write : ∀ (m : σ) (a : BitVec 64) (b : UInt8) (cell : Cell),
    ¬ Touches m (· = a) cell → cellByte (PhysicalMemory.write m a b) cell = cellByte m cell
  /-- No address touches a cell through an empty set. -/
  touches_empty : ∀ {m : σ} {cell : Cell}, ¬ Touches m (fun _ => False) cell
  /-- A code byte stays a code byte while the layout is kept and the cells its address resolves
  to keep their bytes. -/
  codeByte_of_cells : ∀ {m m' : σ} {a : BitVec 64} {b : UInt8}, Grows m m' →
    (∀ cell, Touches m (· = a) cell → cellByte m' cell = cellByte m cell) →
    CodeByte m a b → CodeByte m' a b

/-- The memory's address limit, with the memory explicit: 4 GiB on the bare machine. -/
abbrev memoryLimit (σ : Type) [PhysicalMemory σ] [MemoryLayout σ] : Nat :=
  MemoryLayout.limit (σ := σ)

/-- The bare machine's memory: addresses below 4 GiB, a code byte is a byte present in RAM, a
cell is a physical address (the linear address itself), and memory grows by keeping its bytes
present. -/
instance : MemoryLayout Ram where
  limit := 2 ^ 32
  limit_le := by decide
  limit_room := by decide
  CodeByte memory address byte := memory[address]? = some byte
  write_present m a a' b h := by
    change ((m.insert a b)[a']?).isSome
    rw [Std.ExtHashMap.getElem?_insert]
    split
    · rfl
    · exact h
  Cell := BitVec 64
  cellByte memory cell := memory[cell]?
  Touches _ addresses cell := addresses cell
  Grows m m' := ∀ x : BitVec 64, (m[x]?).isSome → (m'[x]?).isSome
  grows_refl _ := fun _ h => h
  grows_trans h₁ h₂ := fun x hx => h₂ x (h₁ x hx)
  touches_of_grows _ _ _ h := h
  touches_mono h ht := h _ ht
  grows_write m a b x h := by
    change ((m.insert a b)[x]?).isSome
    rw [Std.ExtHashMap.getElem?_insert]
    split
    · rfl
    · exact h
  cellByte_write m a b cell h := by
    change (m.insert a b)[cell]? = m[cell]?
    rw [Std.ExtHashMap.getElem?_insert]
    split
    · rename_i he
      exact absurd (beq_iff_eq.mp he).symm h
    · rfl
  touches_empty h := h
  codeByte_of_cells _ h hb := (h _ rfl).trans hb

/-- On the bare machine a code byte is a byte present in RAM. -/
theorem codeByte_ram (memory : Ram) (address : BitVec 64) (byte : UInt8) :
    MemoryLayout.CodeByte memory address byte ↔ memory[address]? = some byte :=
  Iff.rfl

/-- On the bare machine the address limit is 4 GiB. A `simp` lemma, so that arithmetic on the
bare machine sees the number. -/
@[simp] theorem memoryLimit_ram : memoryLimit Ram = 2 ^ 32 :=
  rfl

end X86Proofs
