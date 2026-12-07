import X86Proofs.Refine.Store
import X86Proofs.Refine.ReadOnly
import X86Proofs.Refine.LayoutAttr
import X86Proofs.Refine.Field

/-!
# Atoms: what a lifted location holds

A layout (`VM/Refine/Layout.lean`), a frame (`VM/Frame.lean`) and an invariant
(`VM/Refine/Inv.lean`) say what a location of a lifted function holds, given an activation's
constants, as a list of **atoms**, so that `x86_refine` (`VM/Refine/Tactic.lean`) can introduce and
close them one by one:

- `reg r v`: register `r` (a position of `Lift/Reg.lean`, 0–15 the general-purpose registers)
  holds `v` (`Atom.gpr r x` for a 64-bit `x`);
- `low r w v`: the low `w` bits of register `r` are `v` (a 32-bit value in a register whose upper
  half is unknown, as a `u32` argument);
- `mem a w v`: the `w` bits at `a` are `v`;
- `words a w vs`: the words `vs` of `w` bits at `a` (`WordsAt`);
- `readable a len`, `writable a len`: the guards of the loads, and of the stores, inside the `len`
  bytes at `a` hold (`Readable`, `Writable`, `Refine/Store.lean`);
- `readOnly s`: section `s` of the image's read-only bytes (its code, its read-only data) is part
  of the code and in memory (`ReadOnlyAt`, `Refine/ReadOnly.lean`): `x86_refine` carries it
  through the stores, which a `writable` region keeps off the code, and reads a load inside it as
  the section's bytes, so a layout states one atom for its constants;
- `fact p`: a proposition about the context and the values;
- `field F`: a fact about memory with the bytes it reads (`Field`, `Refine/Field.lean`), carried
  through a block's stores and a call's write frame where they miss its bytes, as a load of them
  would be; `Atom.bytes a bs`, the bytes at `a` are `bs`.

`Atom.Holds code args mem a`: the atom holds of a location's registers `args` and memory `mem`, the
image's code `code` (which a `writable` atom's bytes miss); `Atom.All`, every atom of a list. Their
lemmas are in `Refine/Lemma/Atom.lean`.
-/

namespace X86Proofs.Refine

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift Prelude

/-- One fact about a lifted location's registers and memory. -/
inductive Atom where
  | reg (r : Fin Reg.count) (v : Value)
  | low (r : Fin Reg.count) (width : Nat) (v : BitVec width)
  | mem (address : BitVec 64) (width : Nat) (value : BitVec width)
  | words (address : BitVec 64) (width : Nat) {n : Nat} (values : Vector (BitVec width) n)
  | readable (address : BitVec 64) (length : Nat)
  | writable (address : BitVec 64) (length : Nat)
  | fact (p : Prop)
  | readOnly (s : ImageSection)
  | field (F : Field)

/-- General-purpose register `r` holds the 64-bit value `v`. -/
abbrev Atom.gpr (r : Fin Reg.count) (v : BitVec 64) : Atom := .reg r ⟨64, v⟩

/-- The `n` bytes at `a` are `bs` (`Field.bytes`): a field. -/
abbrev Atom.bytes (a : BitVec 64) {n : Nat} (bs : Vector UInt8 n) : Atom :=
  .field (Field.bytes a bs)

/-- An atom holds of lifted registers `args` and memory `mem`, on the image's code `code`. -/
def Atom.Holds (code : CodeMap) (args : Values Value Reg.count) (mem : Ram) : Atom → Prop
  | .reg r v => args[r] = v
  | .low r w v => args[r].get w = v
  | .mem a w v => memLoad mem a w = v
  | .words a w vs => WordsAt mem a w vs
  | .readable a len => Readable mem a len
  | .writable a len => Writable code mem a len
  | .fact p => p
  | .readOnly s => ReadOnlyAt s code mem
  | .field F => F.holds mem

/-- Every atom of a list holds. -/
def Atom.All (code : CodeMap) (args : Values Value Reg.count) (mem : Ram) : List Atom → Prop
  | [] => True
  | a :: as => a.Holds code args mem ∧ Atom.All code args mem as

end X86Proofs.Refine
