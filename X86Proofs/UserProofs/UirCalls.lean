import X86Proofs.UserProofs.Memcpy
import X86Proofs.UserProofs.Memset
import X86Proofs.VM.Refine.AtomCore
import X86Proofs.Uir.Refine.Layout
import X86Proofs.Uir.Libc

/-!
# `memcpy` and `memset` for UIR callers: their contracts in atoms

The registry's `memcpy` and `memset` (`Memcpy.lean`, `Memset.lean`) are contracts with their
frames over the machine's memory (`MemcpyOk`, the memory at the return `memCopy` of the memory at
entry). A UIR caller calls them by their specifications (`Uir.Libc.memcpy`, `Uir.Libc.memset`,
`X86Proofs/Uir/Libc.lean`) and states its buffers as lists of bytes at addresses
(`Atom.list a 8 bs`, `Uir/Refine/Layout.lean`). The **bridges** here put each contract in those
atoms, once (`AtomCore`, `VM/Refine/AtomCore.lean`):

* `memcpyAtoms`: at the entry the `n` source bytes `xs` at RSI (`Atom.list`, `n` RDX), the source
  readable, the destination writable, the two apart, the destination apart from the return slot;
  at the return RAX the destination and the `xs` at it; the footprint the destination.
* `memsetAtoms`: at the entry the destination writable and apart from the return slot; at the
  return RAX the destination and `n` bytes of RSI's low byte at it.

`memcpy_atoms` and `memset_atoms` are the contracts with the ABI's shape
(`memcpy_satisfies_framed`, `memset_satisfies_framed`) in these atoms
(`Satisfies.toAtomCore_withAbiShape`): what `uir_refine` uses at a call by specification, the
specification's result on the caller's memory and the post's atoms the same lists. The machine's
facts: `ListAt.memCopy` (after a copy the destination holds the source's words, at any width),
`ListAt.memFill` (after a fill of bytes, `List.replicate`).
-/

namespace X86Proofs.UserProofs.UirCalls

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open X86Proofs.Refine (Atom)
open X86Proofs.UserProofs.Memcpy (MemcpyOk memcpyCore memcpy_satisfies_framed)
open X86Proofs.UserProofs.Memset (MemsetOk memsetCore memset_satisfies_framed)

/-! ### Lists of words after a copy and a fill -/

/-- **After a copy** of the `w / 8 * xs.length` bytes of a list of `w`-bit words at `src` to `dst`,
the destination holds the list (the range not wrapping). -/
theorem ListAt.memCopy {m : Ram} {src : BitVec 64} {w : Nat} {xs : List (BitVec w)}
    (h : Uir.ListAt m src w xs) (dst : BitVec 64) {n : Nat} (hn : w / 8 * xs.length = n)
    (hlen : n ≤ 2 ^ 64) : Uir.ListAt (Lift.memCopy m dst src n) dst w xs := by
  intro i hi
  rw [← h i hi]
  apply memLoad_congr
  intro j hj
  have hij : w / 8 * i + j < n := by
    have : w / 8 * (i + 1) ≤ w / 8 * xs.length := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_succ] at this
    omega
  rw [add_ofNat_add, add_ofNat_add, memByte_ram, memCopy_getElem?_inside m dst src hlen hij]
  rfl

/-- **After a fill** of `n` bytes `c` at `dst`, it holds `n` copies of `c` (the range not
wrapping). -/
theorem ListAt.memFill (m : Ram) (dst : BitVec 64) (c : BitVec 8) {n : Nat} (hn : n ≤ 2 ^ 64) :
    Uir.ListAt (Lift.memFill m dst c n) dst 8 (List.replicate n c) := by
  intro i hi
  rw [List.length_replicate] at hi
  rw [memLoad_8, show 8 / 8 * i = i by omega, memByte_ram, memFill_getElem?_inside m dst c hn hi]
  simp [List.getD_eq_getElem?_getD, hi]

/-! ### `memcpy` -/

/-- **`memcpy`'s contract in atoms**: at its entry the `n` bytes `xs` at RSI (`n` its RDX), RSI's
`n` bytes readable and RDI's writable, the two apart, RDI's apart from the return slot; at its
return RAX is RDI and RDI's `n` bytes are `xs`; it writes RDI's `n` bytes. -/
def memcpyAtoms : AtomCore where
  Ctx := List (BitVec 8)
  pre xs fr := [Atom.list fr.rsi 8 xs, .fact (xs.length = fr.rdx.toNat),
    .readable fr.rsi fr.rdx.toNat, .writable fr.rdi fr.rdx.toNat,
    .fact (fr.rsi.toNat + fr.rdx.toNat ≤ fr.rdi.toNat ∨
      fr.rdi.toNat + fr.rdx.toNat ≤ fr.rsi.toNat),
    .fact (fr.rdi.toNat + fr.rdx.toNat ≤ fr.rsp.toNat ∨ fr.rsp.toNat + 8 ≤ fr.rdi.toNat)]
  post xs fr := [.gpr 0 fr.rdi, Atom.list fr.rdi 8 xs]
  footprint _ fr := [⟨fr.rdi.toNat, fr.rdx.toNat⟩]

/-- **The bridge**: `memcpy`'s registered contract (`memcpy_satisfies_framed`) in atoms
(`memcpyAtoms`), with the ABI's shape. -/
theorem memcpy_atoms (img : Image Ram) (π : Placement)
    (h : img.entry "memcpy" = some ⟨Memcpy.Lifted.Fn.memcpy.fn, π⟩)
    (hplaced : Memcpy.Lifted.Fn.memcpy.code.Placed π img.code) :
    Satisfies img "memcpy"
      (Memcpy.Lifted.Fn.memcpy.frameInfo.withFrame img.code
        (memcpyAtoms.toCore img.code).withAbiShape) := by
  refine (memcpy_satisfies_framed img π h hplaced).toAtomCore_withAbiShape
    fun fr xs args hframe hpre => ?_
  have hslot : Refine.Readable fr.original fr.rsp 8 := by
    simp only [FrameInfo.entryAtoms, FrameInfo.frameAtoms, FrameInfo.stackAtoms,
      Refine.Atom.All, Refine.Atom.Holds, List.cons_append, List.nil_append,
      List.append_assoc] at hframe
    exact hframe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [memcpyAtoms, Refine.Atom.All, Refine.Atom.Holds] at hpre
  obtain ⟨hl, hn, hr, hw, hap, hs, -⟩ := hpre
  refine ⟨(), ⟨⟨hr.low, hw.readable.low, hr.present, hw.readable.present, hap, hw.tables,
    hw.notCode⟩, ?_⟩, Refine.RegionsWithin.refl _, fun o _ ⟨h0, hst⟩ => ?_⟩
  · exact RangeApart.of_toNat (by have := hw.readable.low; omega) (by have := hslot.low; omega) hs
  · simp only [memcpyAtoms, Refine.Atom.All, Refine.Atom.Holds, and_true]
    refine ⟨h0, ?_⟩
    rw [hst]
    exact ListAt.memCopy hl fr.rdi (by omega) (by have := hw.readable.low; omega)

/-! ### `memset` -/

/-- **`memset`'s contract in atoms**: at its entry RDI's `n` bytes writable (`n` its RDX), apart
from the return slot; at its return RAX is RDI and RDI's `n` bytes are RSI's low byte; it writes
RDI's `n` bytes. -/
def memsetAtoms : AtomCore where
  Ctx := Unit
  pre _ fr := [.writable fr.rdi fr.rdx.toNat,
    .fact (fr.rdi.toNat + fr.rdx.toNat ≤ fr.rsp.toNat ∨ fr.rsp.toNat + 8 ≤ fr.rdi.toNat)]
  post _ fr := [.gpr 0 fr.rdi,
    Atom.list fr.rdi 8 (List.replicate fr.rdx.toNat (fr.rsi.setWidth 8))]
  footprint _ fr := [⟨fr.rdi.toNat, fr.rdx.toNat⟩]

/-- **The bridge**: `memset`'s registered contract (`memset_satisfies_framed`) in atoms
(`memsetAtoms`), with the ABI's shape. -/
theorem memset_atoms (img : Image Ram) (π : Placement)
    (h : img.entry "memset" = some ⟨Memset.Lifted.Fn.memset.fn, π⟩)
    (hplaced : Memset.Lifted.Fn.memset.code.Placed π img.code) :
    Satisfies img "memset"
      (Memset.Lifted.Fn.memset.frameInfo.withFrame img.code
        (memsetAtoms.toCore img.code).withAbiShape) := by
  refine (memset_satisfies_framed img π h hplaced).toAtomCore_withAbiShape
    fun fr _ args hframe hpre => ?_
  have hslot : Refine.Readable fr.original fr.rsp 8 := by
    simp only [FrameInfo.entryAtoms, FrameInfo.frameAtoms, FrameInfo.stackAtoms,
      Refine.Atom.All, Refine.Atom.Holds, List.cons_append, List.nil_append,
      List.append_assoc] at hframe
    exact hframe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [memsetAtoms, Refine.Atom.All, Refine.Atom.Holds] at hpre
  obtain ⟨hw, hs, -⟩ := hpre
  refine ⟨(), ⟨⟨hw.readable.low, hw.readable.present, hw.tables, hw.notCode⟩, ?_⟩,
    Refine.RegionsWithin.refl _, fun o _ ⟨h0, hst⟩ => ?_⟩
  · exact RangeApart.of_toNat (by have := hw.readable.low; omega) (by have := hslot.low; omega) hs
  · simp only [memsetAtoms, Refine.Atom.All, Refine.Atom.Holds, Uir.listField_holds, and_true]
    refine ⟨h0, ?_⟩
    rw [hst]
    exact ListAt.memFill _ _ _ (by have := hw.readable.low; omega)

end X86Proofs.UserProofs.UirCalls
