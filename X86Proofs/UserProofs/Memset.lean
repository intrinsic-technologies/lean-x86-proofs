import X86Proofs.UserProofs.Memset.Lifted
import X86Proofs.UserProofs.Memory
import X86Proofs.VM.CallSite
import X86Proofs.VM.Present
import X86Proofs.VM.Registry
import X86Proofs.VM.Refine.CallChain

/-!
# `memset`'s contract

`memset(dst, c, n)` as Rust's `compiler_builtins` writes it for x86-64 (no relocation: the
function a Rust binary links). It repeats `c`'s low byte in a quadword
(`0x0101010101010101 * c`), stores the head up to `dst`'s next multiple of 8 with `rep stosb` (at
most `n` bytes), the quadwords after it with `rep stosq` and the rest with `rep stosb`, and returns
`dst`: one block, with no branch.

`Lifted/` is the function's lift, frozen, as for `memcpy`
(`X86Proofs/UserProofs/Memcpy.lean`).

The contract (`memsetSpec`): from DF clear, the fill allowed (`MemsetOk`: the destination below
4 GiB, present, off the page tables and the code), the destination apart from the return slot,
which is readable and holds an address below 4 GiB, it returns `dst` in RAX, RSP past the return
slot, RBX, RBP, R12–R15, DF, MXCSR and the x87 tag and control words as at entry, tagged with the
return address, the memory with `n` bytes `c` from `dst` on (`memFill`).

The same contract with `memset`'s frame (`memset_satisfies_framed`): its frozen frame around a
core (`memsetCore`) with the ABI's shape (`FnCore.withAbiShape`), proved once from
`memset_satisfies`, as `memcpy`'s.
-/

namespace X86Proofs.UserProofs.Memset

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open X86Proofs.UserProofs

/-- What filling `n` bytes from `dst` asks of the memory `mem` of a program whose code is `code`:
the range below 4 GiB, present, off the page tables and the code. -/
structure MemsetOk (code : CodeMap) (mem : Ram) (dst : BitVec 64) (n : Nat) : Prop where
  dstLow : dst.toNat + n ≤ 2 ^ 32
  dstMem : ∀ i < n, (mem[dst + BitVec.ofNat 64 i]?).isSome
  dstTables : PageTableEntriesApart dst.toNat n
  notCode : ∀ x ∈ code, ∀ i < n, x.1 ≠ dst + BitVec.ofNat 64 i

/-- `memset`'s contract in a program of code `code` (module docstring). -/
def memsetSpec (code : CodeMap) : FnSpec Ram where
  Ctx := CFG.Values Value Reg.count × Ram
  pre c args mem := args = c.1 ∧ mem = c.2 ∧ args[22].get 1 = 0 ∧
    MemsetOk code mem (args[7].get 64) (args[2].get 64).toNat ∧
    RangeApart (args[7].get 64) (args[2].get 64).toNat (args[4].get 64) 8 ∧
    LoadOk mem (args[4].get 64) 8 ∧ (memLoad mem (args[4].get 64) 64).toNat < 2 ^ 32
  post c o := o.values[0] = ⟨64, c.1[7].get 64⟩ ∧ o.values[4] = ⟨64, c.1[4].get 64 + 8⟩ ∧
    (∀ i ∈ [3, 5, 12, 13, 14, 15, 22, 39, 50, 51], o.values[i]? = c.1[i]?) ∧
    o.tag = some ⟨64, memLoad c.2 (c.1[4].get 64) 64⟩ ∧
    o.store = memFill c.2 (c.1[7].get 64) ((c.1[6].get 64).setWidth 8) (c.1[2].get 64).toNat

/-- The fill allowed in a memory that has every byte `mem` has (`KeepsPresent`: a memory after a
fill, `memFill_isSome`, or after a run, `Thread.Exec.keeps_present`). -/
theorem MemsetOk.of_keepsPresent {code : CodeMap} {mem mem' : Ram} {dst : BitVec 64} {n : Nat}
    (h : MemsetOk code mem dst n) (hmem : KeepsPresent mem mem') : MemsetOk code mem' dst n :=
  { h with dstMem := fun i hi => hmem _ (h.dstMem i hi) }

/-- A part of the fill, `size * count` bytes `off` bytes in: the guard of the `rep stos` of
`bytes` at `p` that fills it, the instruction's own condition from its bytes being in the code. -/
theorem MemsetOk.repStosOk {code : CodeMap} {mem : Ram} {dst : BitVec 64} {n : Nat}
    (h : MemsetOk code mem dst n) {off size : Nat} {dst' count : BitVec 64}
    (hdst : dst' = dst + BitVec.ofNat 64 off)
    (hlen : off + size * count.toNat ≤ n) {p : BitVec 64} {bytes : List UInt8}
    (hp : ∀ x ∈ codeRange p bytes, x ∈ code) :
    RepStosOk code mem 0 dst' count size p bytes.length := by
  have hd := toNat_add_ofNat dst (i := off) (by have := h.dstLow; omega)
  subst hdst
  refine ⟨rfl, ?_, fun i hi => ?_, ?_, ?_, fun x hx i hi => ?_⟩
  · have := h.dstLow
    omega
  · rw [add_ofNat_add]
    exact h.dstMem _ (by omega)
  · rw [hd]
    exact h.dstTables.sub (by omega) (by omega)
  · intro i hi j hj heq
    refine h.notCode _ (hp _ (mem_codeRange p bytes j hj)) (off + i) (by omega) ?_
    rw [← add_ofNat_add]
    exact heq.symm
  · rw [add_ofNat_add]
    exact h.notCode x hx _ (by omega)

/-- The guard of the `rep stosb` of `bytes` at `p` that fills the head of `h` bytes. -/
theorem MemsetOk.repStosOk_head {code : CodeMap} {mem : Ram} {dst n h : BitVec 64}
    (hok : MemsetOk code mem dst n.toNat) (hh : h.toNat ≤ n.toNat) {p : BitVec 64}
    {bytes : List UInt8} (hp : ∀ x ∈ codeRange p bytes, x ∈ code) :
    RepStosOk code mem 0 dst h 1 p bytes.length :=
  hok.repStosOk (off := 0) (by simp) (by omega) hp

/-- The guard of the `rep stosq` of `bytes` at `p` that fills the quadwords after the head of `h`
bytes, in the memory the head's fill (of any value) leaves. -/
theorem MemsetOk.repStosOk_quads {code : CodeMap} {mem : Ram} {dst n h : BitVec 64}
    (hok : MemsetOk code mem dst n.toNat) (hh : h.toNat ≤ n.toNat) {w : Nat} (v : BitVec w)
    {p : BitVec 64} {bytes : List UInt8} (hp : ∀ x ∈ codeRange p bytes, x ∈ code) :
    RepStosOk code (memFill mem dst v h.toNat) 0 (dst + BitVec.ofNat 64 h.toNat) ((n - h) >>> 3) 8
      p bytes.length :=
  (hok.of_keepsPresent (memFill_isSome _ _ _ _)).repStosOk rfl
    (by have := head_quads_tail hh; omega) hp

/-- The guard of the `rep stosb` of `bytes` at `p` that fills the tail after the head of `h` bytes
and the quadwords, in the memory their fills (of any values) leave. -/
theorem MemsetOk.repStosOk_tail {code : CodeMap} {mem : Ram} {dst n h : BitVec 64}
    (hok : MemsetOk code mem dst n.toNat) (hh : h.toNat ≤ n.toNat) {w w' : Nat} (v : BitVec w)
    (v' : BitVec w') {p : BitVec 64} {bytes : List UInt8}
    (hp : ∀ x ∈ codeRange p bytes, x ∈ code) :
    RepStosOk code (memFill (memFill mem dst v h.toNat) (dst + BitVec.ofNat 64 h.toNat) v'
        ((n - h) >>> 3).toNat) 0
      (dst + BitVec.ofNat 64 h.toNat + BitVec.ofNat 64 (8 * ((n - h) >>> 3).toNat))
      (BitVec.setWidth 64 (BitVec.setWidth 32 (n - h) &&& 7)) 1 p bytes.length :=
  (hok.of_keepsPresent fun x hx => memFill_isSome _ _ _ _ x (memFill_isSome _ _ _ _ x hx)).repStosOk
    (add_ofNat_add _ _ _) (by have := head_quads_tail hh; omega) hp

/-- The three fills, of a head of `h` bytes, the quadwords after it and the tail, all of the low
byte of `c` (repeated in a quadword for the quadwords), are the fill of the `n` bytes. -/
theorem MemsetOk.memFill_three {code : CodeMap} {mem : Ram} {dst n h : BitVec 64} (c : BitVec 64)
    (hok : MemsetOk code mem dst n.toNat) (hh : h.toNat ≤ n.toNat) :
    memFill (memFill (memFill mem dst
          ((72340172838076673 * (c.setWidth 8).setWidth 64).setWidth 8) h.toNat)
        (dst + BitVec.ofNat 64 h.toNat) (72340172838076673 * (c.setWidth 8).setWidth 64)
        ((n - h) >>> 3).toNat)
      (dst + BitVec.ofNat 64 h.toNat + BitVec.ofNat 64 (8 * ((n - h) >>> 3).toNat))
      ((72340172838076673 * (c.setWidth 8).setWidth 64).setWidth 8)
      (BitVec.setWidth 64 (BitVec.setWidth 32 (n - h) &&& 7)).toNat =
      memFill mem dst (c.setWidth 8) n.toNat := by
  have hn := head_quads_tail hh
  have := hok.dstLow
  have hq : (dst + BitVec.ofNat 64 h.toNat).toNat + 8 * ((n - h) >>> 3).toNat ≤ 2 ^ 64 := by
    rw [toNat_add_ofNat _ (by omega)]
    omega
  rw [broadcast_byte_low, memFill_broadcast _ _ _ _ hq,
    memFill_memFill mem dst _ h.toNat (8 * ((n - h) >>> 3).toNat) (by omega), add_ofNat_add,
    memFill_memFill mem dst _ _ _ (by omega), hn]

/-- **`memset`'s contract**, in every image that registers it at a placement where its code is
placed. -/
@[vm_spec "memset"]
theorem memset_satisfies (img : Image Ram) (π : Placement)
    (h : img.entry "memset" = some ⟨Lifted.Fn.memset.fn, π⟩)
    (hplaced : Lifted.Fn.memset.code.Placed π img.code) :
    Satisfies img "memset" (memsetSpec img.code) := by
  rintro ⟨_, _⟩ args mem ⟨rfl, rfl, hdf, hok, hap, hload, hlow⟩
  have hF : img.func "memset" = some (Lifted.Fn.memset.ir π) := Image.func_of_entry h
  refine ⟨_, ?o, (Thread.enterFn_of_func hF args mem []).trans
    (Thread.enter_of_blocks hF rfl args mem []), .done ?step, ?post⟩
  case step =>
    have hh := head_le (args[2].get 64)
      (BitVec.setWidth 64 (-BitVec.setWidth 32 (args[7].get 64) &&& 7))
    have h1 := hok.repStosOk_head hh
      (hplaced.instr_bytes (j := 14) (bytes := [0xF3, 0xAA]) rfl)
    have h2 := hok.repStosOk_quads hh
      (((72340172838076673 : BitVec 64) * ((args[6].get 64).setWidth 8).setWidth 64).setWidth 8)
      (hplaced.instr_bytes (j := 16) (bytes := [0xF3, 0x48, 0xAB]) rfl)
    have h3 := hok.repStosOk_tail hh
      (((72340172838076673 : BitVec 64) * ((args[6].get 64).setWidth 8).setWidth 64).setWidth 8)
      ((72340172838076673 : BitVec 64) * ((args[6].get 64).setWidth 8).setWidth 64)
      (hplaced.instr_bytes (j := 18) (bytes := [0xF3, 0xAA]) rfl)
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at h1 h2 h3
    rw [Thread.blockStep_enter hF, Lifted.Fn.memset.b0_eval]
    simp only [hdf, h1, h2, h3, or_true, ↓reduceIte, hok.memFill_three (args[6].get 64) hh,
      loadOk_memFill hload hap, memLoad_memFill hap, hlow, and_self, Thread.transfer_returned,
      Thread.ret_nil]
    rfl
  case post =>
    refine ⟨rfl, rfl, ?_, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro i (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

/-- `memset`'s core (`FnCore`, `VM/Frame.lean`) in a program of code `code`: `memsetSpec` over an
activation `fr` (`dst` its RDI, `c` its RSI, `n` its RDX): from the fill allowed and the
destination apart from the return slot, it returns `dst` in RAX and the memory with `n` bytes `c`
from `dst` on, which are all it writes. -/
def memsetCore (code : CodeMap) : FnCore where
  Ctx := Unit
  pre _ fr _ mem := MemsetOk code mem fr.rdi fr.rdx.toNat ∧ RangeApart fr.rdi fr.rdx.toNat fr.rsp 8
  post _ fr o := o.values[0] = ⟨64, fr.rdi⟩ ∧
    o.store = memFill fr.original fr.rdi (fr.rsi.setWidth 8) fr.rdx.toNat
  footprint _ fr := [⟨fr.rdi.toNat, fr.rdx.toNat⟩]

/-- **`memset`'s contract with its frame**, in every image that registers it at a placement where
its code is placed, with the ABI's shape (`FnCore.withAbiShape`) at its entry and its return:
`memset_satisfies` through `Satisfies.withFrame_of_flat`, then its one block keeping the shape
(`Satisfies.withAbiShape_of_returns`, `returns_widths` on its step equation), so that a caller that
calls again after `memset` meets the next callee's entry atoms. -/
@[vm_spec "memset"]
theorem memset_satisfies_framed (img : Image Ram) (π : Placement)
    (h : img.entry "memset" = some ⟨Lifted.Fn.memset.fn, π⟩)
    (hplaced : Lifted.Fn.memset.code.Placed π img.code) :
    Satisfies img "memset"
      (Lifted.Fn.memset.frameInfo.withFrame img.code (memsetCore img.code).withAbiShape) := by
  refine Satisfies.framed_of_withAbiShape <| Satisfies.withAbiShape_of_returns ?_
    (Image.func_of_entry h) rfl fun args m hw => by
      rw [Lifted.Fn.memset.b0_eval]
      returns_widths hw
  refine Satisfies.withFrame_of_flat (kept := [3, 5, 12, 13, 14, 15, 22, 39, 50, 51])
    (P := fun args mem => MemsetOk img.code mem (args[7].get 64) (args[2].get 64).toNat ∧
      RangeApart (args[7].get 64) (args[2].get 64).toNat (args[4].get 64) 8)
    (Q := fun args mem o => o.values[0] = ⟨64, args[7].get 64⟩ ∧
      o.store = memFill mem (args[7].get 64) ((args[6].get 64).setWidth 8) (args[2].get 64).toNat)
    ((memset_satisfies img π h hplaced).mono id
      (fun _ _ _ ⟨h1, h2, h3, ⟨h4, h5⟩, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩)
      fun _ _ ⟨h0, h4, hk, ht, hs⟩ => ⟨⟨h0, hs⟩, h4, hk, ht⟩) (by decide) ?_ ?_
  · intro fr _ args hget
    simp only [hget 2 (by decide) (by decide), hget 4 (by decide) (by decide),
      hget 7 (by decide) (by decide), Activation.entryReg]
    exact id
  · rintro fr _ args hget ⟨hok, -⟩ o
    simp only [hget 2 (by decide) (by decide), hget 6 (by decide) (by decide),
      hget 7 (by decide) (by decide), Activation.entryReg]
    rintro ⟨h0, hs⟩
    refine ⟨?_, h0, hs⟩
    rw [hs]
    refine (Refine.RamWriteFrame.refl _ _).memFill _ ?_
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
    exact Refine.InRegions.of_mem List.mem_cons_self (by have := hok.dstLow; omega)

end X86Proofs.UserProofs.Memset
