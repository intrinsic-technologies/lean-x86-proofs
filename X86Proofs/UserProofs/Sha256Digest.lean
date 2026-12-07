import X86Proofs.UserProofs.Sha256Digest.Lifted
import X86Proofs.UserProofs.Memcpy
import X86Proofs.UserProofs.Memset
import X86Proofs.VM.Refine.CallChain
import X86Proofs.VM.EnvAttr
import X86Proofs.VM.Registry

/-!
# `sha256Digest`'s contract with its frame

`sha256Digest(data, len, out)` (frozen by `userproofs.py add-fn`) hashes the `len` bytes at `data`
into the 32 bytes at `out`. Its 11 blocks, with a frame of 0x138 bytes:

- block 0: the state's initial words, the block count and the buffer's position stored in its
  frame;
- at most 63 bytes (blocks 1, 2): the input copied to the buffer, `memcpy` through the slot
  `slot:memcpy`; else (blocks 3, 4) the whole 64-byte blocks compressed, the compression function
  `sha256Compress` called directly, then the rest copied to the buffer;
- block 5: the buffer copied down (`rep movsq`), a `0x80` byte after its `p` bytes, the rest zeroed,
  `memset` through `slot:memset`;
- blocks 6 to 9: the padding's block compressed when the length does not fit in it (7, 8), then the
  length's block (9);
- block 10: the state's words, byte-swapped, stored at `out`, the frame popped.

**The contract** (`sha256Digest_satisfies_framed`: its frozen frame around `sha256DigestCore`, with
the ABI's shape, `FnCore.withAbiShape`) is a frame contract, not SHA-256's: from `DigestOk` (the
image's bytes in memory and its code below 4 GiB, the input readable, the 32 bytes at `out`
writable, both apart from the stack), it returns to its caller with RSP, the callee-saved registers
and the floating-point controls restored and the registers' shape (`AbiShape`), having written the
32 bytes at `out` and nothing else but its stack (its footprint).

**Its fragment** (`sha256DigestEnv`, of the frozen fragment's shape) assumes:
- `memcpy`'s and `memset`'s contracts with their frames (sources `memcpy_satisfies_framed`,
  `memset_satisfies_framed`), which give the ABI's shape back at their returns: a frame contract
  says nothing else of the registers its callee clobbers, and the next call's entry needs RCX, R8
  and R9 64 bits wide;
- the compression function's contract, `sha256CompressSpec`: Sha2's `fn_10b4e0`'s frame around a
  core that reads the blocks it is given and writes only the 32 bytes of state at RDI, with the
  ABI's shape. No registered contract provides it (no `source`), so a binary that recalls
  `sha256Digest` leaves it as a hypothesis of the instance in `M.Specs`;
- the two slots linked (`hlinked`): each call through one reads its 8 bytes, which are the image's
  (`ReadOnlyIn`, kept by every call, `Satisfies.framed_readOnly`).

**The proof**, a theorem per stretch between calls, each by `x86_block` and `x86_call` with what a
chain of calls carries (`VM/Refine/CallChain.lean`: the image's bytes, the write frame since the
entry, the kept registers, the registers' widths as atoms, `Refine.Atom.all_of_abiShape`; the
shape itself `x86_call` passes across each call): `run10` (block 10 and the return, `x86_ret`),
`run8` and
`run6` (the last compressions), `run5` and `run2` (the padding and `memset`), and
`sha256Digest_satisfies_framed` itself (blocks 0, 1, 3 and 4).

**A stronger contract.** That the 32 bytes at `out` are SHA-256's digest of the input would need
the compression function's contract to state its result (a specification of SHA-256's compression,
assumed like the frame contract here), the state's and the buffer's bytes tracked across the calls
(`memcpyCore`'s and `memsetCore`'s posts already state theirs, as `memCopy` and `memFill`; the
stack's bytes through each call's write frame, C6's fields), and the padding's arithmetic. The
frame contract needs none of it.
-/

namespace X86Proofs.UserProofs.Sha256Digest

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open X86Proofs.UserProofs.Memcpy (MemcpyOk memcpyCore)
open X86Proofs.UserProofs.Memset (MemsetOk memsetCore)

/-- The compression function's frame, assumed: Sha2's `fn_10b4e0`'s (`LiftTesting/Sha2`, its
`Fn.fn_10b4e0.frameInfo`): 0x150 bytes of stack below its return address, the callee-saved
registers and the floating-point controls kept. `sha256Digest`'s own stack bound (0x290) is its
frame, its return address and this. -/
def sha256CompressFrame : FrameInfo where
  frameBytes := 0x150
  stackBytes := some 0x150
  slots := [(3, 0x30), (5, 0x8), (12, 0x28), (13, 0x20), (14, 0x18), (15, 0x10)]
  preserved := [3, 5, 12, 13, 14, 15]
  fpPreserved := [39, 50, 51]
  clobbers := [0, 1, 2, 6, 8, 9, 10, 11]

/-- The compression function's core, assumed (`compress256(state, blocks, n)`): from the 32 bytes
of state at RDI writable, the `n` blocks of 64 bytes at RSI readable (`n` its RDX), and the state
apart from its stack and return slot, it returns, writing the state and nothing else but its
stack. -/
def sha256CompressCore (code : CodeMap) : FnCore where
  Ctx := Unit
  pre _ fr _ mem := Refine.Writable code mem fr.rdi 32 ∧
    Refine.Readable mem fr.rsi (64 * fr.rdx.toNat) ∧
    (fr.rdi.toNat + 32 ≤ fr.low.toNat ∨ fr.rsp.toNat + 8 ≤ fr.rdi.toNat)
  post _ _ _ := True
  footprint _ fr := [⟨fr.rdi.toNat, 32⟩]

/-- The compression function's contract, assumed by `sha256Digest`'s fragment: its frame
(`sha256CompressFrame`) around its core (`sha256CompressCore`), with the ABI's shape
(`FnCore.withAbiShape`). -/
def sha256CompressSpec (code : CodeMap) : FnSpec Ram :=
  sha256CompressFrame.withFrame code (sha256CompressCore code).withAbiShape

/-- What `sha256Digest(data, len, out)` (`data` its RDI, `len` its RSI, `out` its RDX) asks of the
memory `mem` of a program of code `code`, at an activation `fr`: the image's bytes in memory, every
address of the code below 4 GiB, the `len` bytes at `data` readable, the 32 at `out` writable, and
both apart from the stack and the return slot. -/
structure DigestOk (code : CodeMap) (fr : Activation) (mem : Ram) : Prop where
  readOnly : ReadOnlyIn code mem
  codeLow : ∀ x ∈ code, x.1.toNat < 2 ^ 32
  input : Refine.Readable mem fr.rdi fr.rsi.toNat
  output : Refine.Writable code mem fr.rdx 32
  inputApart : fr.rdi.toNat + fr.rsi.toNat ≤ fr.low.toNat ∨ fr.rsp.toNat + 8 ≤ fr.rdi.toNat
  outputApart : fr.rdx.toNat + 32 ≤ fr.low.toNat ∨ fr.rsp.toNat + 8 ≤ fr.rdx.toNat

/-- `sha256Digest`'s core: from `DigestOk`, it returns, writing the 32 bytes at `out` and nothing
else but its stack. -/
def sha256DigestCore (code : CodeMap) : FnCore where
  Ctx := Unit
  pre _ fr _ mem := DigestOk code fr mem
  post _ _ _ := True
  footprint _ fr := [⟨fr.rdx.toNat, 32⟩]

/-- The regions an activation `fr` of `sha256Digest` may write: its stack and the digest. -/
abbrev digestRegions (fr : Activation) : List Prelude.MemoryRegion :=
  fr.region :: [⟨fr.rdx.toNat, 32⟩]

/-- Block 10 to the return: the state's eight words, byte-swapped, stored at `out`, the frame
popped. -/
theorem run10 {img : Image Ram} {π : Placement}
    (hF : img.func "sha256Digest" = some (Lifted.Fn.sha256Digest.fn.ir π))
    (hplaced : Lifted.Fn.sha256Digest.code.Placed π img.code) {fr : Activation}
    (hout : Refine.Writable img.code fr.original fr.rdx 32)
    (hap : fr.rdx.toNat + 32 ≤ fr.low.toNat ∨ fr.rsp.toNat + 8 ≤ fr.rdx.toNat)
    {vals : CFG.Values Value Reg.count} {st : Ram} {t : Thread Ram}
    (ht : Thread.enter img "sha256Digest" 10 vals st [] = some t)
    {x0 x1 x2 x6 x7 x8 x9 x10 x11 : BitVec 64}
    (hat : Refine.Atom.All img.code vals st (Lifted.Fn.sha256Digest.frameAt 10 fr ++
      [.gpr 0 x0, .gpr 1 x1, .gpr 2 x2, .gpr 6 x6, .gpr 7 x7, .gpr 8 x8, .gpr 9 x9, .gpr 10 x10,
        .gpr 11 x11]))
    (hW : Refine.RamWriteFrame fr.original st (digestRegions fr)) :
    ∃ o, Thread.Exec img t o ∧ Lifted.Fn.sha256Digest.frameInfo.Returned img.code
      (sha256DigestCore img.code).withAbiShape fr () o := by
  have hat' := (Refine.Atom.all_append ..).2 ⟨hat,
    (show Refine.Atom.All img.code vals st [.writable fr.rdx 32] from ⟨hout.of_frame hW, trivial⟩)⟩
  clear hat
  x86_block using hat'
  x86_ret
  show Refine.RamWriteFrame fr.original _ (digestRegions fr)
  exact hW.trans (by frame_stores) (Refine.RegionsWithin.refl _)

set_option hygiene false in
/-- A call of the compression function (`hcmp`) where `x86_block` stops, its return address the
first byte `b` of instruction `j`, through `x86_call`: the return address below 4 GiB (the core's
`pre`, the footprint apart from the slots and the shape `x86_call`'s); the continuation left. -/
local macro "compress_call " j:num b:num : tactic => `(tactic| (
  x86_call hcmp
  case hretLow => exact hplaced.pc_lt hcode (j := $j) (b := $b) (by kernel_rfl)))

set_option hygiene false in
/-- The continuation of a call of the compression function (`compress_call`), the write frame since
the entry to the call `hWc`: the write frame since the entry to the return (`hW'`), the registers'
widths (`hwid`, from the return's shape `hshape`) and the kept callee-saved registers (`hkept`) as
atoms. -/
local macro "compress_cont" : tactic => `(tactic| (
  have hW' : Refine.RamWriteFrame fr.original o.store (digestRegions fr) :=
    hWc.trans hframe (by regions)
  obtain ⟨y0, y1, y2, y6, y7, y8, y9, y10, y11, hwid⟩ :=
    Refine.Atom.all_of_abiShape (code := img.code) (mem := o.store) hshape
  have hkept := hret.kept (by decide)
  simp only [Activation.ofCall, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ,
    List.getElem_cons_zero, Value.get_mk] at hkept
  clear hframe hret hWc))

set_option maxRecDepth 4096 in
/-- Blocks 8 and 9 to the return: the padding block's first 56 bytes zeroed, then the length's block
(block 9) through the compression function's contract. -/
theorem run8 {img : Image Ram} {π : Placement}
    (hF : img.func "sha256Digest" = some (Lifted.Fn.sha256Digest.fn.ir π))
    (hplaced : Lifted.Fn.sha256Digest.code.Placed π img.code)
    (hcmp : Satisfies img "sha256Compress"
      (sha256CompressFrame.withFrame img.code (sha256CompressCore img.code).withAbiShape))
    (hcode : ∀ x ∈ img.code, x.1.toNat < 2 ^ 32) {fr : Activation}
    (hout : Refine.Writable img.code fr.original fr.rdx 32)
    (hap : fr.rdx.toNat + 32 ≤ fr.low.toNat ∨ fr.rsp.toNat + 8 ≤ fr.rdx.toNat)
    {vals : CFG.Values Value Reg.count} {st : Ram} {t : Thread Ram}
    (ht : Thread.enter img "sha256Digest" 8 vals st [] = some t)
    {x0 x1 x2 x6 x7 x8 x9 x10 x11 x12 x13 x15 : BitVec 64}
    (hat : Refine.Atom.All img.code vals st (Lifted.Fn.sha256Digest.frameAt 8 fr ++
      [.gpr 0 x0, .gpr 1 x1, .gpr 2 x2, .gpr 6 x6, .gpr 7 x7, .gpr 8 x8, .gpr 9 x9, .gpr 10 x10,
        .gpr 11 x11, .gpr 12 x12, .gpr 13 x13, .gpr 14 (fr.rsp - 248), .gpr 15 x15]))
    (hW : Refine.RamWriteFrame fr.original st (digestRegions fr)) :
    ∃ o, Thread.Exec img t o ∧ Lifted.Fn.sha256Digest.frameInfo.Returned img.code
      (sha256DigestCore img.code).withAbiShape fr () o := by
  x86_block using hat
  refine_norm [] at hargs
  refine_norm [] at hmem
  have hWc : Refine.RamWriteFrame fr.original mem' (digestRegions fr) := by
    rw [← hmem]
    exact hW.trans (by frame_stores) (Refine.RegionsWithin.refl _)
  compress_call 108 0x8b
  case cont =>
    compress_cont
    exact run10 hF hplaced hout hap ht' ((Refine.Atom.all_append ..).2 ⟨hK, hwid⟩) hW'

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- Block 6 to the return: the padding's last block compressed (block 7, when the length does not
fit after the `0x80` byte) and the rest from block 8 (`run8`); else the length's block (block 9)
through the compression function's contract. -/
theorem run6 {img : Image Ram} {π : Placement}
    (hF : img.func "sha256Digest" = some (Lifted.Fn.sha256Digest.fn.ir π))
    (hplaced : Lifted.Fn.sha256Digest.code.Placed π img.code)
    (hcmp : Satisfies img "sha256Compress"
      (sha256CompressFrame.withFrame img.code (sha256CompressCore img.code).withAbiShape))
    (hcode : ∀ x ∈ img.code, x.1.toNat < 2 ^ 32) {fr : Activation}
    (hout : Refine.Writable img.code fr.original fr.rdx 32)
    (hap : fr.rdx.toNat + 32 ≤ fr.low.toNat ∨ fr.rsp.toNat + 8 ≤ fr.rdx.toNat)
    {vals : CFG.Values Value Reg.count} {st : Ram} {t : Thread Ram}
    (ht : Thread.enter img "sha256Digest" 6 vals st [] = some t)
    {x0 x1 x2 x6 x7 x8 x9 x10 x11 x12 x13 x15 : BitVec 64}
    (hat : Refine.Atom.All img.code vals st (Lifted.Fn.sha256Digest.frameAt 6 fr ++
      [.gpr 0 x0, .gpr 1 x1, .gpr 2 x2, .gpr 6 x6, .gpr 7 x7, .gpr 8 x8, .gpr 9 x9, .gpr 10 x10,
        .gpr 11 x11, .gpr 12 x12, .gpr 13 x13, .gpr 14 (fr.rsp - 248), .gpr 15 x15]))
    (hW : Refine.RamWriteFrame fr.original st (digestRegions fr)) :
    ∃ o, Thread.Exec img t o ∧ Lifted.Fn.sha256Digest.frameInfo.Returned img.code
      (sha256DigestCore img.code).withAbiShape fr () o := by
  x86_block using hat
  · -- the length's block after the `0x80` byte (block 9)
    refine_norm [] at hargs
    refine_norm [] at hmem
    have hWc : Refine.RamWriteFrame fr.original mem' (digestRegions fr) := by
      rw [← hmem]
      exact hW.trans (by frame_stores) (Refine.RegionsWithin.refl _)
    compress_call 108 0x8b
    case cont =>
      compress_cont
      exact run10 hF hplaced hout hap ht' ((Refine.Atom.all_append ..).2 ⟨hK, hwid⟩) hW'
  · -- the padding's block (block 7), then the length's (`run8`)
    refine_norm [] at hargs
    refine_norm [] at hmem
    have hWc : Refine.RamWriteFrame fr.original mem' (digestRegions fr) := by
      rw [← hmem]
      exact hW.trans (by frame_stores) (Refine.RegionsWithin.refl _)
    compress_call 77 0x48
    case cont =>
      compress_cont
      exact run8 hF hplaced hcmp hcode hout hap ht'
        ((Refine.Atom.all_append ..).2 ⟨hK, (Refine.Atom.all_append ..).2 ⟨hwid, hkept⟩⟩) hW'

/-- Inside a copy's destination, a byte is the source's, as it was before the copy. -/
theorem memLoad_memCopy_byte (mem : Ram) {dst src a b : BitVec 64} {n : Nat} (k : Nat)
    (hn : n ≤ 2 ^ 64) (hk : k < n) (ha : a = dst + BitVec.ofNat 64 k)
    (hb : b = src + BitVec.ofNat 64 k) : memLoad (memCopy mem dst src n) a 8 = memLoad mem b 8 := by
  subst ha hb
  apply memLoad_congr
  intro i hi
  have : i = 0 := by omega
  subst this
  simp only [BitVec.add_zero, memByte, PhysicalMemory.read]
  rw [Lift.memCopy_getElem?_inside mem dst src hn hk]
  rfl

/-- The guard of a `rep movs` of `bytes` at `p` (`count` elements of `size` bytes from `src` to
`dst`), both ranges inside a writable region and apart, DF clear. -/
theorem repMovsOk_of {code : CodeMap} {mem : Ram} {w src dst count p : BitVec 64} {len size : Nat}
    {bytes : List UInt8} (hw : Refine.Writable code mem w len)
    (hp : ∀ x ∈ codeRange p bytes, x ∈ code)
    (hs₁ : w.toNat ≤ src.toNat) (hs₂ : src.toNat + size * count.toNat ≤ w.toNat + len)
    (hd₁ : w.toNat ≤ dst.toNat) (hd₂ : dst.toNat + size * count.toNat ≤ w.toNat + len)
    (hdisj : src.toNat + size * count.toNat ≤ dst.toNat ∨
      dst.toNat + size * count.toNat ≤ src.toNat) :
    RepMovsOk code mem 0 src dst count size p bytes.length := by
  have hs := hw.readable.sub hs₁ hs₂
  have hd := hw.sub hd₁ hd₂
  refine ⟨rfl, hs.low, hd.readable.low, hs.present, hd.readable.present, hdisj, hd.tables,
    fun i hi j hj he => ?_, hd.notCode⟩
  exact hd.notCode _ (hp _ (mem_codeRange p bytes j hj)) i hi he.symm

/-- `63 - p` as `p ^^^ 63`, for a byte `p` below 64 (`memset`'s length after the `0x80` byte). -/
theorem xor63 {p : BitVec 8} (hp : p.toNat < 64) :
    (BitVec.setWidth 64 p ^^^ 63).toNat = 63 - p.toNat := by
  have key : ∀ x < 64, x ^^^ 63 = 63 - x := by decide
  simp only [BitVec.toNat_xor, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by omega)]
  exact key _ hp

/-- `memset`'s `pre` at block 5's call (the `63 - p` bytes after the `0x80` byte at `p` in the buffer
copied to RSP, in the window, apart from the return slot at RSP's), from the window writable: its
two parts at the call's registers, as `x86_call` leaves them. -/
theorem memsetPre {code : CodeMap} {mem : Ram} {fr : Activation} {p : BitVec 8}
    (hwin : Refine.Writable code mem (fr.rsp - 656) 656) (hp : p.toNat < 64) :
    MemsetOk code mem (fr.rsp - 312 + BitVec.setWidth 64 p + 1) (BitVec.setWidth 64 p ^^^ 63).toNat ∧
      RangeApart (fr.rsp - 312 + BitVec.setWidth 64 p + 1) (BitVec.setWidth 64 p ^^^ 63).toNat
        (fr.rsp - 320) 8 := by
  have hl := hwin.readable.low
  have hx := xor63 hp
  rw [hx]
  have hw := hwin.sub (a := fr.rsp - 312 + BitVec.setWidth 64 p + 1) (n := 63 - p.toNat)
    (by bv_omega) (by bv_omega)
  exact ⟨⟨hw.readable.low, hw.readable.present, hw.tables, hw.notCode⟩,
    RangeApart.of_toNat (by bv_omega) (by bv_omega) (by bv_omega)⟩

set_option hygiene false in
/-- Block 5's run from the store `m` at its entry (its `rep movsq`, its `0x80` byte at `p`, its call
of `memset` through its slot), then the call through `memset`'s contract and `run6`: `run5`'s and
`run2`'s proof once `hpos`, `hp`, `hwin5` (the window writable in `m`) and `hro` are known. -/
local macro "b5_run " m:term:max : tactic => `(tactic| (
  have hsa : π.pc Lifted.Fn.sha256Digest.code 54 + 6 +
      BitVec.signExtend 64 (π.rel32 Lifted.Fn.sha256Digest.code 3) = π.sym "slot:memset" :=
    hplaced.pcrel_eq_sym (r := 3) rfl (.inl rfl) (by decide)
  have hposc : memLoad (memCopy $m (fr.rsp - 312) (fr.rsp - 144) 104) (fr.rsp - 249) 8 = p := by
    rw [memLoad_memCopy_byte $m 63 (by decide) (by decide) (by bv_omega) (b := fr.rsp - 81)
      (by bv_omega)]
    exact hpos
  have hcopy : Refine.RamWriteFrame $m (memCopy $m (fr.rsp - 312) (fr.rsp - 144) 104)
      [⟨(fr.rsp - 312).toNat, 104⟩] :=
    (Refine.RamWriteFrame.refl _ _).memCopy _
      (Refine.InRegions.of_mem List.mem_cons_self (by bv_omega))
  x86_block [hposc] using hat
  case hg =>
    exact .inr (repMovsOk_of hwin5
      (hplaced.instr_bytes (j := 43) (bytes := [0xF3, 0x48, 0xA5]) (by kernel_rfl))
      (by refine_arith) (by refine_arith) (by refine_arith) (by refine_arith) (by refine_arith))
  all_goals try (rw [hsa]; first
    | exact hslot.memLoad (ReadOnlyIn.of_frame_writable hro (by frame_stores) hwin5)
    | exact hslot.memLoad_lt (ReadOnlyIn.of_frame_writable hro (by frame_stores) hwin5)
    | exact hslot.loadOk (ReadOnlyIn.of_frame_writable hro (by frame_stores) hwin5))
  simp only [hposc] at hargs hmem
  have hWc : Refine.RamWriteFrame fr.original mem' (digestRegions fr) := by
    rw [← hmem]
    exact hW.trans (by frame_stores) (Refine.RegionsWithin.refl _)
  have hpush : memLoad mem' (fr.rsp - 320) 64 = π.pc Lifted.Fn.sha256Digest.code 55 := by
    rw [← hmem, Refine.memLoad_memStore_eq _ _ rfl (by decide) (by decide)]
    simp only [Placement.pc, BitVec.add_assoc]
    rfl
  clear hmem
  -- the load's value made opaque: without it the kernel, comparing the copy's arguments, recurses
  -- too deep checking the proof (24 GB), although the copy itself is opaque to it (`Lift/Rep.lean`)
  obtain ⟨r13, hr13⟩ : ∃ v : BitVec 64,
      memLoad (memCopy $m (fr.rsp - 312) (fr.rsp - 144) 104) (fr.rsp - 216) 64 = v := ⟨_, rfl⟩
  simp only [hr13] at hargs
  have hx : (BitVec.setWidth 64 p ^^^ 63#64).toNat = 63 - p.toNat := xor63 hp
  x86_call hset
  case hret => exact hpush
  case hretLow => exact hplaced.pc_lt hcode (j := 55) (b := 0x49) (by kernel_rfl)
  case pre.refine_1 => exact (memsetPre (by assumption) hp).1
  case pre.refine_2 => exact (memsetPre (by assumption) hp).2
  case cont =>
    have hW' : Refine.RamWriteFrame fr.original o.store (digestRegions fr) := hWc.trans hframe (by
      simp only [memsetCore, hx]
      regions)
    obtain ⟨y0, y1, y2, y6, y7, y8, y9, y10, y11, hwid⟩ :=
      Refine.Atom.all_of_abiShape (code := img.code) (mem := o.store) hshape
    have hkept := hret.kept (by decide)
    simp only [Activation.ofCall, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ,
      List.getElem_cons_zero, Value.get_mk] at hkept
    exact run6 hF hplaced hcmp hcode hout hap ht'
      ((Refine.Atom.all_append ..).2 ⟨hK, (Refine.Atom.all_append ..).2 ⟨hwid, hkept⟩⟩) hW'))

/-- Block 5 to the return (after the copy of the input's tail, `memcpy`): the buffer copied down
(`rep movsq`), the `0x80` byte after its `p` bytes, the rest zeroed by `memset` (through its slot),
then `run6`. -/
theorem run5 {img : Image Ram} {π : Placement}
    (hF : img.func "sha256Digest" = some (Lifted.Fn.sha256Digest.fn.ir π))
    (hplaced : Lifted.Fn.sha256Digest.code.Placed π img.code)
    (hcmp : Satisfies img "sha256Compress"
      (sha256CompressFrame.withFrame img.code (sha256CompressCore img.code).withAbiShape))
    (hset : Satisfies img "memset" (X86Proofs.UserProofs.Memset.Lifted.Fn.memset.frameInfo.withFrame
      img.code (memsetCore img.code).withAbiShape))
    (hslot : Slot.LinkedAt ⟨"slot:memset", "memset"⟩ π img.code)
    (hcode : ∀ x ∈ img.code, x.1.toNat < 2 ^ 32) {fr : Activation}
    (hout : Refine.Writable img.code fr.original fr.rdx 32)
    (hap : fr.rdx.toNat + 32 ≤ fr.low.toNat ∨ fr.rsp.toNat + 8 ≤ fr.rdx.toNat)
    (hwin : Refine.Writable img.code fr.original (fr.rsp - 656) 656)
    (hroom : fr.low.toNat + 656 ≤ fr.rsp.toNat)
    {vals : CFG.Values Value Reg.count} {st : Ram} {t : Thread Ram}
    (ht : Thread.enter img "sha256Digest" 5 vals st [] = some t)
    {x0 x1 x2 x6 x7 x8 x9 x10 x11 : BitVec 64}
    (hat : Refine.Atom.All img.code vals st (Lifted.Fn.sha256Digest.frameAt 5 fr ++
      [.gpr 0 x0, .gpr 1 x1, .gpr 2 x2, .gpr 6 x6, .gpr 7 x7, .gpr 8 x8, .gpr 9 x9, .gpr 10 x10,
        .gpr 11 x11]))
    {p : BitVec 8} (hpos : memLoad st (fr.rsp - 81) 8 = p) (hp : p.toNat < 64)
    (hro : ReadOnlyIn img.code st) (hW : Refine.RamWriteFrame fr.original st (digestRegions fr)) :
    ∃ o, Thread.Exec img t o ∧ Lifted.Fn.sha256Digest.frameInfo.Returned img.code
      (sha256DigestCore img.code).withAbiShape fr () o := by
  have hwin5 := hwin.of_frame hW
  have hlow := hwin.readable.low
  b5_run st

/-- Blocks 2 and 5 to the return (after the copy of an input of at most 63 bytes, `memcpy`): its
length stored as the buffer's position, then `run5`'s. -/
theorem run2 {img : Image Ram} {π : Placement}
    (hF : img.func "sha256Digest" = some (Lifted.Fn.sha256Digest.fn.ir π))
    (hplaced : Lifted.Fn.sha256Digest.code.Placed π img.code)
    (hcmp : Satisfies img "sha256Compress"
      (sha256CompressFrame.withFrame img.code (sha256CompressCore img.code).withAbiShape))
    (hset : Satisfies img "memset" (X86Proofs.UserProofs.Memset.Lifted.Fn.memset.frameInfo.withFrame
      img.code (memsetCore img.code).withAbiShape))
    (hslot : Slot.LinkedAt ⟨"slot:memset", "memset"⟩ π img.code)
    (hcode : ∀ x ∈ img.code, x.1.toNat < 2 ^ 32) {fr : Activation}
    (hout : Refine.Writable img.code fr.original fr.rdx 32)
    (hap : fr.rdx.toNat + 32 ≤ fr.low.toNat ∨ fr.rsp.toNat + 8 ≤ fr.rdx.toNat)
    (hwin : Refine.Writable img.code fr.original (fr.rsp - 656) 656)
    (hroom : fr.low.toNat + 656 ≤ fr.rsp.toNat) (hlen : fr.rsi.toNat ≤ 63)
    {vals : CFG.Values Value Reg.count} {st : Ram} {t : Thread Ram}
    (ht : Thread.enter img "sha256Digest" 2 vals st [] = some t)
    {x0 x1 x2 x6 x7 x8 x9 x10 x11 : BitVec 64}
    (hat : Refine.Atom.All img.code vals st (Lifted.Fn.sha256Digest.frameAt 2 fr ++
      [.gpr 0 x0, .gpr 1 x1, .gpr 2 x2, .gpr 6 x6, .gpr 7 x7, .gpr 8 x8, .gpr 9 x9, .gpr 10 x10,
        .gpr 11 x11]))
    (hro : ReadOnlyIn img.code st) (hW : Refine.RamWriteFrame fr.original st (digestRegions fr)) :
    ∃ o, Thread.Exec img t o ∧ Lifted.Fn.sha256Digest.frameInfo.Returned img.code
      (sha256DigestCore img.code).withAbiShape fr () o := by
  have hlow := hwin.readable.low
  have hwin5 := (hwin.of_frame hW).memStore (fr.rsp - 81) (BitVec.setWidth 8 fr.rsi)
  obtain ⟨p, hp8⟩ : ∃ p, BitVec.setWidth 8 fr.rsi = p := ⟨_, rfl⟩
  have hpos : memLoad (memStore st (fr.rsp - 81) (BitVec.setWidth 8 fr.rsi)) (fr.rsp - 81) 8 = p := by
    rw [Refine.memLoad_memStore_eq _ _ rfl (by decide) (by decide), hp8]
  have hp : p.toNat < 64 := by
    rw [← hp8, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    omega
  b5_run (memStore st (fr.rsp - 81) (BitVec.setWidth 8 fr.rsi))

/-- `sha256Digest`'s fragment: it calls `memcpy` and `memset` through the slots `slot:memcpy` and
`slot:memset`, assuming their contracts with their frames (with the ABI's shape), and the
compression function `sha256Compress` directly, assuming `sha256CompressSpec`, which no registered
contract provides (a binary's residual obligation). -/
@[vm_env "sha256Digest"]
def sha256DigestEnv : VmEnvironmentFragment Ram where
  callees := [
    { name := "memcpy"
      sig := X86Proofs.UserProofs.Memcpy.Lifted.Fn.memcpy.sig
      spec := fun img _ => X86Proofs.UserProofs.Memcpy.Lifted.Fn.memcpy.frameInfo.withFrame img.code
        (memcpyCore img.code).withAbiShape
      source := ``X86Proofs.UserProofs.Memcpy.memcpy_satisfies_framed },
    { name := "sha256Compress"
      sig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩
      spec := fun img _ => sha256CompressSpec img.code },
    { name := "memset"
      sig := X86Proofs.UserProofs.Memset.Lifted.Fn.memset.sig
      spec := fun img _ => X86Proofs.UserProofs.Memset.Lifted.Fn.memset.frameInfo.withFrame img.code
        (memsetCore img.code).withAbiShape
      source := ``X86Proofs.UserProofs.Memset.memset_satisfies_framed }]
  slots := [⟨"slot:memcpy", "memcpy"⟩, ⟨"slot:memset", "memset"⟩]

/-- What copying `n` bytes from `src` to `dst` asks (`MemcpyOk`), from the source readable, the
destination writable and the two apart. -/
theorem memcpyOk_of {code : CodeMap} {mem : Ram} {src dst : BitVec 64} {n : Nat}
    (hs : Refine.Readable mem src n) (hd : Refine.Writable code mem dst n)
    (hdisj : src.toNat + n ≤ dst.toNat ∨ dst.toNat + n ≤ src.toNat) : MemcpyOk code mem src dst n :=
  ⟨hs.low, hd.readable.low, hs.present, hd.readable.present, hdisj, hd.tables, hd.notCode⟩

/-- Block 4 to the return (after the whole blocks' compression): the buffer's position stored, the
input's tail copied to the buffer by `memcpy` (through its slot), then `run5`. -/
theorem run4 {img : Image Ram} {π : Placement}
    (hF : img.func "sha256Digest" = some (Lifted.Fn.sha256Digest.fn.ir π))
    (hplaced : Lifted.Fn.sha256Digest.code.Placed π img.code)
    (hcmp : Satisfies img "sha256Compress"
      (sha256CompressFrame.withFrame img.code (sha256CompressCore img.code).withAbiShape))
    (hcpy : Satisfies img "memcpy" (X86Proofs.UserProofs.Memcpy.Lifted.Fn.memcpy.frameInfo.withFrame
      img.code ((memcpyCore img.code).withAbiShape.readOnly img.code)))
    (hset : Satisfies img "memset" (X86Proofs.UserProofs.Memset.Lifted.Fn.memset.frameInfo.withFrame
      img.code (memsetCore img.code).withAbiShape))
    (hslotC : Slot.LinkedAt ⟨"slot:memcpy", "memcpy"⟩ π img.code)
    (hslotS : Slot.LinkedAt ⟨"slot:memset", "memset"⟩ π img.code)
    (hcode : ∀ x ∈ img.code, x.1.toNat < 2 ^ 32) {fr : Activation}
    (hinput : Refine.Readable fr.original fr.rdi fr.rsi.toNat)
    (hout : Refine.Writable img.code fr.original fr.rdx 32)
    (hap : fr.rdx.toNat + 32 ≤ fr.low.toNat ∨ fr.rsp.toNat + 8 ≤ fr.rdx.toNat)
    (hapIn : fr.rdi.toNat + fr.rsi.toNat ≤ fr.low.toNat ∨ fr.rsp.toNat + 8 ≤ fr.rdi.toNat)
    (hwin : Refine.Writable img.code fr.original (fr.rsp - 656) 656)
    (hroom : fr.low.toNat + 656 ≤ fr.rsp.toNat)
    {vals : CFG.Values Value Reg.count} {st : Ram} {t : Thread Ram}
    (ht : Thread.enter img "sha256Digest" 4 vals st [] = some t)
    {x0 x1 x2 x6 x7 x8 x9 x10 x11 : BitVec 64}
    (hat : Refine.Atom.All img.code vals st (Lifted.Fn.sha256Digest.frameAt 4 fr ++
      [.gpr 12 fr.r12, .gpr 13 fr.r13, .gpr 14 (BitVec.setWidth 64 (BitVec.setWidth 32 fr.rsi &&& 63)),
        .gpr 15 ((9223372036854775744 &&& fr.rsi) + fr.rdi), .gpr 0 x0, .gpr 1 x1, .gpr 2 x2,
        .gpr 6 x6, .gpr 7 x7, .gpr 8 x8, .gpr 9 x9, .gpr 10 x10, .gpr 11 x11]))
    (hro : ReadOnlyIn img.code st) (hW : Refine.RamWriteFrame fr.original st (digestRegions fr)) :
    ∃ o, Thread.Exec img t o ∧ Lifted.Fn.sha256Digest.frameInfo.Returned img.code
      (sha256DigestCore img.code).withAbiShape fr () o := by
  have hsa2 : π.pc Lifted.Fn.sha256Digest.code 39 + 6 +
      BitVec.signExtend 64 (π.rel32 Lifted.Fn.sha256Digest.code 2) = π.sym "slot:memcpy" :=
    hplaced.pcrel_eq_sym (r := 2) rfl (.inl rfl) (by decide)
  have hat4 := (Refine.Atom.all_append ..).2 ⟨hat, (show Refine.Atom.All img.code vals st
    [.readable fr.rdi fr.rsi.toNat] from ⟨hinput.of_frame hW, trivial⟩)⟩
  have hwin4 := hwin.of_frame hW
  clear hat
  refine Thread.of_ahead_readOnly hF (Thread.ReachClosed.exists_exec img _) ht hro ?_
  x86_block using hat4
  all_goals try (rw [hsa2]; first
    | exact hslotC.memLoad (ReadOnlyIn.of_frame_writable hro (by frame_stores) hwin4)
    | exact hslotC.memLoad_lt (ReadOnlyIn.of_frame_writable hro (by frame_stores) hwin4)
    | exact hslotC.loadOk (ReadOnlyIn.of_frame_writable hro (by frame_stores) hwin4))
  -- the input's tail copied to the buffer (block 4)
  intro hro5
  rw [hfin] at hro5
  replace hro5 : ReadOnlyIn img.code mem' := hro5
  have hWc : Refine.RamWriteFrame fr.original mem' (digestRegions fr) := by
    rw [← hmem]
    exact hW.trans (by frame_stores) (Refine.RegionsWithin.refl _)
  x86_call hcpy
  case hretLow => exact hplaced.pc_lt hcode (j := 40) (b := 0x48) (by kernel_rfl)
  case pre.refine_1 =>
    exact ⟨memcpyOk_of (Refine.Readable.sub (b := fr.rdi) (len := fr.rsi.toNat) (by assumption)
        (by refine_arith) (by refine_arith))
      (Refine.Writable.sub (b := fr.rsp - 656) (len := 656) (by assumption) (by refine_arith)
        (by refine_arith))
      (by rcases hapIn with h | h
          · exact .inl (by refine_arith)
          · exact .inr (by refine_arith)),
      RangeApart.of_toNat (by refine_arith) (by refine_arith) (by refine_arith)⟩
  case apart =>
    intro r hr
    simp only [memcpyCore, List.mem_singleton] at hr
    subst hr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine_arith
  case cont =>
    obtain ⟨⟨-, hwo⟩, hro6⟩ := hpost
    have hpos : memLoad o.store (fr.rsp - 81) 8 =
        BitVec.setWidth 8 (BitVec.setWidth 32 fr.rsi &&& 63) := by
      rw [hframe.memLoad_eq (by
        simp only [memcpyCore]
        regions)]
      refine_norm []
    have hW' : Refine.RamWriteFrame fr.original o.store (digestRegions fr) :=
      hWc.trans hframe (by
        simp only [memcpyCore]
        regions)
    obtain ⟨y0, y1, y2, y6, y7, y8, y9, y10, y11, hwid⟩ :=
      Refine.Atom.all_of_abiShape (code := img.code) (mem := o.store) hwo
    exact run5 hF hplaced hcmp hset hslotS hcode hout hap hwin hroom ht'
      ((Refine.Atom.all_append ..).2 ⟨hK, hwid⟩) hpos (by refine_arith) hro6 hW'

set_option maxHeartbeats 400000 in
/-- **`sha256Digest`'s contract with its frame**, in every image that registers it at a placement
where its code is placed, its slots linked and its callees meeting the contracts of its fragment
(`sha256DigestEnv`): called as System V calls it, with `DigestOk` and the ABI's shape of the
registers, it returns to its caller with RSP, the callee-saved registers and the floating-point
controls restored and the registers' shape, having written the 32 bytes at `out` and nothing else
but its stack. Blocks 0, 1, 3 and 4 here, the rest from `run2` and `run5`. -/
@[vm_spec "sha256Digest"]
theorem sha256Digest_satisfies_framed (img : Image Ram) (π : Placement)
    (h : img.entry "sha256Digest" = some ⟨Lifted.Fn.sha256Digest.fn, π⟩)
    (hplaced : Lifted.Fn.sha256Digest.code.Placed π img.code)
    (hlinked : sha256DigestEnv.Linked π img.code) (henv : sha256DigestEnv.Holds img π) :
    Satisfies img "sha256Digest"
      (Lifted.Fn.sha256Digest.frameInfo.withFrame img.code
        (sha256DigestCore img.code).withAbiShape) := by
  obtain ⟨hmemcpy, hcomp, hmemset, -⟩ : Satisfies img "memcpy"
      (X86Proofs.UserProofs.Memcpy.Lifted.Fn.memcpy.frameInfo.withFrame img.code
        (memcpyCore img.code).withAbiShape) ∧
      Satisfies img "sha256Compress" (sha256CompressSpec img.code) ∧
      Satisfies img "memset" (X86Proofs.UserProofs.Memset.Lifted.Fn.memset.frameInfo.withFrame
        img.code (memsetCore img.code).withAbiShape) ∧ True := henv
  obtain ⟨-, ⟨hslotC, hslotS, -⟩, -⟩ := hlinked
  have hF : img.func "sha256Digest" = some (Lifted.Fn.sha256Digest.fn.ir π) :=
    Image.func_of_entry h
  have hcmp : Satisfies img "sha256Compress"
      (sha256CompressFrame.withFrame img.code (sha256CompressCore img.code).withAbiShape) := hcomp
  have hcpyR := hmemcpy.framed_readOnly
  have hcmpR := hcmp.framed_readOnly
  have hsa0 : π.pc Lifted.Fn.sha256Digest.code 23 + 6 +
      BitVec.signExtend 64 (π.rel32 Lifted.Fn.sha256Digest.code 0) = π.sym "slot:memcpy" :=
    hplaced.pcrel_eq_sym (r := 0) rfl (.inl rfl) (by decide)
  refine Satisfies.of_frameAt hF Lifted.Fn.sha256Digest.frameAt_entry rfl rfl
    fun fr _ args t ht hat ⟨hok, hw⟩ => ?_
  have hst := (FrameInfo.frameAtoms_iff.1 (show Refine.Atom.All img.code args fr.original
    (Lifted.Fn.sha256Digest.frameInfo.frameAtoms FrameInfo.entryFrame fr) from hat)).stack
  have hwin : Refine.Writable img.code fr.original (fr.rsp - 656) 656 := hst.window (by decide)
  have hroom : fr.low.toNat + 656 ≤ fr.rsp.toNat := hst.room
  have hcode := hok.codeLow
  have hap := hok.outputApart
  have hapIn := hok.inputApart
  obtain ⟨x0, x10, x11, hwid⟩ := Refine.Atom.all_of_abiShape_entry (code := img.code)
    (mem := fr.original) hw
  have hat' := (Refine.Atom.all_append ..).2 ⟨hat, (Refine.Atom.all_append ..).2 ⟨hwid,
    (show Refine.Atom.All img.code args fr.original [.readable fr.rdi fr.rsi.toNat] from
      ⟨hok.input, trivial⟩)⟩⟩
  clear hat hwid
  have hW0 : Refine.RamWriteFrame fr.original fr.original (digestRegions fr) :=
    Refine.RamWriteFrame.refl _ _
  refine Thread.of_ahead_readOnly hF (Thread.ReachClosed.exists_exec img _) ht hok.readOnly ?_
  x86_block using hat'
  all_goals try (rw [hsa0]; first
    | exact hslotC.memLoad (ReadOnlyIn.of_frame_writable hok.readOnly (by frame_stores) hwin)
    | exact hslotC.memLoad_lt (ReadOnlyIn.of_frame_writable hok.readOnly (by frame_stores) hwin)
    | exact hslotC.loadOk (ReadOnlyIn.of_frame_writable hok.readOnly (by frame_stores) hwin))
  · -- more than 63 bytes: the whole blocks compressed (block 3)
    intro hro
    rw [hfin] at hro
    have hro1 : ReadOnlyIn img.code mem' := hro
    have hWc : Refine.RamWriteFrame fr.original mem' (digestRegions fr) := by
      rw [← hmem]
      exact hW0.trans (by frame_stores) (Refine.RegionsWithin.refl _)
    clear hro
    x86_call hcmpR
    case hretLow => exact hplaced.pc_lt hcode (j := 35) (b := 0x44) (by kernel_rfl)
    case pre.refine_1 =>
      exact ⟨Refine.Writable.sub (b := fr.rsp - 656) (len := 656) (by assumption) (by refine_arith)
          (by refine_arith),
        Refine.Readable.sub (b := fr.rdi) (len := fr.rsi.toNat) (by assumption) (by refine_arith)
          (by refine_arith), .inr (by refine_arith)⟩
    case apart =>
      intro r hr
      simp only [sha256CompressCore, List.mem_singleton] at hr
      subst hr
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine_arith
    case cont =>
      obtain ⟨⟨-, hwo⟩, hro4⟩ := hpost
      have hW' : Refine.RamWriteFrame fr.original o.store (digestRegions fr) := hWc.trans hframe (by
        simp only [sha256CompressCore]
        regions)
      obtain ⟨y0, y1, y2, y6, y7, y8, y9, y10, y11, hwid⟩ :=
        Refine.Atom.all_of_abiShape (code := img.code) (mem := o.store) hwo
      have hkept := hret.kept (by decide)
      simp only [Activation.ofCall, Vector.getElem_mk, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero, Value.get_mk] at hkept
      exact run4 hF hplaced hcmp hcpyR hmemset hslotC hslotS hcode hok.input hok.output hap hapIn
        hwin hroom ht' ((Refine.Atom.all_append ..).2 ⟨hK,
          (Refine.Atom.all_append ..).2 ⟨hkept, hwid⟩⟩) hro4 hW'
  · -- at most 63 bytes: copied to the buffer (block 1)
    intro hro
    rw [hfin] at hro
    have hro1 : ReadOnlyIn img.code mem' := hro
    have hWc : Refine.RamWriteFrame fr.original mem' (digestRegions fr) := by
      rw [← hmem]
      exact hW0.trans (by frame_stores) (Refine.RegionsWithin.refl _)
    clear hro
    have hlen : fr.rsi.toNat ≤ 63 := by bv_omega
    x86_call hcpyR
    case hretLow => exact hplaced.pc_lt hcode (j := 24) (b := 0x44) (by kernel_rfl)
    case pre.refine_1 =>
      exact ⟨memcpyOk_of (Refine.Readable.sub (b := fr.rdi) (len := fr.rsi.toNat) (by assumption)
          (by refine_arith) (by refine_arith))
        (Refine.Writable.sub (b := fr.rsp - 656) (len := 656) (by assumption) (by refine_arith)
          (by refine_arith)) (by refine_arith),
        RangeApart.of_toNat (by refine_arith) (by refine_arith) (by refine_arith)⟩
    case apart =>
      intro r hr
      simp only [memcpyCore, List.mem_singleton] at hr
      subst hr
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine_arith
    case cont =>
      obtain ⟨⟨-, hwo⟩, hro2⟩ := hpost
      have hW' : Refine.RamWriteFrame fr.original o.store (digestRegions fr) := hWc.trans hframe (by
        simp only [memcpyCore]
        regions)
      obtain ⟨y0, y1, y2, y6, y7, y8, y9, y10, y11, hwid⟩ :=
        Refine.Atom.all_of_abiShape (code := img.code) (mem := o.store) hwo
      exact run2 hF hplaced hcmp hmemset hslotS hcode hok.output hap hwin hroom hlen ht'
        ((Refine.Atom.all_append ..).2 ⟨hK, hwid⟩) hro2 hW'

end X86Proofs.UserProofs.Sha256Digest
