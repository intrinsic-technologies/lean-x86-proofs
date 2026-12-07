import X86Proofs.UserProofs.PutRecord.Lifted
import X86Proofs.UserProofs.Memcpy
import X86Proofs.Refine.Lemma.Store
import X86Proofs.VM.CallSite
import X86Proofs.VM.EnvAttr
import X86Proofs.VM.Pcrel
import X86Proofs.VM.Registry

/-!
# `put_record`'s contract

`put_record(dst, src, len)` (`BareMetalLiftExamples/Record`, where it was frozen by
`userproofs.py add-fn`) writes a record at `dst`: `len` as
a little-endian 64-bit word, then the `len` bytes at `src`. Its one block stores RDX at RDI, adds 8
to RDI and jumps to `memcpy` through a pointer slot in read-only data (`jmp [rip + d]`). `Lifted/`
is its frozen lift: the slot's relocation is against a symbol of its own, `slot:memcpy` (`pc32`),
so that the lift fits any layout of the data around it, and its fragment of its code
(`Lifted.Fn.put_record.env`, `@[vm_env "put_record" frozen]`) has `memcpy` as callee and
`slot:memcpy` as slot.

Its contract with its frame (`put_record_satisfies_framed`, its frozen frame around
`putRecordCore`, with the ABI's shape, `FnCore.withAbiShape`) assumes, through its fragment
`putRecordEnv` (that shape):

- **the slot** (`hlinked`): its 8 bytes `memcpy`'s address, in the code, which the jump's guard
  reads (`Slot.LinkedAt.memLoad`, `.loadOk`, `.memLoad_lt`); its address is the relocation's fit
  (`FuncCode.Placed.pcrel_eq_sym`);
- **`memcpy`'s contract with its frame** (`henv`, its source `memcpy_satisfies_framed`), applied to
  the jump by `Satisfies.tailFramed`, as `BareMetalLiftExamples/Record/Stage5Proof.lean` does at
  the pinned binary's image; the jump's registers' shape from the entry's (`abi_shape`), the
  return's `memcpy`'s.

It is that proof at every image and placement (first written in the plan's pilot, R13).
-/

namespace X86Proofs.UserProofs.PutRecord

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open X86Proofs.UserProofs.Memcpy (MemcpyOk memcpyCore)

/-- The bytes `put_record` writes: the header's 8 and the `len` after them, at `dst`. -/
def recordRegion (dst : BitVec 64) (len : Nat) : Prelude.MemoryRegion := ⟨dst.toNat, 8 + len⟩

/-- The memory a record leaves of `mem`: `len` stored at `dst`, then the `len` bytes at `src`
copied to `dst + 8` (`memCopy`). -/
def record (mem : Ram) (dst src len : BitVec 64) : Ram :=
  memCopy (memStore mem dst len) (dst + 8) src len.toNat

/-- What writing a record of `len` bytes from `src` at `dst` asks of the memory `mem` of a program
whose code is `code`: the record's `8 + len` bytes writable, the source readable, the two apart
when there is anything to copy, and the code's bytes (its read-only data among them) in memory. -/
structure RecordOk (code : CodeMap) (mem : Ram) (dst src : BitVec 64) (len : Nat) : Prop where
  writable : Refine.Writable code mem dst (8 + len)
  readable : Refine.Readable mem src len
  apart : len = 0 ∨ src.toNat + len ≤ dst.toNat ∨ dst.toNat + (8 + len) ≤ src.toNat
  readOnly : ReadOnlyIn code mem

/-- `put_record`'s core, for an activation `fr` (`dst` its RDI, `src` its RSI, `len` its RDX): from
`RecordOk`, with the record apart from the stack and the return slot, the memory at the return is
`record`; it writes the record's bytes and nothing else but its (empty) stack. -/
def putRecordCore (code : CodeMap) : FnCore where
  Ctx := Unit
  pre _ fr _ mem := RecordOk code mem fr.rdi fr.rsi fr.rdx.toNat ∧
    (fr.rdi.toNat + (8 + fr.rdx.toNat) ≤ fr.low.toNat ∨ fr.rsp.toNat + 8 ≤ fr.rdi.toNat)
  post _ fr o := o.store = record fr.original fr.rdi fr.rsi fr.rdx
  footprint _ fr := [recordRegion fr.rdi fr.rdx.toNat]

/-- `dst + 8` as a number, when the record's `8 + len` bytes at `dst` lie below 4 GiB. -/
theorem toNat_dst8 {dst : BitVec 64} {len : Nat} (h : dst.toNat + (8 + len) ≤ 2 ^ 32) :
    (dst + 8).toNat = dst.toNat + 8 :=
  X86Proofs.UserProofs.toNat_add_ofNat dst (i := 8) (by omega)

/-- The copy `put_record` asks of `memcpy`, the `len` bytes at `src` to `dst + 8`, is allowed
(`MemcpyOk`) in the memory after the header's store at `dst`. -/
theorem memcpyOk_of_recordOk {code : CodeMap} {mem : Ram} {dst src : BitVec 64} {len : Nat}
    (h : RecordOk code mem dst src len) (v : BitVec 64) :
    MemcpyOk code (memStore mem dst v) src (dst + 8) len := by
  have hw := h.writable
  have hwl := hw.readable.low
  have hsl := h.readable.low
  have hd8 := toNat_dst8 hwl
  have hadd (i : Nat) : dst + 8 + BitVec.ofNat 64 i = dst + BitVec.ofNat 64 (8 + i) :=
    X86Proofs.UserProofs.add_ofNat_add dst 8 i
  refine ⟨hsl, by omega, fun i hi => memStore_isSome _ _ _ _ (h.readable.present i hi),
    fun i hi => ?_, ?_, ?_, fun x hx i hi => ?_⟩
  · rw [hadd]
    exact memStore_isSome _ _ _ _ (hw.readable.present _ (by omega))
  · have := h.apart
    omega
  · rw [hd8]
    exact hw.tables.sub (by omega) (by omega)
  · rw [hadd]
    exact hw.notCode x hx _ (by omega)

/-- `put_record`'s fragment: it jumps to `memcpy` through the slot `slot:memcpy`, assuming
`memcpy`'s contract with its frame. -/
@[vm_env "put_record"]
def putRecordEnv : VmEnvironmentFragment Ram where
  callees := [{
    name := "memcpy"
    sig := X86Proofs.UserProofs.Memcpy.Lifted.Fn.memcpy.sig
    spec := fun img _ =>
      X86Proofs.UserProofs.Memcpy.Lifted.Fn.memcpy.frameInfo.withFrame img.code
        (memcpyCore img.code).withAbiShape
    source := ``X86Proofs.UserProofs.Memcpy.memcpy_satisfies_framed }]
  slots := [⟨"slot:memcpy", "memcpy"⟩]

/-- **`put_record`'s contract with its frame**, in every image that registers it at a placement
where its code is placed, its slot linked to `memcpy` and `memcpy` meeting its contract with its
frame (`putRecordEnv`): called as System V calls it, with the record writable, the source readable
and apart from it, the record apart from its stack and return slot, the image's read-only bytes in
memory and the ABI's shape of the registers, it returns to its caller with RSP and the callee-saved
registers restored, the memory `record` and the registers' shape. -/
@[vm_spec "put_record"]
theorem put_record_satisfies_framed (img : Image Ram) (π : Placement)
    (h : img.entry "put_record" = some ⟨Lifted.Fn.put_record.fn, π⟩)
    (hplaced : Lifted.Fn.put_record.code.Placed π img.code)
    (hlinked : putRecordEnv.Linked π img.code) (henv : putRecordEnv.Holds img π) :
    Satisfies img "put_record" (Lifted.Fn.put_record.frameInfo.withFrame img.code
      (putRecordCore img.code).withAbiShape) := by
  obtain ⟨hmemcpy, -⟩ : Satisfies img "memcpy"
      (X86Proofs.UserProofs.Memcpy.Lifted.Fn.memcpy.frameInfo.withFrame img.code
        (memcpyCore img.code).withAbiShape) ∧ True := henv
  obtain ⟨-, ⟨hslotL, -⟩, -⟩ := hlinked
  rintro ⟨fr, ⟨⟩⟩ args mem ⟨horig, hat, ⟨hok, hstack⟩, hshape⟩
  dsimp only at horig hat hok hstack ⊢
  subst horig
  have hget := (FrameInfo.frameAtoms_iff.1 hat).entry_get
  have hst := (FrameInfo.frameAtoms_iff.1 hat).stack
  have hw := hok.writable
  have hwl := hw.readable.low
  have hd8 := toNat_dst8 hwl
  have hroom := hst.room
  have hsl := hst.slot.low
  -- the header's store: inside the record, apart from its own instruction's bytes
  have hstore : StoreOk img.code fr.original fr.rdi 8 (π.pc Lifted.Fn.put_record.code 0) 3 :=
    Refine.StoreOk.of_region hw (Nat.le_refl _) (by omega) fun i hi j hj he =>
      hw.notCode _ (hplaced.instr_bytes (j := 0) (bytes := [0x48, 0x89, 0x17]) rfl _
        (mem_codeRange _ [0x48, 0x89, 0x17] j hj)) i (by omega) he.symm
  -- the jump's slot: its address the relocation's fit, its contents `hlinked`'s
  have hslotAddr : π.pc Lifted.Fn.put_record.code 2 + 6 +
      BitVec.signExtend 64 (π.rel32 Lifted.Fn.put_record.code 0) = π.sym "slot:memcpy" :=
    hplaced.pcrel_eq_sym (r := 0) rfl (.inl rfl) (by decide)
  have hro₁ := hok.readOnly.memStore fr.rdx hstore (by decide)
  -- the block: the store, then the jump to `memcpy` with `dst + 8` in RDI
  have hfin := Lifted.Fn.put_record.b0_eval img.code fr.original π args
  simp only [hget 7 (by decide) (by decide), hget 2 (by decide) (by decide), Activation.entryReg,
    hslotAddr] at hfin
  rw [ite_eq_left hstore,
    ite_eq_left ⟨hslotL.memLoad hro₁, hslotL.loadOk hro₁, hslotL.memLoad_lt hro₁⟩] at hfin
  -- `memcpy`'s contract with its frame, at the jump
  have hF := Image.func_of_entry h
  obtain ⟨o, hexec, hret⟩ := hmemcpy.tailFramed (coreF := (putRecordCore img.code).withAbiShape)
    (cf := ())
    (cg := ())
    (t := ⟨"put_record", 0, 0, ⟨args, Lifted.Fn.put_record.b0 π, fr.original⟩, []⟩)
    hF hfin rfl hat ((Refine.RamWriteFrame.refl _ _).memStore fr.rdx
      ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, Nat.le_refl _,
        show fr.rdi.toNat + 8 ≤ fr.rdi.toNat + (8 + fr.rdx.toNat) by omega, by omega⟩)
    ⟨by omega, fun _ h => by
      rcases List.mem_singleton.1 h with rfl
      show fr.rsp.toNat + 8 ≤ fr.rdi.toNat ∨ fr.rdi.toNat + (8 + fr.rdx.toNat) ≤ fr.rsp.toNat
      omega⟩ hat
    (set := [7]) rfl rfl (by decide) (by decide)
    ⟨⟨memcpyOk_of_recordOk hok fr.rdx, (RangeApart.of_toNat (by omega) (by omega) (by omega) :
      RangeApart (fr.rdi + 8) fr.rdx.toNat fr.rsp 8)⟩, by abi_shape⟩
    (fun _ h => by
      rcases List.mem_singleton.1 h with rfl
      exact ⟨_, List.mem_singleton_self _, show fr.rdi.toNat ≤ (fr.rdi + 8).toNat by omega,
        show (fr.rdi + 8).toNat + fr.rdx.toNat ≤ fr.rdi.toNat + (8 + fr.rdx.toNat) by omega⟩)
    fun _ h => ⟨h.1.2, h.2⟩
  exact ⟨_, o, (Thread.enterFn_of_func hF args _ []).trans
    (Thread.enter_of_blocks hF rfl args _ []), hexec, hret⟩

end X86Proofs.UserProofs.PutRecord
