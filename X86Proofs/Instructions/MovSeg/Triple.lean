import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Mov.Generated.MR.Step
import X86Proofs.Instructions.Cmp.Generated.RM.Step
import X86Proofs.Instructions.Sub.Generated.RM.Step
import X86Proofs.Step.DecodeAt

/-!
# Loads, stores and comparisons through FS or GS, on any machine

An operand with a segment override (`64` for FS, `65` for GS, `seg : SegReg`) is at the segment's
base plus the operand's address, wrapping at 2^64. A compiled program reads through FS its thread
pointer (musl's `mov rax, fs:[0]`, `64 48 8B 04 25 00 00 00 00`: an absolute `disp32` with no base
and no index, `AddrMode.abs none 0 0`) and its stack protector's canary (`fs:0x28`). The effects
here read the base from the state they start in (`segBase (seg.read s)`), as the lifted IR has it
(its registers `Lift.Reg.fsBase` and `.gsBase`), so that an effect is a function of the state alone
(`Effect.Local` by `Obs.segBase_read`).

- `DataSegLoadPre p seg addr len`, `DataSegStorePre p seg addr len`: the data model's load or
  store precondition at the segment's base plus `addr s` (`DataLoadPre`, `DataStorePre`), and the
  segment usable for a data access (`SegReady`: its base reads, a 64-bit-mode data segment, not a
  system segment). On a LinuxUser process FS and GS are usable in every state ready at an
  instruction boundary, so the lifted IR's guard is the load's or the store's alone.
- `mov r64, seg:[am]` (`REX.W 8B /r`): `movR64SegM64Effect`, `mov_r64_seg_m64_step_data` (the
  step), `mov_r64_seg_m64_effect_step_data`, `mov_r64_seg_m64_effect_exact_data` (memory
  unchanged).
- `mov seg:[am], r64` (`REX.W 89 /r`): `movSegM64R64Effect` (a `storeEffect`),
  `mov_seg_m64_r64_effect_step_data`, `mov_seg_m64_r64_effect_exact_data`.
- `cmp r64, seg:[am]` (`REX.W 3B /r`), the stack protector's check: `cmpR64SegM64Effect`,
  `cmp_r64_seg_m64_effect_step_data`, `cmp_r64_seg_m64_effect_exact_data`.

The bare machine's `_seg` encodings of the families (`mov_r64_m64_seg_effect_step`, …, under
`SegLoadPre` with the base a parameter) are stated for the bare machine only.
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

/-! ### Effects -/

section Effects

variable {τ : Type} [PhysicalMemory τ]

/-- The effect of `mov dst, qword seg:[am]` at `p`, an instruction of `len` bytes: RIP = `p + len`,
the register `dst` set to the 8 bytes at the base of `seg` plus the operand's address in the start
state. -/
def movR64SegM64Effect (p : BitVec 64) (len : Nat) (seg : SegReg) (dst : BitVec 5)
    (am : AddrMode) (s : X86.State τ) : Effect :=
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.reg dst : Operand 64),
      (Operand.mem (segBase (seg.read s) + am.addr s (p + BitVec.ofNat 64 len)) :
        Operand 64).read s⟩] }

@[simp] theorem movR64SegM64Effect_components (p : BitVec 64) (len : Nat)
    (seg : SegReg) (dst : BitVec 5) (am : AddrMode) (s : X86.State τ) :
    (movR64SegM64Effect p len seg dst am s).components = [.reg dst, .rip] := rfl

/-- The effect of `mov qword seg:[am], src` at `p`, an instruction of `len` bytes: the 8 bytes at
the base of `seg` plus the operand's address set to register `src`. -/
def movSegM64R64Effect (p : BitVec 64) (len : Nat) (seg : SegReg) (src : BitVec 5)
    (am : AddrMode) : X86.State τ → Effect :=
  storeEffect p len (fun s => segBase (seg.read s) + am.addr s (p + BitVec.ofNat 64 len))
    fun s => (Operand.reg src : Operand 64).read s

@[simp] theorem movSegM64R64Effect_components (p : BitVec 64) (len : Nat) (seg : SegReg)
    (src : BitVec 5) (am : AddrMode) (s : X86.State τ) :
    (movSegM64R64Effect p len seg src am s).components =
      [.mem (segBase (seg.read s) + am.addr s (p + BitVec.ofNat 64 len)) 8, .rip] := by
  simp [movSegM64R64Effect]

/-- The effect of `cmp dst, qword seg:[am]` at `p`, an instruction of `len` bytes: RIP = `p + len`
and the status flags of `dst` minus the 8 bytes at the base of `seg` plus the operand's
address. -/
def cmpR64SegM64Effect (p : BitVec 64) (len : Nat) (seg : SegReg) (dst : BitVec 5)
    (am : AddrMode) (s : X86.State τ) : Effect :=
  let a := (Operand.reg dst : Operand 64).read s
  let b := (Operand.mem (segBase (seg.read s) + am.addr s (p + BitVec.ofNat 64 len)) :
    Operand 64).read s
  { rip := p + BitVec.ofNat 64 len
    writes := []
    flags := some (.ofStatusFlags (cmpSpec a b)) }

@[simp] theorem cmpR64SegM64Effect_components (p : BitVec 64) (len : Nat) (seg : SegReg)
    (dst : BitVec 5) (am : AddrMode) (s : X86.State τ) :
    (cmpR64SegM64Effect p len seg dst am s).components = [.flags, .rip] := rfl

/-- The effect of `sub dst, qword seg:[am]` at `p`, an instruction of `len` bytes: RIP = `p + len`,
register `dst` set to `dst` minus the 8 bytes at the base of `seg` plus the operand's address, and
the status flags of that subtraction. -/
def subR64SegM64Effect (p : BitVec 64) (len : Nat) (seg : SegReg) (dst : BitVec 5)
    (am : AddrMode) (s : X86.State τ) : Effect :=
  let a := (Operand.reg dst : Operand 64).read s
  let b := (Operand.mem (segBase (seg.read s) + am.addr s (p + BitVec.ofNat 64 len)) :
    Operand 64).read s
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.reg dst : Operand 64), a - b⟩]
    flags := some (.ofStatusFlags (subSpec a b).2) }

@[simp] theorem subR64SegM64Effect_components (p : BitVec 64) (len : Nat) (seg : SegReg)
    (dst : BitVec 5) (am : AddrMode) (s : X86.State τ) :
    (subR64SegM64Effect p len seg dst am s).components = [.reg dst, .flags, .rip] := rfl

end Effects

section Generic

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

/-! ### Preconditions -/

/-- The precondition of a load at `p` through segment register `seg` (FS or GS) on any machine with
a data model: the load's (`DataLoadPre`) at the segment's base plus the operand's offset `addr s`,
and the segment usable for a data access (`SegReady`). -/
structure DataSegLoadPre [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64) (seg : SegReg)
    (addr : X86.State σ → BitVec 64) (len : Nat) (s : X86.State σ) : Prop where
  load : DataLoadPre p (fun s => segBase (seg.read s) + addr s) len s
  ready : SegReady (seg.read s)

/-- The precondition of a store at `p` through segment register `seg` (FS or GS) on any machine with
a data model: the store's (`DataStorePre`) at the segment's base plus the operand's offset
`addr s`, and the segment usable for a data access (`SegReady`). -/
structure DataSegStorePre [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64) (seg : SegReg)
    (addr : X86.State σ → BitVec 64) (len : Nat) (s : X86.State σ) : Prop where
  store : DataStorePre p (fun s => segBase (seg.read s) + addr s) len s
  ready : SegReady (seg.read s)

/-! ### `mov r64, seg:[am]` -/

/-- Decoding `pfx rex 8B modrm rest` with a segment-override prefix `pfx` (`64`/`65`), a REX
prefix and `mod ≠ 3`, on any machine: from the state after the prefix scan (three fetches),
`Decode_Legacy_0` fetches the opcode and the ModRM byte and calls `MOV_GPRv_MEMv_1` with RIP + 4,
in the context the scan produced (`segRexContext`). -/
theorem decodeLegacy0_run_of_seg_rex_8B_memory [Bindings] [MemoryModel σ] (s : X86.State σ)
    (h : ReadyToStep s) (r : SegReg) (rex modrm : UInt8) (hmod : modrmMod modrm ≠ 3)
    (rest : List UInt8) (hcode : BytesAt s s.RIP (r.prefixByte :: rex :: 0x8B :: modrm :: rest))
    (hlow : s.RIP.toNat + (r.prefixByte :: rex :: 0x8B :: modrm :: rest).length ≤ memoryLimit σ) :
    (Decode_Legacy_0 (BitVec.add s.RIP (BitVec.ofNat 64 2))
        (segRexContext s.DS (r.read s) rex.toBitVec)).run (afterFetches (beforeFetch s) 3) =
      some ((X86.Instructions.MOV_GPRv_MEMv_1 (BitVec.add s.RIP (BitVec.ofNat 64 4))
        (segRexContext s.DS (r.read s) rex.toBitVec) (modrmMod modrm) (modrmReg modrm)
        (modrmRm modrm)).run (afterFetches (beforeFetch s) 5)) := by
  have := decodeLegacy0_run_of_modrm_at s h _ 2 0x8B modrm hcode hlow rfl rfl (by decide)
    (segRexContext s.DS (r.read s) rex.toBitVec) _ _
    (fun a u hf hmode => decodeLegacy0_run_of_opcode8B a u _ _ rfl hf hmode)
    (fun a u hf hmode hfe => decodeLegacy0Opcode8B_run_of_memory a u _ _ _ hmod hmode hfe hf)
  rw [add_ofNat_add s.RIP 2 2] at this
  exact this

/--
The step of `mov r64, seg:[mem]` (`64`/`65`, `REX.W 8B /r`, `mod ≠ 3`) on any machine with a data
model, for any destination of the 16 registers and any addressing shape `am`. If the machine is
ready to step, the segment register `r` is ready for a data access (`SegReady`), the instruction
is at RIP below the model's limit, and the 8 bytes at the segment's base plus
`am.addrAt s (4 + am.tail.length)` can be read (they may cross a page), one `step` loads them into
the `reg` register (extended by REX.R), with `Next_IP` = RIP + `4 + am.tail.length`.
-/
theorem mov_r64_seg_m64_step_data [Bindings] [MemoryModel σ] [DataModel σ] (s : X86.State σ)
    (h : ReadyToStep s) (r : SegReg) (hsr : SegReady (r.read s)) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB)
    (hcode : BytesAt s s.RIP (r.prefixByte :: rex :: 0x8B :: am.modrm reg :: am.tail))
    (hlow : s.RIP.toNat + (4 + am.tail.length) ≤ memoryLimit σ)
    (hread : DataReadable s (segBase (r.read s) + am.addrAt s (4 + am.tail.length)) 8) :
    let dst : Operand 64 := .reg (gprNumber 0 (rexR rex.toBitVec) reg)
    X86.Machine.step s translation events = some (.next (afterStep s (4 + am.tail.length) fun t =>
      writeResult (dataAccess t "load") dst
        (movSpec ((Operand.mem (segBase (r.read s) + am.addrAt s (4 + am.tail.length)) :
          Operand 64).read t))
        (BitVec.add s.RIP (BitVec.ofNat 64 (4 + am.tail.length))))) := by
  intro dst
  have h5 := am.tail_length_le
  have hlow' : s.RIP.toNat + (r.prefixByte :: rex :: 0x8B :: am.modrm reg :: am.tail).length ≤
      memoryLimit σ := by
    simp only [List.length_cons]; omega
  let ctx := segRexContext s.DS (r.read s) rex.toBitVec
  have hdecode := decodeLegacy0_run_of_seg_rex_8B_memory s h r rex (am.modrm reg)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) am.tail hcode hlow'
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmReg_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP
      (r.prefixByte :: rex :: 0x8B :: am.modrm reg :: am.tail) := hcode
  have hea := effectiveAddress_run_of_segment (beforeFetch s) 5 h.fetchReady am hv ctx
    (SegAddrContext.seg_rex _ _ hsr _ am hx hb) (fun _ => r.read s) (fun _ => rfl) hc hlow' 4
    (fun j _ => by rw [show 4 + j = j + 1 + 1 + 1 + 1 by omega]; rfl) (by simp; omega) (by omega)
  rw [show 5 + am.tail.length = 4 + am.tail.length + 1 by omega] at hea
  replace hea : (Effective_Address 64 ctx am.mod am.rm 1
      (BitVec.add s.RIP (BitVec.ofNat 64 4))).run (afterFetches (beforeFetch s) 5) =
      (.ok (am.offset (beforeFetch s), r.read s,
        BitVec.add s.RIP (BitVec.ofNat 64 (4 + am.tail.length)), am.isRip, am.baseUsesRsp),
        afterFetches (beforeFetch s) (4 + am.tail.length + 1)) := hea
  let t := afterFetches (beforeFetch s) (4 + am.tail.length + 1)
  have hmode : In64BitMode t := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have ht : DataModel.DataReady t :=
    DataModel.dataReady_of_fixedPart (DataModel.modelReady_dataReady h.model)
      (by simp only [t, fixedPart, afterFetches, beforeFetch, resetStepFields]) rfl
  have haddr : am.addr (beforeFetch s) (BitVec.add s.RIP (BitVec.ofNat 64 (4 + am.tail.length))) =
      am.addrAt s (4 + am.tail.length) := AddrMode.addr_of_gpr rfl _
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (4 + am.tail.length)))
  rw [haddr] at hrip
  rw [mov_r_m_form _ t _ _ _ _ _ 64 (.inl rfl) (hrex.operand_size_seg _ _) rfl rfl _ _ _ _ _ hea
    hrip _ (hsr.access _) ht hmode hread.low hread.mem] at hdecode
  have hdst : gprNumber ctx.rex_r4 ctx.rex_r3 reg = gprNumber 0 (rexR rex.toBitVec) reg := rfl
  dsimp only at hdecode
  rw [hdst] at hdecode
  have hsc := scanContext_seg_rex s.DS (PrefixSegments.ofState s) r hrex.rexPrefix
  rw [← hsc] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_scan_legacy0 s _ h [r.prefixByte, rex] 0x8B (am.modrm reg :: am.tail)
    (by simp [r.scanPrefix, hrex.rexPrefix.scanPrefix])
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) (by simp) hcode hlow' hdecode
    (hmode.of_cs_lma_eq rfl rfl)

/-- The step of `mov r64, seg:[am]` with its effect on any machine with a data model: from a ready
state with the instruction in memory, RIP = `p`, the segment usable and the 8 bytes at its base
plus the operand's address readable (`DataSegLoadPre`), one `step` reaches a ready state with the
effect `movR64SegM64Effect`: the register holds the bytes, and every other register and every
storage cell is unchanged. -/
theorem mov_r64_seg_m64_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64)
    (seg : SegReg) (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepEffect (σ := σ)
      (DataSegLoadPre p seg (fun s => am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length))) 8)
      (codeRange p (seg.prefixByte :: rex :: 0x8B :: am.modrm reg :: am.tail))
      (movR64SegM64Effect p (4 + am.tail.length) seg (gprNumber 0 (rexR rex.toBitVec) reg) am) := by
  rintro s h hcode ⟨⟨hp, hread⟩, hseg⟩
  subst hp
  have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  refine ⟨_, mov_r64_seg_m64_step_data s h seg hseg rex hrex reg am hv hx hb hcode.bytesAt hlow
    hread, ReadyToStep.afterStep_load h _ _ _ _,
    ⟨afterStep_load_rip h _ _ _ _, ?_, trivial, AgreesExcept.afterStep_load s _ _ _ _⟩⟩
  show Operand.read _ _ = _
  rw [Operand.read_afterStep]
  simp only [Operand.read_writeResult_self, movSpec, Operand.read_afterFetches,
    Operand.read_beforeFetch]
  rfl

/-- The step of `mov r64, seg:[mem]` keeps memory, as its effect, which writes none, says. -/
theorem mov_r64_seg_m64_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64)
    (seg : SegReg) (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepExact (σ := σ)
      (DataSegLoadPre p seg (fun s => am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length))) 8)
      (codeRange p (seg.prefixByte :: rex :: 0x8B :: am.modrm reg :: am.tail))
      (movR64SegM64Effect p (4 + am.tail.length) seg (gprNumber 0 (rexR rex.toBitVec) reg) am) :=
  StepExact.of_keeps (fun s h hcode hpre => by
      obtain ⟨⟨hp, hread⟩, hseg⟩ := hpre
      subst hp
      have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ memoryLimit σ := by
        have := am.tail_length_le
        have := hcode.below (by simp) (by simp; omega)
        simp only [List.length_cons] at this
        omega
      exact ⟨_, mov_r64_seg_m64_step_data s h seg hseg rex hrex reg am hv hx hb hcode.bytesAt hlow
        hread, rfl⟩)
    (fun _ _ => by simp [movR64SegM64Effect_components, Component.isMem])

/-! ### `mov seg:[am], r64` -/

/-- The step of `mov qword seg:[am], r64` from a state where its precondition holds, as
`StepEffect.of_store_data` takes it: the register stored at the segment's base plus the operand's
address. -/
private theorem mov_seg_m64_r64_step [Bindings] [MemoryModel σ] [DataModel σ] (s : X86.State σ)
    (h : ReadyToStep s) (seg : SegReg) (rex : UInt8) (hrex : RexWPrefix rex.toBitVec)
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX)
    (hb : rexB rex.toBitVec = am.rexB) {p : BitVec 64}
    (hcode : CodeIn (codeRange p (seg.prefixByte :: rex :: 0x89 :: am.modrm reg :: am.tail)) s)
    (hpre : DataSegStorePre p seg (fun s => am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length)))
      8 s) :
    X86.Machine.step s translation events = some (.next (afterStep s (4 + am.tail.length) fun t =>
      writeResult (dataAccess t "store")
        (.mem (segBase (seg.read s) + am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length))) :
          Operand 64)
        ((Operand.reg (gprNumber 0 (rexR rex.toBitVec) reg) : Operand 64).read s)
        (BitVec.add p (BitVec.ofNat 64 (4 + am.tail.length))))) := by
  have hr := hrex.rexPrefix
  obtain ⟨⟨hp, hw⟩, hseg⟩ := hpre
  subst hp
  have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hstep := mov_m_r_step s h [seg.prefixByte, rex] (by simp [seg.scanPrefix, hr.scanPrefix])
    (by simp) 64 (.inl rfl)
    (by rw [scanContext_seg_rex _ _ seg hr]; exact hrex.operand_size_seg _ _)
    (by rw [scanContext_seg_rex _ _ seg hr]; rfl) (by rw [scanContext_seg_rex _ _ seg hr]; rfl)
    (by rw [scanContext_seg_rex _ _ seg hr]; rfl) reg am hv
    (by rw [scanContext_seg_rex _ _ seg hr]; exact SegAddrContext.seg_rex _ _ hseg _ am hx hb)
    hcode.bytesAt hlow (by rw [scanContext_seg_rex _ _ seg hr, segAddr_segRexContext]; exact hw)
  simp only [scanContext_seg_rex _ _ seg hr, segAddr_segRexContext] at hstep
  have hsrc : gprNumber (segRexContext s.DS (seg.select (PrefixSegments.ofState s))
      rex.toBitVec).rex_r4 (segRexContext s.DS (seg.select (PrefixSegments.ofState s))
      rex.toBitVec).rex_r3 reg = gprNumber 0 (rexR rex.toBitVec) reg := rfl
  rw [hsrc] at hstep
  exact hstep

/-- The step of `mov qword seg:[am], r64` (`64`/`65`, `REX.W 89 /r`, `mod ≠ 3`) at `p` on any
machine with a data model: from a ready state with the instruction in memory, RIP = `p`, the segment
usable and the 8 bytes at its base plus the operand's address writable (`DataSegStorePre`), one
`step` stores the register there (`movSegM64R64Effect`). -/
theorem mov_seg_m64_r64_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64)
    (seg : SegReg) (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepEffect (σ := σ)
      (DataSegStorePre p seg (fun s => am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length))) 8)
      (codeRange p (seg.prefixByte :: rex :: 0x89 :: am.modrm reg :: am.tail))
      (movSegM64R64Effect p (4 + am.tail.length) seg (gprNumber 0 (rexR rex.toBitVec) reg) am) :=
  StepEffect.of_store_data (n := 64) (by decide) (by decide) _ _ (fun _ hs => hs.store)
    fun s h hcode hpre => mov_seg_m64_r64_step s h seg rex hrex reg am hv hx hb hcode hpre

/-- The step of `mov qword seg:[am], r64` writes memory exactly as its effect says. -/
theorem mov_seg_m64_r64_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64)
    (seg : SegReg) (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepExact (σ := σ)
      (DataSegStorePre p seg (fun s => am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length))) 8)
      (codeRange p (seg.prefixByte :: rex :: 0x89 :: am.modrm reg :: am.tail))
      (movSegM64R64Effect p (4 + am.tail.length) seg (gprNumber 0 (rexR rex.toBitVec) reg) am) :=
  StepExact.of_store_data _ _
    fun s h hcode hpre => mov_seg_m64_r64_step s h seg rex hrex reg am hv hx hb hcode hpre

/-! ### `cmp r64, seg:[am]` -/

/-- The step of `cmp r64, qword seg:[am]` from a state where its precondition holds. -/
private theorem cmp_r64_seg_m64_step [Bindings] [MemoryModel σ] [DataModel σ] (s : X86.State σ)
    (h : ReadyToStep s) (seg : SegReg) (rex : UInt8) (hrex : RexWPrefix rex.toBitVec)
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX)
    (hb : rexB rex.toBitVec = am.rexB)
    (hcode : CodeIn (codeRange s.RIP (seg.prefixByte :: rex :: 0x3B :: am.modrm reg :: am.tail)) s)
    (hseg : SegReady (seg.read s))
    (hread : DataReadable s (segBase (seg.read s) + am.addrAt s (4 + am.tail.length)) 8) :
    let ctx := segRexContext s.DS (seg.select (PrefixSegments.ofState s)) rex.toBitVec
    let addr := segBase (seg.read s) + am.addrAt s (4 + am.tail.length)
    let dst : Operand 64 := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
    X86.Machine.step s translation events = some (.next (afterStep s (4 + am.tail.length) fun t =>
      writeFlagsOutputs (dataAccess t "load")
        (cmpSpec (dst.read t) ((Operand.mem addr : Operand 64).read t)) 0
        (BitVec.add s.RIP (BitVec.ofNat 64 (4 + am.tail.length))))) := by
  intro ctx addr dst
  have hr := hrex.rexPrefix
  have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hstep := cmp_r_m_step_data s h [seg.prefixByte, rex]
    (by simp [seg.scanPrefix, hr.scanPrefix]) (by simp) 64 (.inl rfl)
    (by rw [scanContext_seg_rex _ _ seg hr]; exact hrex.operand_size_seg _ _)
    (by rw [scanContext_seg_rex _ _ seg hr]; rfl) (by rw [scanContext_seg_rex _ _ seg hr]; rfl)
    (by rw [scanContext_seg_rex _ _ seg hr]; rfl) reg am hv
    (by rw [scanContext_seg_rex _ _ seg hr]; exact SegAddrContext.seg_rex _ _ hseg _ am hx hb)
    hcode.bytesAt hlow (by rw [scanContext_seg_rex _ _ seg hr, segAddr_segRexContext]; exact hread)
  simp only [scanContext_seg_rex _ _ seg hr, segAddr_segRexContext] at hstep
  exact hstep

/-- The step of `cmp r64, qword seg:[am]` (`64`/`65`, `REX.W 3B /r`, `mod ≠ 3`) at `p` on any
machine with a data model: from a ready state with the instruction in memory, RIP = `p`, the segment
usable and the 8 bytes at its base plus the operand's address readable (`DataSegLoadPre`), one
`step` sets the status flags of the register minus those bytes (`cmpR64SegM64Effect`). -/
theorem cmp_r64_seg_m64_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64)
    (seg : SegReg) (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepEffect (σ := σ)
      (DataSegLoadPre p seg (fun s => am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length))) 8)
      (codeRange p (seg.prefixByte :: rex :: 0x3B :: am.modrm reg :: am.tail))
      (cmpR64SegM64Effect p (4 + am.tail.length) seg (gprNumber 0 (rexR rex.toBitVec) reg) am) := by
  rintro s h hcode ⟨⟨hp, hread⟩, hseg⟩
  subst hp
  refine ⟨_, cmp_r64_seg_m64_step s h seg rex hrex reg am hv hx hb hcode hseg hread,
    ReadyToStep.afterStep_loadWriteFlagsOutputs h _ _ _ _,
    ⟨afterStep_loadWriteFlagsOutputs_rip h _ _ _ _, trivial, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_loadWriteFlagsOutputs s _ _ _ _⟩⟩
  exact StatusFlagsOutcome.allows_ofStatusFlags _

/-- The step of `cmp r64, qword seg:[am]` keeps memory, as its effect, which writes none, says. -/
theorem cmp_r64_seg_m64_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64)
    (seg : SegReg) (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepExact (σ := σ)
      (DataSegLoadPre p seg (fun s => am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length))) 8)
      (codeRange p (seg.prefixByte :: rex :: 0x3B :: am.modrm reg :: am.tail))
      (cmpR64SegM64Effect p (4 + am.tail.length) seg (gprNumber 0 (rexR rex.toBitVec) reg) am) :=
  StepExact.of_keeps (fun s h hcode hpre => by
      obtain ⟨⟨hp, hread⟩, hseg⟩ := hpre
      subst hp
      exact ⟨_, cmp_r64_seg_m64_step s h seg rex hrex reg am hv hx hb hcode hseg hread, rfl⟩)
    (fun _ _ => by simp [cmpR64SegM64Effect_components, Component.isMem])

/-! ### `sub r64, seg:[am]` -/

/-- The step of `sub r64, qword seg:[am]` from a state where its precondition holds. -/
private theorem sub_r64_seg_m64_step [Bindings] [MemoryModel σ] [DataModel σ] (s : X86.State σ)
    (h : ReadyToStep s) (seg : SegReg) (rex : UInt8) (hrex : RexWPrefix rex.toBitVec)
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX)
    (hb : rexB rex.toBitVec = am.rexB)
    (hcode : CodeIn (codeRange s.RIP (seg.prefixByte :: rex :: 0x2B :: am.modrm reg :: am.tail)) s)
    (hseg : SegReady (seg.read s))
    (hread : DataReadable s (segBase (seg.read s) + am.addrAt s (4 + am.tail.length)) 8) :
    let ctx := segRexContext s.DS (seg.select (PrefixSegments.ofState s)) rex.toBitVec
    let addr := segBase (seg.read s) + am.addrAt s (4 + am.tail.length)
    let dst : Operand 64 := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
    X86.Machine.step s translation events = some (.next (afterStep s (4 + am.tail.length) fun t =>
      writeOutputs (dataAccess t "load") dst
        (subSpec (dst.read t) ((Operand.mem addr : Operand 64).read t)) 0
        (BitVec.add s.RIP (BitVec.ofNat 64 (4 + am.tail.length))))) := by
  intro ctx addr dst
  have hr := hrex.rexPrefix
  have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hstep := sub_r_m_step_data s h [seg.prefixByte, rex]
    (by simp [seg.scanPrefix, hr.scanPrefix]) (by simp) 64 (.inl rfl)
    (by rw [scanContext_seg_rex _ _ seg hr]; exact hrex.operand_size_seg _ _)
    (by rw [scanContext_seg_rex _ _ seg hr]; rfl) (by rw [scanContext_seg_rex _ _ seg hr]; rfl)
    (by rw [scanContext_seg_rex _ _ seg hr]; rfl) reg am hv
    (by rw [scanContext_seg_rex _ _ seg hr]; exact SegAddrContext.seg_rex _ _ hseg _ am hx hb)
    hcode.bytesAt hlow (by rw [scanContext_seg_rex _ _ seg hr, segAddr_segRexContext]; exact hread)
  simp only [scanContext_seg_rex _ _ seg hr, segAddr_segRexContext] at hstep
  exact hstep

/-- The step of `sub r64, qword seg:[am]` (`64`/`65`, `REX.W 2B /r`, `mod ≠ 3`) at `p` on any
machine with a data model: from a ready state with the instruction in memory, RIP = `p`, the segment
usable and the 8 bytes at its base plus the operand's address readable (`DataSegLoadPre`), one
`step` subtracts those bytes from the register (`subR64SegM64Effect`). -/
theorem sub_r64_seg_m64_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64)
    (seg : SegReg) (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepEffect (σ := σ)
      (DataSegLoadPre p seg (fun s => am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length))) 8)
      (codeRange p (seg.prefixByte :: rex :: 0x2B :: am.modrm reg :: am.tail))
      (subR64SegM64Effect p (4 + am.tail.length) seg (gprNumber 0 (rexR rex.toBitVec) reg) am) := by
  rintro s h hcode ⟨⟨hp, hread⟩, hseg⟩
  subst hp
  have hstep := sub_r64_seg_m64_step s h seg rex hrex reg am hv hx hb hcode hseg hread
  dsimp only at hstep
  have hdst : gprNumber (segRexContext s.DS (seg.select (PrefixSegments.ofState s))
      rex.toBitVec).rex_r4 (segRexContext s.DS (seg.select (PrefixSegments.ofState s))
      rex.toBitVec).rex_r3 reg = gprNumber 0 (rexR rex.toBitVec) reg := rfl
  rw [hdst] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_loadWriteOutputs h _ _ _ _ _,
    ⟨afterStep_loadWriteOutputs_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_loadWriteOutputs s _ _ _ _ _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self, subSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]
    rfl
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

/-- The step of `sub r64, qword seg:[am]` keeps memory, as its effect, which writes none, says. -/
theorem sub_r64_seg_m64_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64)
    (seg : SegReg) (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepExact (σ := σ)
      (DataSegLoadPre p seg (fun s => am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length))) 8)
      (codeRange p (seg.prefixByte :: rex :: 0x2B :: am.modrm reg :: am.tail))
      (subR64SegM64Effect p (4 + am.tail.length) seg (gprNumber 0 (rexR rex.toBitVec) reg) am) :=
  StepExact.of_keeps (fun s h hcode hpre => by
      obtain ⟨⟨hp, hread⟩, hseg⟩ := hpre
      subst hp
      exact ⟨_, sub_r64_seg_m64_step s h seg rex hrex reg am hv hx hb hcode hseg hread, rfl⟩)
    (fun _ _ => by simp [subR64SegM64Effect_components, Component.isMem])

end Generic

/-! ### Locality -/

@[x86_local] theorem movR64SegM64Effect_local {τ : Type} [PhysicalMemory τ] {p : BitVec 64}
    {len : Nat} {seg : SegReg} {dst : BitVec 5} {am : AddrMode} :
    Effect.Local (σ := τ) (movR64SegM64Effect p len seg dst am) := by
  effect_local [movR64SegM64Effect]

@[x86_local] theorem movSegM64R64Effect_local {τ : Type} [PhysicalMemory τ] {p : BitVec 64}
    {len : Nat} {seg : SegReg} {src : BitVec 5} {am : AddrMode} :
    Effect.Local (σ := τ) (movSegM64R64Effect p len seg src am) := by
  effect_local [movSegM64R64Effect, storeEffect]

@[x86_local] theorem cmpR64SegM64Effect_local {τ : Type} [PhysicalMemory τ] {p : BitVec 64}
    {len : Nat} {seg : SegReg} {dst : BitVec 5} {am : AddrMode} :
    Effect.Local (σ := τ) (cmpR64SegM64Effect p len seg dst am) := by
  effect_local [cmpR64SegM64Effect]

@[x86_local] theorem subR64SegM64Effect_local {τ : Type} [PhysicalMemory τ] {p : BitVec 64}
    {len : Nat} {seg : SegReg} {dst : BitVec 5} {am : AddrMode} :
    Effect.Local (σ := τ) (subR64SegM64Effect p len seg dst am) := by
  effect_local [subR64SegM64Effect]

/-- `mov rax, fs:[0]` (`64 48 8B 04 25 00 00 00 00`), musl's read of its thread pointer: the
absolute operand `[0]` (a SIB byte with no base and no index, `disp32`) behind the FS prefix. -/
example : (SegReg.fs.prefixByte :: (0x48 : UInt8) :: 0x8B :: (AddrMode.abs none 0 0).modrm 0 ::
    (AddrMode.abs none 0 0).tail) = [0x64, 0x48, 0x8B, 0x04, 0x25, 0x00, 0x00, 0x00, 0x00] := by
  decide

end X86Proofs
