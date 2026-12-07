import X86Proofs.Step.AfterStep
import X86Proofs.Instructions.And.Generated.M8Imm8Lock.Decode
import X86Proofs.Instructions.And.Generated.M8Imm8Lock.Form

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers


variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem and_lock_m8_imm8_step [Bindings] [MemoryModel σ] [DataModel σ] (s : X86.State σ)
    (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 7)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = true)
    (am : AddrMode) (hv : am.Valid) (hctx : SegAddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am)
    (imm : UInt8)
    (hcode : BytesAt s s.RIP (pre ++ 0x80 :: am.modrm 4 :: (am.tail ++ [imm])))
    (hlow : s.RIP.toNat + (pre.length + 3 + am.tail.length) ≤ memoryLimit σ)
    (hw : DataWritable s (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt s (pre.length + 3 + am.tail.length))) 1)
    (hrmw : DataModel.Accessible .Memory_Read_Modify_Write s.external (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt s (pre.length + 3 + am.tail.length))) 1)
    (hlk : LockReady s (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt s (pre.length + 3 + am.tail.length))) 1) :
    let addr := segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt s (pre.length + 3 + am.tail.length))
    X86.Machine.step s translation events = some (.next (afterStep s (pre.length + 3 + am.tail.length) fun t =>
      writeRmwOutputs t addr (andSpec (oracleBit (dataAccess t "load").oracle)
          ((Operand.mem addr : Operand 8).read t) (imm.toBitVec.signExtend 8)) 1
        (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length))))) := by
  intro addr
  have hlen' : (pre ++ 0x80 :: am.modrm 4 :: (am.tail ++ [imm])).length =
      pre.length + 3 + am.tail.length := by simp; omega
  have hlow' : s.RIP.toNat + (pre ++ 0x80 :: am.modrm 4 :: (am.tail ++ [imm])).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have h5 := am.tail_length_le
  have hdecode := decodeLegacy0_run_of_80_r4_memory_lock s h _ pre.length (am.modrm 4)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) (AddrMode.modrmReg_modrm _ _) hcode hlow'
    (getElem?_pre_op _ _ _ _) (getElem?_pre_modrm _ _ _ _) (by omega) _ hrex2 hlock
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hea := memAlu_ea_seg_data s h pre 0x80 4 am hv [imm] _ hctx hcode hlow' (by omega)
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP
      (pre ++ 0x80 :: am.modrm 4 :: (am.tail ++ [imm])) := hcode
  have hfetch := memFetch_run_of_bytesAt (beforeFetch s) (pre.length + 3 + am.tail.length) h.fetchReady hc
    hlow' (pre.length + 2 + am.tail.length) (by rw [hlen']; omega) (by omega)
  have himm : (pre ++ 0x80 :: am.modrm 4 :: (am.tail ++ [imm]))[pre.length + 2 + am.tail.length]'
      (by rw [hlen']; omega) = imm := by
    have : (pre ++ 0x80 :: am.modrm 4 :: (am.tail ++ [imm]))[pre.length + 2 + am.tail.length]? =
        some imm := by rw [getElem?_pre_tail]; simp
    exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans this)
  rw [himm] at hfetch
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length)))
  rw [AddrMode.addr_of_gpr rfl] at hrip
  have hrip' : Handle_RIP_Relative_Address 64 am.isRip (am.offset (beforeFetch s))
      (BitVec.add (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length))) 1#64) =
        .ok (am.addrAt s (pre.length + 3 + am.tail.length)) := by
    rw [add_tail_imm, show pre.length + 2 + am.tail.length + 1 = pre.length + 3 + am.tail.length by
      omega]
    exact hrip
  rw [and_lock_m8_imm8_form _ _ _ _ _ _ _ haddr _ _ _ _ _ _ hea hfetch hrip' _
    (SegAccess.eff_ready h hctx.seg am.isStack _) (memAlu_dataReady_data h _) hw.low hrmw hw.mem
    (memAlu_lockReady hlk _),
    add_tail_imm,
    show pre.length + 2 + am.tail.length + 1 = pre.length + 3 + am.tail.length by omega] at hdecode
  have hmode : In64BitMode (afterFetches (beforeFetch s) (pre.length + 3 + am.tail.length + 1)) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_scan_legacy0 s _ h pre 0x80 _ hpre (legacyOpcode_of_check _ ⟨by decide, by decide⟩)
    (by omega) hcode hlow' hdecode (hmode.of_cs_lma_eq rfl rfl)

theorem and_lock_m8_imm8_a32_step [Bindings] [MemoryModel σ] [DataModel σ] (s : X86.State σ)
    (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 7)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 32)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = true)
    (am : AddrMode) (hv : am.Valid) (hctx : SegAddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am)
    (imm : UInt8)
    (hcode : BytesAt s s.RIP (pre ++ 0x80 :: am.modrm 4 :: (am.tail ++ [imm])))
    (hlow : s.RIP.toNat + (pre.length + 3 + am.tail.length) ≤ memoryLimit σ)
    (hw : DataWritable s (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt32 s (pre.length + 3 + am.tail.length))) 1)
    (hrmw : DataModel.Accessible .Memory_Read_Modify_Write s.external (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt32 s (pre.length + 3 + am.tail.length))) 1)
    (hlk : LockReady s (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt32 s (pre.length + 3 + am.tail.length))) 1) :
    let addr := segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt32 s (pre.length + 3 + am.tail.length))
    X86.Machine.step s translation events = some (.next (afterStep s (pre.length + 3 + am.tail.length) fun t =>
      writeRmwOutputs t addr (andSpec (oracleBit (dataAccess t "load").oracle)
          ((Operand.mem addr : Operand 8).read t) (imm.toBitVec.signExtend 8)) 1
        (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length))))) := by
  intro addr
  have hlen' : (pre ++ 0x80 :: am.modrm 4 :: (am.tail ++ [imm])).length =
      pre.length + 3 + am.tail.length := by simp; omega
  have hlow' : s.RIP.toNat + (pre ++ 0x80 :: am.modrm 4 :: (am.tail ++ [imm])).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have h5 := am.tail_length_le
  have hdecode := decodeLegacy0_run_of_80_r4_memory_lock s h _ pre.length (am.modrm 4)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) (AddrMode.modrmReg_modrm _ _) hcode hlow'
    (getElem?_pre_op _ _ _ _) (getElem?_pre_modrm _ _ _ _) (by omega) _ hrex2 hlock
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hea := memAlu_ea32_seg_data s h pre 0x80 4 am hv [imm] _ hctx hcode hlow' (by omega)
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP
      (pre ++ 0x80 :: am.modrm 4 :: (am.tail ++ [imm])) := hcode
  have hfetch := memFetch_run_of_bytesAt (beforeFetch s) (pre.length + 3 + am.tail.length) h.fetchReady hc
    hlow' (pre.length + 2 + am.tail.length) (by rw [hlen']; omega) (by omega)
  have himm : (pre ++ 0x80 :: am.modrm 4 :: (am.tail ++ [imm]))[pre.length + 2 + am.tail.length]'
      (by rw [hlen']; omega) = imm := by
    have : (pre ++ 0x80 :: am.modrm 4 :: (am.tail ++ [imm]))[pre.length + 2 + am.tail.length]? =
        some imm := by rw [getElem?_pre_tail]; simp
    exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans this)
  rw [himm] at hfetch
  have hrip := handleRIPRelativeAddress_addrMode32_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length)))
  rw [AddrMode.addr32_of_gpr rfl] at hrip
  have hrip' : Handle_RIP_Relative_Address 32 am.isRip (am.offset32 (beforeFetch s))
      (BitVec.add (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length))) 1#64) =
        .ok (am.addrAt32 s (pre.length + 3 + am.tail.length)) := by
    rw [add_tail_imm, show pre.length + 2 + am.tail.length + 1 = pre.length + 3 + am.tail.length by
      omega]
    exact hrip
  rw [and_lock_m8_imm8_form _ _ _ _ _ _ _ haddr _ _ _ _ _ _ hea hfetch hrip' _
    (SegAccess.eff_ready h hctx.seg am.isStack _) (memAlu_dataReady_data h _) hw.low hrmw hw.mem
    (memAlu_lockReady hlk _),
    add_tail_imm,
    show pre.length + 2 + am.tail.length + 1 = pre.length + 3 + am.tail.length by omega] at hdecode
  have hmode : In64BitMode (afterFetches (beforeFetch s) (pre.length + 3 + am.tail.length + 1)) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_scan_legacy0 s _ h pre 0x80 _ hpre (legacyOpcode_of_check _ ⟨by decide, by decide⟩)
    (by omega) hcode hlow' hdecode (hmode.of_cs_lma_eq rfl rfl)

end X86Proofs
