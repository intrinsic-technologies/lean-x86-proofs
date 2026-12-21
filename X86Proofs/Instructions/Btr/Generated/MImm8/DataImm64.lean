import X86Proofs.Instructions.Bt.DataImm64
import X86Proofs.Instructions.Btr.Generated.MImm8.Step

set_option autoImplicit false

namespace X86Proofs

open X86 X86.Machine X86.Helpers X86.UserProcess

variable {σ : Type} [PhysicalMemory σ] [translation : Translate_Linear_To_Physical.Semantics σ] [events : Handle_Vectored_Event.Semantics σ]
  [Bindings] [MemoryModel σ] [DataModel σ]

set_option maxHeartbeats 490000 in
private theorem btrImmediate64Step (s : X86.State σ) (ready : ReadyToStep s) (rex : UInt8)
    (rexWide : RexWPrefix rex.toBitVec) (am : AddrMode) (valid : am.Valid)
    (index : rexX rex.toBitVec = am.rexX) (base : rexB rex.toBitVec = am.rexB) (imm : BitVec 8)
    (code : BytesAt s s.RIP (rex :: 0x0f :: 0xba :: am.modrm 6 :: (am.tail ++ immBytes 8 imm)))
    (below : s.RIP.toNat + (5 + am.tail.length) ≤ memoryLimit σ)
    (write : DataWritable s (am.addrAt s (5 + am.tail.length)) 8)
    (read : DataModel.Accessible .Memory_Read_Modify_Write s.external (am.addrAt s (5 + am.tail.length)) 8) :
    X86.Machine.step s translation events = some (.next (afterStep s (5 + am.tail.length) fun t=>
      writeRmwOutputs t (am.addrAt s (5 + am.tail.length))
        (btrSpec (fun i=>oracleBit (oracleSkip (dataAccess t "load").oracle i))
          (StatusFlags.ofRFLAGS t.RFLAGS) ((Operand.mem (am.addrAt s (5 + am.tail.length)) : Operand 64).read t)
          (imm.signExtend 64)) 4 (BitVec.add s.RIP (BitVec.ofNat 64 (5 + am.tail.length))))) := by
  let pre : List UInt8 := [rex]
  let scan := scanContext s.DS (PrefixSegments.ofState s) pre
  have rexPrefix := rexWide.rexPrefix
  have width : scan.operand_size = 64 := by
    unfold scan pre
    rw [scanContext_rex _ _ rexPrefix]
    exact rexWide.operand_size s.DS
  have aSize : scan.address_size = 64 := by unfold scan pre; rw [scanContext_rex _ _ rexPrefix]; rfl
  have rex2 : scan.rex2_prefix_present = false := by unfold scan pre; rw [scanContext_rex _ _ rexPrefix]; rfl
  have noLock : scan.lock_prefix_present = false := by unfold scan pre; rw [scanContext_rex _ _ rexPrefix]; rfl
  have ctx : SegAddrContext scan am := by
    unfold scan pre
    rw [scanContext_rex _ _ rexPrefix]
    exact (AddrContext.rex _ _ am index base).toSeg
  have bytes : BytesAt s s.RIP (pre ++ 0x0f :: 0xba :: am.modrm 6 :: (am.tail ++ immBytes 8 imm)) := code
  have len : (pre ++ 0x0f :: 0xba :: am.modrm 6 :: (am.tail ++ immBytes 8 imm)).length = 5 + am.tail.length := by simp [pre]; omega
  have low := len.symm ▸ below
  have tailLen := am.tail_length_le
  have decode := decodeLegacy1_run_of_BA_r6_memory s ready _ (pre.length+1) (am.modrm 6)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) (AddrMode.modrmReg_modrm _ _) bytes low
    (getElem?_pre_esc_op _ _ _ _) (getElem?_pre_esc_modrm _ _ _ _) (by simp [pre]) _ rex2 noLock
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmRm_modrm, show pre.length = 1 from rfl] at decode
  have bytes' : BytesAt s s.RIP ((pre ++ [0x0f]) ++ 0xba :: am.modrm 6 :: (am.tail ++ immBytes 8 imm)) := by simpa using bytes
  have low' : s.RIP.toNat + ((pre ++ [(0x0f : UInt8)]) ++ 0xba :: am.modrm 6 :: (am.tail ++ immBytes 8 imm)).length ≤ memoryLimit σ := by
    simpa using low
  have ea := memAlu_ea_seg_data s ready (pre ++ [0x0f]) 0xba 6 am valid (immBytes 8 imm) _ ctx bytes' low' (by simp [pre]; omega)
  have fetched := memFetch_run_of_bytesAt_imm (beforeFetch s)
    ((pre ++ [(0x0f : UInt8)]).length + 3 + am.tail.length) ready.fetchReady bytes' low' 8 (by decide) imm
    ((pre ++ [(0x0f : UInt8)]).length + 2 + am.tail.length)
    (getElem?_pre_imm (pre ++ [0x0f]) 0xba (am.modrm 6) am.tail imm)
    (by simp [pre]; omega) (by simp [pre]; omega)
  simp only [show (pre ++ [(0x0f : UInt8)]).length = 2 from rfl] at ea fetched
  have next := handleRIPRelativeAddress_addrMode_run am (beforeFetch s) (BitVec.add s.RIP (BitVec.ofNat 64 (5 + am.tail.length)))
  rw [AddrMode.addr_of_gpr rfl] at next
  have finalRip : BitVec.add (BitVec.add s.RIP (BitVec.ofNat 64 (2+2+am.tail.length))) 1#64 =
      BitVec.add s.RIP (BitVec.ofNat 64 (5+am.tail.length)) := by
    change BitVec.add (BitVec.add s.RIP (BitVec.ofNat 64 (2+2+am.tail.length))) (BitVec.ofNat 64 1) = _
    rw [add_ofNat_add, show 2+2+am.tail.length+1 = 5+am.tail.length by omega]
  have next' : Handle_RIP_Relative_Address 64 am.isRip (am.offset (beforeFetch s))
      (BitVec.add (BitVec.add s.RIP (BitVec.ofNat 64 (2 + 2 + am.tail.length))) 1#64) =
        .ok (am.addrAt s (5 + am.tail.length)) := by
    rw [finalRip]
    exact next
  have linear := memAlu_segAccess_data ready ctx (am.addrAt s (5+am.tail.length))
  have plain : segAddr scan (am.addrAt s (5+am.tail.length)) = am.addrAt s (5+am.tail.length) := by
    unfold scan pre
    rw [scanContext_rex _ _ rexPrefix]
    rfl
  rw [plain] at linear
  have fixedLen : 2 + 3 + am.tail.length + 8 / 8 = 5 + am.tail.length + 1 := by omega
  rw [btr_m_imm8_form_data _ _ _ _ _ _ _ 64 (.inl rfl) width aSize _ _ _ _ _ _ ea fetched next' _
    linear (memAlu_dataReady_data ready _) write.low read write.mem, finalRip, fixedLen] at decode
  have mode : In64BitMode (afterFetches (beforeFetch s) (5 + am.tail.length + 1)) :=
    in64BitMode_of_flatCode64 ready.cpu.cs ready.cpu.efer.lma
  let begin_ := afterFetches (beforeFetch s) (5 + am.tail.length + 1)
  let address := am.addrAt s (5 + am.tail.length)
  let nextIP := BitVec.add s.RIP (BitVec.ofNat 64 (5 + am.tail.length))
  let out := btrSpec (fun i=>oracleBit (oracleSkip (dataAccess begin_ "load").oracle i)) (StatusFlags.ofRFLAGS begin_.RFLAGS)
    ((Operand.mem address : Operand 64).read begin_) (imm.signExtend 64)
  let end_ := writeRmwOutputs begin_ address out 4 nextIP
  change X86.Machine.step s translation events = some (.next (finishStep end_))
  have didDecode : (Decode_Legacy_1 (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length+1))) scan).run
      (afterFetches (beforeFetch s) (pre.length+2)) = some (.ok (), end_) := decode
  have run := step_scan_legacy1 s end_ ready pre 0xba _ (by simpa [pre] using rexPrefix.scanPrefix) ⟨by decide, by decide⟩
    (by simp [pre]) bytes low didDecode (mode.afterRmw address out.2 4 nextIP out.1)
  have clear : end_.Repeat_String_Operation = false := by
    change s.Repeat_String_Operation = false
    exact ready.ready.repeatClear
  rwa [finishDecoded_of_clear false end_ clear] at run

abbrev btrDataImm64Effect {τ : Type} [PhysicalMemory τ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    X86.State τ → Effect :=
  bitWriteEffect (fun old offset => old &&& ~~~BitVec.twoPow 64 (bitOffset offset)) p len am imm

set_option maxHeartbeats 490000 in
theorem btrDataImm64Steps (p : BitVec 64) (rex : UInt8) (wide : RexWPrefix rex.toBitVec)
    (am : AddrMode) (valid : am.Valid) (index : rexX rex.toBitVec = am.rexX) (base : rexB rex.toBitVec = am.rexB) (imm : BitVec 8) :
    let len := 5 + am.tail.length
    let bytes := codeRange p (rex :: 0x0f :: 0xba :: am.modrm 6 :: (am.tail ++ immBytes 8 imm))
    let pre := DataRmwPre (σ:=σ) p (fun s=>am.addr s (p + BitVec.ofNat 64 len)) 8
    let effect := btrDataImm64Effect p len am imm
    StepEffect pre bytes effect ∧ StepExact pre bytes effect := by
  intro len bytes pre effect
  let addr (s : X86.State σ) := am.addr s (p + BitVec.ofNat 64 len)
  let values (s : X86.State σ) (t : X86.State σ) := btrSpec (fun i=>oracleBit (oracleSkip (dataAccess t "load").oracle i))
    (StatusFlags.ofRFLAGS t.RFLAGS) ((Operand.mem (addr s) : Operand 64).read t) (imm.signExtend 64)
  let after (s : X86.State σ) := afterStep s len (fun t=>writeRmwOutputs t (addr s) (values s t) 4 (p + BitVec.ofNat 64 len))
  have run (s : X86.State σ) (ready : ReadyToStep s) (code : CodeIn bytes s) (syntax_ : s.RIP = p)
      (rw_ : DataWritable s (addr s) 8)
      (read : DataModel.Accessible .Memory_Read_Modify_Write s.external (addr s) 8) :
      X86.Machine.step s translation events = some (StepResult.next (after s)) := by
    subst p
    have tailLength := am.tail_length_le
    have low : s.RIP.toNat + (5+am.tail.length) ≤ memoryLimit σ := by
      have below := code.below (by simp) (by simp; omega)
      simp only [List.length_cons, List.length_append, immBytes_length] at below
      omega
    exact btrImmediate64Step s ready rex wide am valid index base imm code.bytesAt low rw_ read
  constructor
  · rintro s ready code ⟨pc, write, read⟩
    refine ⟨after s, run s ready code pc write read, ?_, ?_⟩
    · exact ReadyToStep.afterStep_rmw_data ready len (addr s) (values s) 4 _ write.low write.safe
    · refine ⟨afterStep_rmw_rip ready len (addr s) (values s) 4 _, ?_, ?_, AgreesExcept.afterStep_rmw s len (addr s) (values s) 4 _⟩
      · exact Operand.read_afterStep_rmw_of_accessible (n:=64) s len (by decide) (by decide) (addr s) (values s) 4 _ write.mem write.low
      · exact StatusFlagsOutcome.allows_store (btFlags_allows _ _ _ _) _
  · apply StepExact.of_step
    rintro s ready code ⟨pc, write, read⟩
    refine ⟨after s, run s ready code pc write read, ?_⟩
    dsimp only [after]
    rw [afterStep_rmw_external]
    simp [effect, btrDataImm64Effect, bitWriteEffect, applyWrites, Write.apply, addr, values, btrSpec, Operand.read, Operand.write]

end X86Proofs
