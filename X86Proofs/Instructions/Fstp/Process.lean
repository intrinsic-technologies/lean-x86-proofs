import X86Proofs.Instructions.X87Binary64.Effect
import X86Proofs.Program.ReadWrite.X87Mem
import X86Proofs.Instructions.Fst.Operation
import X86Proofs.Step.MemOperand
import X86Proofs.Step.PrefixScan
import X86Proofs.Step.Decode.Legacy0
import X86Proofs.Step.Decode.Legacy0OpcodeDD

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ] [Bindings] [translation : Translate_Linear_To_Physical.Semantics σ]
    [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]

theorem fstp_m64_form_data {asz : Int} (s t : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context)
    (mod : BitVec 2) (reg rm : BitVec 3) (opcode : BitVec 8)
    (haddr : ctx.address_size = asz) (hlock : ctx.lock_prefix_present = false)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s =
        (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin) (ht : DataModel.DataReady t)
    (hcr0 : Prelude.CR0.SSEEnabled t.CR0)
    (hes : fswES t.FP87_Status = 0)
    (hm : FcwMasked t.FP87_Control)
    (hfdp : Prelude.ReportsCPUFeature Bindings.processor t CPUID_FDP_EXCPTN_ONLY_Encoding false)
    (hcfg : Config.Value.Feature_FIP_Use_Linear_Address.value = false)
    (h0 : ftwTag t.FP87_Tag_Word (fswTop t.FP87_Status) ≠ 3)
    (hok : X87ToFloatOk 64 t.FP87_Control t.FP87[fprIndex (fswTop t.FP87_Status)])
    (hlow : lin.toNat + 8 ≤ memoryLimit σ)
    (hmem : DataModel.Accessible .Memory_Write t.external lin 8) :
    (X86.Instructions.FSTP_MEMm64real_ST0 ip ctx mod reg rm opcode).run s =
      (.ok (), x87MemOut opcode (X86.Runtime.concatBits (leftSize := 5) (rightSize := 3)
        (X86.Runtime.concatBits (leftSize := 2) (rightSize := 3) mod reg) rm) seg addr
          ((Operand.mem lin : Operand 64).write
          (dataAccess { t with oracle := oracleSkip t.oracle 464 } "store")
          (x87ToFloat 64 t.FP87_Control t.FP87[fprIndex (fswTop t.FP87_Status)]).1) next 3
        (t.FP87)
        (ftwSet t.FP87_Tag_Word (fswTop t.FP87_Status) 3)
        (fswSetTop
            (x87StoreStatus t.FP87_Status (oracleSkip (oracleSkip t.oracle 464) 464)
            (x87ToFloat 64 t.FP87_Control t.FP87[fprIndex (fswTop t.FP87_Status)]).2.1
            (x87ToFloat 64 t.FP87_Control t.FP87[fprIndex (fswTop t.FP87_Status)]).2.2)
            (fswTop t.FP87_Status + 1))) := by
  have hfdp' : ∀ u : X86.State σ, SameControls t u →
      Prelude.ReportsCPUFeature Bindings.processor u CPUID_FDP_EXCPTN_ONLY_Encoding false :=
    fun _ h => reportsCPUFeature_of_sameControls h hfdp
  unfold X86.Instructions.FSTP_MEMm64real_ST0
  simp only [haddr, hlock]
  refine (specM_bind_run _ _ hea).trans ?_
  refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
  have hcheck (u : X86.State σ) (hu : DataModel.DataReady u) (hext : u.external = t.external) :=
    checkLogicalAddressIsWritable_run_data u hu seg addr lin hseg 64 (by decide) hlow (hext ▸ hmem)
  have hwrite (u : X86.State σ) (hu : DataModel.DataReady u) (hext : u.external = t.external)
      (v : BitVec 64) :=
    logicalMemWrite_run_seg_align u hu seg addr lin hseg 64 (by decide) v .Normal_Alignment (AlignmentOk.normal _ _) hlow
      (by rw [hext]; exact hmem)
  rw
      [← x87CommitFsw_store t.FP87_Status (oracleSkip (oracleSkip t.oracle 464) 464), ←
      x87CommitFsw_fswSetTop]
  spec_run_until [FP87.Is_Enabled => isEnabled_run hcr0,
    FP87.Check_For_Pending_Unmasked_Floating_Point_Exceptions => checkPending_run _ hes,
    FP87.Read_STi => readSTi_run _ _ 0 rfl]
  refine (specM_bind_run _ _ (hcheck _ ?_ (by rfl))).trans ?_
  · exact DataModel.dataReady_of_fixedPart ht rfl rfl
  refine (specM_bind_run _ _ (fst_convert_operation _ _ _ (by decide) ?_ ?_ ?_)).trans ?_
  · exact h0
  · exact hm
  · simpa only [dataAccess_FP87_Control, dataAccess_FP87, add_zero3, add_zero3'] using hok
  simp only [↓reduceIte]
  refine (specM_bind_run _ _ (hwrite _ ?_ (by rfl) _)).trans ?_
  · exact DataModel.dataReady_of_fixedPart ht rfl rfl
  spec_run_until [FP87.Pop => pop_run _,
  FP87.Process_Exceptions => processExceptions_run _ _ (by exact hm),
    X86.UNSPECIFIED => unspecified1_run _]
  refine (updateInstructionInfo_mem_run _ _ _ _ _ hcfg ?_).trans ?_
  · exact hfdp' _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [Operand.write, dataAccess, add_zero3']
  rfl

omit [DataModel σ] in
private theorem decodeLegacy0_run_of_fstp_m64_data (s : X86.State σ) (h : ReadyToStep s)
    (bytes : List UInt8) (j : Nat) (modrm : UInt8)
    (hmod : modrmMod modrm ≠ 3) (hreg : modrmReg modrm = 3)
    (hcode : BytesAt s s.RIP bytes) (hlow : s.RIP.toNat + bytes.length ≤ memoryLimit σ)
    (hop : bytes[j]? = some 0xDD) (hm : bytes[j + 1]? = some modrm) (hj : j + 1 < 15)
    (ctx : Instruction_Context) (hrex2 : ctx.rex2_prefix_present = false) :
    (Decode_Legacy_0 (BitVec.add s.RIP (BitVec.ofNat 64 j)) ctx).run
        (afterFetches (beforeFetch s) (j + 1)) =
      some ((X86.Instructions.FSTP_MEMm64real_ST0 (BitVec.add s.RIP (BitVec.ofNat 64 (j + 2))) ctx
        (modrmMod modrm) (modrmReg modrm) (modrmRm modrm) 0xDD).run
          (afterFetches (beforeFetch s) (j + 3))) := by
  rw [← add_ofNat_add]
  exact decodeLegacy0_run_of_modrm_at s h bytes j 0xDD modrm hcode hlow hop hm hj
    ctx _ _ (fun a u hf hmode => decodeLegacy0_run_of_opcodeDD a u _ ctx hrex2 hf hmode)
    (fun a u hf hmode hfe => decodeLegacy0OpcodeDD_run_of_r3_memory a u _ ctx _ hmod
      hreg hmode hfe hf)

theorem fstp_m64_step_data (s : X86.State σ) (h : ReadyToStep s)
    (hcr0 : Prelude.CR0.SSEEnabled s.CR0)
    (hes : fswES s.FP87_Status = 0)
    (hm : FcwMasked s.FP87_Control)
    (hfdp : Prelude.ReportsCPUFeature Bindings.processor s CPUID_FDP_EXCPTN_ONLY_Encoding false)
    (hcfg : Config.Value.Feature_FIP_Use_Linear_Address.value = false)
    (pre : List UInt8) (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 8)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (am : AddrMode) (hv : am.Valid)
        (hctx : AddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am)
    (h0 : ftwTag s.FP87_Tag_Word (fswTop s.FP87_Status) ≠ 3)
    (hok : X87ToFloatOk 64 s.FP87_Control s.FP87[fprIndex (fswTop s.FP87_Status)])
    (hcode : BytesAt s s.RIP (pre ++ 0xDD :: am.modrm 3 :: am.tail))
    (hlow : s.RIP.toNat + (pre.length + 2 + am.tail.length) ≤ memoryLimit σ)
    (hwrite : DataWritable s
        (am.addrAt s (pre.length + 2 + am.tail.length)) 8) :
    X86.Machine.step s translation events = some (.next (fstp64After s (pre.length + 2 + am.tail.length) am)) := by
  have hlen' : (pre ++ 0xDD :: am.modrm 3 :: am.tail).length = pre.length + 2 + am.tail.length := by
    simp; omega
  have hlow' : s.RIP.toNat + (pre ++ 0xDD :: am.modrm 3 :: am.tail).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have h5 := am.tail_length_le
  have hdecode := decodeLegacy0_run_of_fstp_m64_data s h _ pre.length (am.modrm 3)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) (AddrMode.modrmReg_modrm _ _)
    hcode hlow' (getElem?_pre_op _ _ _ _) (getElem?_pre_modrm _ _ _ _) (by omega) _ hrex2
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmRm_modrm, AddrMode.modrmReg_modrm] at hdecode
  have hea := memAlu_ea_seg_data s h pre 0xDD 3 am hv [] _ hctx.toSeg (by simpa using hcode)
    (by simpa using hlow') (by omega)
  simp only [effSegment, hctx.seg, Bool.false_eq_true, ↓reduceIte] at hea
  rw [show pre.length + 3 + am.tail.length = pre.length + 2 + am.tail.length + 1 by omega] at hea
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length)))
  rw [AddrMode.addr_of_gpr rfl] at hrip
  have hmode : In64BitMode (afterFetches (beforeFetch s) (pre.length + 2 + am.tail.length + 1)) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hsegs := DataModel.modelReady_segments h.model am.isStack
  rw [fstp_m64_form_data _ _ _ _ _ _ _ _ haddr hlock _ _ _ _ _ hea hrip _
    (SegAccess.nullData _ hsegs.1 hsegs.2 _) (memAlu_dataReady_data h _) hcr0 hes hm
    (reportsCPUFeature_of_sameControls (s := s)
      (t := afterFetches (beforeFetch s) (pre.length + 2 + am.tail.length + 1))
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hfdp) hcfg h0 hok hwrite.low
          hwrite.mem] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_scan_legacy0 s _ h pre 0xDD _ hpre (legacyOpcode_of_check _ ⟨by decide, by decide⟩)
    (by omega) hcode hlow' hdecode (hmode.of_cs_lma_eq rfl rfl)

end X86Proofs
