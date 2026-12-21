
import X86Proofs.Step.Address
import X86Proofs.Program.ReadWrite.Rmw
import X86Proofs.Instructions.Btc.Operation

namespace X86Proofs

open X86 X86.Helpers X86.Machine X86.UserProcess

theorem btc_m_imm8_form_data {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] {asz : Int} (s t u : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (rm : BitVec 3)
    (n : Nat) (hn : n = 64 ∨ n = 32 ∨ n = 16) (hsize : ctx.operand_size = n)
    (haddr : ctx.address_size = asz)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool} (imm : BitVec 8)
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hfetch : (Mem_Fetch next 8).run t = (.ok imm, u))
    (hrip : Handle_RIP_Relative_Address asz isRip off (BitVec.add next 1#64) = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin) (hu : DataModel.DataReady u)
    (hlow : lin.toNat + n / 8 ≤ memoryLimit σ)
    (hreadable : DataModel.Accessible .Memory_Read_Modify_Write u.external lin (n / 8))
    (hwritable : DataModel.Accessible .Memory_Write u.external lin (n / 8)) :
    (X86.Instructions.BTC_MEMv_IMMb ip ctx mod rm).run s =
      (.ok (), writeRmwOutputs u lin
        (btcSpec (fun i => oracleBit (oracleSkip (dataAccess u "load").oracle i))
          (StatusFlags.ofRFLAGS u.RFLAGS) ((Operand.mem lin : Operand n).read u) (imm.signExtend n)) 4
        (BitVec.add next 1#64)) := by
  rcases hn with rfl | rfl | rfl
  · have hread := logicalMemRead_run_seg u hu seg addr lin hseg 64 (by decide)
      .Memory_Read_Modify_Write
      (.inr rfl) hlow hreadable
    have hwrite (f : StatusFlags) (v : BitVec 64) := logicalMemWrite_run_seg
      (writeFlagsOutputs (dataAccess u "load") f 4 (BitVec.add next 1#64))
      (DataModel.dataReady_of_fixedPart hu (fixedPart_writeFlagsOutputs_load u f 4 (BitVec.add next 1#64)) rfl)
      seg addr lin hseg 64 (by decide) v hlow hwritable
    have hcontext :
        {ctx with operand_size := 64, address_size := asz} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    unfold X86.Instructions.BTC_MEMv_IMMb
    simp only [writeRmwOutputs, writeFlagsOutputs]
    refine (specM_bind_run _ _ hea).trans ?_
    spec_bind_with hfetch
    spec_bind_rfl
    spec_bind_rfl
    refine (specM_bind_run _ _ (s := u) (value := addr) (by
      show (liftM (Handle_RIP_Relative_Address asz isRip off (BitVec.add next 1#64)) :
        X86.Runtime.SpecM X86.Exception (X86.State σ) (BitVec 64)).run u = _
      rw [hrip]; rfl)).trans ?_
    spec_run [
      Logical_Mem_Read => hread,
      X86.Instructions.Operations.BTC => btc_operation _ 64 (by decide) _ _,
      Logical_Mem_Write => hwrite _ _]
  · have hread := logicalMemRead_run_seg u hu seg addr lin hseg 32 (by decide)
      .Memory_Read_Modify_Write
      (.inr rfl) hlow hreadable
    have hwrite (f : StatusFlags) (v : BitVec 32) := logicalMemWrite_run_seg
      (writeFlagsOutputs (dataAccess u "load") f 4 (BitVec.add next 1#64))
      (DataModel.dataReady_of_fixedPart hu (fixedPart_writeFlagsOutputs_load u f 4 (BitVec.add next 1#64)) rfl)
      seg addr lin hseg 32 (by decide) v hlow hwritable
    have hcontext :
        {ctx with operand_size := 32, address_size := asz} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    unfold X86.Instructions.BTC_MEMv_IMMb
    simp only [writeRmwOutputs, writeFlagsOutputs]
    refine (specM_bind_run _ _ hea).trans ?_
    spec_bind_with hfetch
    spec_bind_rfl
    spec_bind_rfl
    refine (specM_bind_run _ _ (s := u) (value := addr) (by
      show (liftM (Handle_RIP_Relative_Address asz isRip off (BitVec.add next 1#64)) :
        X86.Runtime.SpecM X86.Exception (X86.State σ) (BitVec 64)).run u = _
      rw [hrip]; rfl)).trans ?_
    spec_run [
      Logical_Mem_Read => hread,
      X86.Instructions.Operations.BTC => btc_operation _ 32 (by decide) _ _,
      Logical_Mem_Write => hwrite _ _]
  · have hread := logicalMemRead_run_seg u hu seg addr lin hseg 16 (by decide)
      .Memory_Read_Modify_Write
      (.inr rfl) hlow hreadable
    have hwrite (f : StatusFlags) (v : BitVec 16) := logicalMemWrite_run_seg
      (writeFlagsOutputs (dataAccess u "load") f 4 (BitVec.add next 1#64))
      (DataModel.dataReady_of_fixedPart hu (fixedPart_writeFlagsOutputs_load u f 4 (BitVec.add next 1#64)) rfl)
      seg addr lin hseg 16 (by decide) v hlow hwritable
    have hcontext :
        {ctx with operand_size := 16, address_size := asz} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    unfold X86.Instructions.BTC_MEMv_IMMb
    simp only [writeRmwOutputs, writeFlagsOutputs]
    refine (specM_bind_run _ _ hea).trans ?_
    spec_bind_with hfetch
    spec_bind_rfl
    spec_bind_rfl
    refine (specM_bind_run _ _ (s := u) (value := addr) (by
      show (liftM (Handle_RIP_Relative_Address asz isRip off (BitVec.add next 1#64)) :
        X86.Runtime.SpecM X86.Exception (X86.State σ) (BitVec 64)).run u = _
      rw [hrip]; rfl)).trans ?_
    spec_run [
      Logical_Mem_Read => hread,
      X86.Instructions.Operations.BTC => btc_operation _ 16 (by decide) _ _,
      Logical_Mem_Write => hwrite _ _]

theorem btc_m_imm8_form [Bindings] {asz : Int} (s t u : RamState) (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (rm : BitVec 3)
    (n : Nat) (hn : n = 64 ∨ n = 32) (hsize : ctx.operand_size = n)
    (haddr : ctx.address_size = asz)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool} (imm : BitVec 8)
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hfetch : (Mem_Fetch next 8).run t = (.ok imm, u))
    (hrip : Handle_RIP_Relative_Address asz isRip off (BitVec.add next 1#64) = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin) (hu : DataReady u)
    (hlow : lin.toNat + n / 8 ≤ 2^32)
    (hmem : ∀ i, i < n / 8 → (u.external[lin + BitVec.ofNat 64 i]?).isSome) :
    (X86.Instructions.BTC_MEMv_IMMb ip ctx mod rm).run s =
      (.ok (), writeRmwOutputs u lin
        (btcSpec (fun i => oracleBit (oracleSkip (dataAccess u "load").oracle i))
          (StatusFlags.ofRFLAGS u.RFLAGS) ((Operand.mem lin : Operand n).read u) (imm.signExtend n)) 4
        (BitVec.add next 1#64)) := by
  exact btc_m_imm8_form_data s t u ip ctx mod rm n
    (hn.elim Or.inl (fun h => .inr (.inl h)))
    hsize haddr off next addr seg isRip imm hea hfetch hrip lin hseg hu hlow hmem hmem

theorem btc_m16_imm8_form [Bindings] {asz : Int} (s t u : RamState) (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (rm : BitVec 3)
    (hsize : ctx.operand_size = 16)
    (haddr : ctx.address_size = asz)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool} (imm : BitVec 8)
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hfetch : (Mem_Fetch next 8).run t = (.ok imm, u))
    (hrip : Handle_RIP_Relative_Address asz isRip off (BitVec.add next 1#64) = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin) (hu : DataReady u)
    (hlow : lin.toNat + 2 ≤ 2^32)
    (hmem : ∀ i, i < 2 → (u.external[lin + BitVec.ofNat 64 i]?).isSome) :
    (X86.Instructions.BTC_MEMv_IMMb ip ctx mod rm).run s =
      (.ok (), writeRmwOutputs u lin
        (btcSpec (fun i => oracleBit (oracleSkip (dataAccess u "load").oracle i))
          (StatusFlags.ofRFLAGS u.RFLAGS) ((Operand.mem lin : Operand 16).read u) (imm.signExtend 16)) 4
        (BitVec.add next 1#64)) := by
  exact btc_m_imm8_form_data s t u ip ctx mod rm 16
    (.inr (.inr rfl))
    hsize haddr off next addr seg isRip imm hea hfetch hrip lin hseg hu hlow hmem hmem

end X86Proofs
