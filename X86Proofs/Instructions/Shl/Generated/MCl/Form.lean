import X86Proofs.Step.Address
import X86Proofs.Program.ReadWrite.Rmw
import X86Proofs.Instructions.Shl.Operation

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

attribute [local irreducible] X86.Instructions.Operations.SHL

theorem shl_m_cl_form [Bindings] [MemoryModel σ] [DataModel σ] {asz : Int}
    (s t : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context)
    (mod : BitVec 2) (rm : BitVec 3) (n : Nat) (hn : n = 64 ∨ n = 32)
    (hsize : ctx.operand_size = n) (haddr : ctx.address_size = asz)
    (hlock : ctx.lock_prefix_present = false)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin) (ht : DataModel.DataReady t)
    (hlow : lin.toNat + n / 8 ≤ memoryLimit σ)
    (hrmw : DataModel.Accessible .Memory_Read_Modify_Write t.external lin (n / 8))
    (hmem : DataModel.Accessible .Memory_Write t.external lin (n / 8)) :
    (X86.Instructions.SHL_MEMv_CL_D3r4 ip ctx mod rm).run s =
      let c := shiftCount n ((Operand.reg 1 : Operand 8).read t)
      (.ok (), writeRmwOutputs t lin (shlSpec (StatusFlags.ofRFLAGS t.RFLAGS)
          (oracleBit (dataAccess t "load").oracle) (shlOracleAF (dataAccess t "load").oracle c) c
          ((Operand.mem lin : Operand n).read t))
        (shlOracleBits c)
        next) := by
  rcases hn with rfl | rfl
  · have hcontext :
        {ctx with operand_size := 64, address_size := asz, lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    have hread := logicalMemRead_run_seg t ht seg addr lin hseg 64 (by decide)
      .Memory_Read_Modify_Write (.inr rfl) hlow hrmw
    have hwrite (f : StatusFlags) (k : Nat) (v : BitVec 64) := logicalMemWrite_run_seg
      (writeFlagsOutputs (dataAccess t "load") f k next)
      (DataModel.dataReady_of_fixedPart ht (fixedPart_writeFlagsOutputs_load t _ _ _) rfl)
      seg addr lin hseg 64 (by decide) v hlow hmem
    unfold X86.Instructions.SHL_MEMv_CL_D3r4
    simp only [writeRmwOutputs, writeFlagsOutputs]
    refine (specM_bind_run _ _ hea).trans ?_
    spec_bind_with (cl_run _)
    refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
    spec_run [
      Logical_Mem_Read => hread,
      X86.Instructions.Operations.SHL => shl_operation _ 64 (by decide) _ _,
      Logical_Mem_Write => hwrite _ _ _]
  · have hcontext :
        {ctx with operand_size := 32, address_size := asz, lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    have hread := logicalMemRead_run_seg t ht seg addr lin hseg 32 (by decide)
      .Memory_Read_Modify_Write (.inr rfl) hlow hrmw
    have hwrite (f : StatusFlags) (k : Nat) (v : BitVec 32) := logicalMemWrite_run_seg
      (writeFlagsOutputs (dataAccess t "load") f k next)
      (DataModel.dataReady_of_fixedPart ht (fixedPart_writeFlagsOutputs_load t _ _ _) rfl)
      seg addr lin hseg 32 (by decide) v hlow hmem
    unfold X86.Instructions.SHL_MEMv_CL_D3r4
    simp only [writeRmwOutputs, writeFlagsOutputs]
    refine (specM_bind_run _ _ hea).trans ?_
    spec_bind_with (cl_run _)
    refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
    spec_run [
      Logical_Mem_Read => hread,
      X86.Instructions.Operations.SHL => shl_operation _ 32 (by decide) _ _,
      Logical_Mem_Write => hwrite _ _ _]

theorem shl_m16_cl_form [Bindings] [MemoryModel σ] [DataModel σ] {asz : Int}
    (s t : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context)
    (mod : BitVec 2) (rm : BitVec 3) (hsize : ctx.operand_size = 16) (haddr : ctx.address_size = asz)
    (hlock : ctx.lock_prefix_present = false)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin) (ht : DataModel.DataReady t)
    (hlow : lin.toNat + 2 ≤ memoryLimit σ)
    (hrmw : DataModel.Accessible .Memory_Read_Modify_Write t.external lin (2))
    (hmem : DataModel.Accessible .Memory_Write t.external lin (2)) :
    (X86.Instructions.SHL_MEMv_CL_D3r4 ip ctx mod rm).run s =
      let c := shiftCount 16 ((Operand.reg 1 : Operand 8).read t)
      (.ok (), writeRmwOutputs t lin (shlSpec (StatusFlags.ofRFLAGS t.RFLAGS)
          (oracleBit (dataAccess t "load").oracle) (shlOracleAF (dataAccess t "load").oracle c) c
          ((Operand.mem lin : Operand 16).read t))
        (shlOracleBits c)
        next) := by
  have hcontext :
      {ctx with operand_size := 16, address_size := asz, lock_prefix_present := false} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  have hread := logicalMemRead_run_seg t ht seg addr lin hseg 16 (by decide)
    .Memory_Read_Modify_Write (.inr rfl) hlow hrmw
  have hwrite (f : StatusFlags) (k : Nat) (v : BitVec 16) := logicalMemWrite_run_seg
    (writeFlagsOutputs (dataAccess t "load") f k next)
    (DataModel.dataReady_of_fixedPart ht (fixedPart_writeFlagsOutputs_load t _ _ _) rfl)
    seg addr lin hseg 16 (by decide) v hlow hmem
  unfold X86.Instructions.SHL_MEMv_CL_D3r4
  simp only [writeRmwOutputs, writeFlagsOutputs]
  refine (specM_bind_run _ _ hea).trans ?_
  spec_bind_with (cl_run _)
  refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
  spec_run [
    Logical_Mem_Read => hread,
    X86.Instructions.Operations.SHL => shl_operation _ 16 (by decide) _ _,
    Logical_Mem_Write => hwrite _ _ _]

end X86Proofs
