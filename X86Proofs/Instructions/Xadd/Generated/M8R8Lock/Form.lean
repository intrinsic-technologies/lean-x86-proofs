import X86Proofs.Step.Address
import X86Proofs.Program.ReadWrite.Rmw
import X86Proofs.Instructions.Xadd.Operation

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem xadd_lock_m8_r8_form [Bindings] [MemoryModel σ] [DataModel σ] {asz : Int}
    (s t : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (reg rm : BitVec 3)
    (haddr : ctx.address_size = asz)
    (hreg : ctx.rex_prefix_present = true ∨ (gprNumber ctx.rex_r4 ctx.rex_r3 reg).toNat < 4)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin)
    (ht : DataModel.DataReady t) (hmode : In64BitMode t)
    (hlow : lin.toNat + 1 ≤ memoryLimit σ)
    (hrmw : DataModel.Accessible .Memory_Read_Modify_Write t.external lin (1))
    (hmem : DataModel.Accessible .Memory_Write t.external lin (1))
    (hlk : LockReady t lin (1)) :
    (X86.Instructions.XADD_LOCK_MEMb_GPR8 ip ctx mod reg rm).run s =
      let src : Operand 8 := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
      (.ok (), writeRmwRegOutputs t lin
        ((xaddSpec ((Operand.mem lin : Operand 8).read t) (src.read t)).1,
          (xaddSpec ((Operand.mem lin : Operand 8).read t) (src.read t)).2.2) 0 next
        (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
        (xaddSpec ((Operand.mem lin : Operand 8).read t) (src.read t)).2.1) := by
  have hcontext : {ctx with address_size := asz} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  have hread := logicalMemRead_run_seg_lock_data t ht seg addr lin hseg 8 (by decide) hlow
    hrmw hlk
  have hwrite (f : StatusFlags) (v : BitVec 8) := logicalMemWrite_run_seg_lock_data
    (writeFlagsOutputs (dataAccess t "load") f 0 next)
    (DataModel.dataReady_of_fixedPart ht (fixedPart_writeFlagsOutputs_load t _ _ _) rfl)
    seg addr lin hseg 8 (by decide) v hlow hmem
  unfold X86.Instructions.XADD_LOCK_MEMb_GPR8
  simp only [writeRmwRegOutputs, writeRmwOutputs, writeFlagsOutputs, Operand.read_reg8,
    Operand.write_reg8, oracleSkip_zero]
  refine (specM_bind_run _ _ hea).trans ?_
  spec_bind_with (readGPR8_run_of_lowByte _ _ _ (lowByte_of_rex hreg) hmode)
  refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
  spec_run [
    Logical_Mem_Read => hread,
    X86.Instructions.Operations.XADD => xadd_operation _ 8 (by decide) _ _,
    Logical_Mem_Write => hwrite _ _,
    Write_GPR8 => writeGPR8_run_of_lowByte _ _ _ (lowByte_of_rex hreg) _
      (by exact hmode.afterRmw lin _ 0 next _)]

theorem xadd_lock_m8_r8_gpr8_form [Bindings] [MemoryModel σ] [DataModel σ] {asz : Int}
    (s t : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (reg rm : BitVec 3)
    (haddr : ctx.address_size = asz)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin)
    (ht : DataModel.DataReady t) (hmode : In64BitMode t)
    (hlow : lin.toNat + 1 ≤ memoryLimit σ)
    (hrmw : DataModel.Accessible .Memory_Read_Modify_Write t.external lin 1)
    (hmem : DataModel.Accessible .Memory_Write t.external lin 1)
    (hlk : LockReady t lin 1) :
    (X86.Instructions.XADD_LOCK_MEMb_GPR8 ip ctx mod reg rm).run s =
      let src : Operand 8 := .gpr8 (gprNumber ctx.rex_r4 ctx.rex_r3 reg) (byteRex ctx)
      (.ok (), writeRmwOpOutputs t lin
        ((xaddSpec ((Operand.mem lin : Operand 8).read t) (src.read t)).1,
          (xaddSpec ((Operand.mem lin : Operand 8).read t) (src.read t)).2.2) 0 next
        src
        (xaddSpec ((Operand.mem lin : Operand 8).read t) (src.read t)).2.1) := by
  have hcontext : {ctx with address_size := asz} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  have hread := logicalMemRead_run_seg_lock_data t ht seg addr lin hseg 8 (by decide) hlow
    hrmw hlk
  have hwrite (f : StatusFlags) (v : BitVec 8) := logicalMemWrite_run_seg_lock_data
    (writeFlagsOutputs (dataAccess t "load") f 0 next)
    (DataModel.dataReady_of_fixedPart ht (fixedPart_writeFlagsOutputs_load t _ _ _) rfl)
    seg addr lin hseg 8 (by decide) v hlow hmem
  unfold X86.Instructions.XADD_LOCK_MEMb_GPR8
  simp only [writeRmwOpOutputs, writeRmwOutputs, writeFlagsOutputs, oracleSkip_zero]
  refine (specM_bind_run _ _ hea).trans ?_
  spec_bind_with (readGPR8_run_gpr8 _ _ _ hmode)
  refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
  spec_run [
    Logical_Mem_Read => hread,
    X86.Instructions.Operations.XADD => xadd_operation _ 8 (by decide) _ _,
    Logical_Mem_Write => hwrite _ _,
    Write_GPR8 => writeGPR8_run_gpr8 _ _ _ _
      (by exact hmode.afterRmw lin _ 0 next _)]

end X86Proofs
