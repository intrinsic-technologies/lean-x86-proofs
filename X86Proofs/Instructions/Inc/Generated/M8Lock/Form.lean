import X86Proofs.Step.Address
import X86Proofs.Program.ReadWrite.Rmw
import X86Proofs.Instructions.Inc.Operation

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem inc_lock_m8_form [Bindings] [MemoryModel σ] [DataModel σ] {asz : Int}
    (s t : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context)
    (mod : BitVec 2) (rm : BitVec 3) (haddr : ctx.address_size = asz)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin)
    (ht : DataModel.DataReady t)
    (hlow : lin.toNat + 1 ≤ memoryLimit σ)
    (hrmw : DataModel.Accessible .Memory_Read_Modify_Write t.external lin (1))
    (hmem : DataModel.Accessible .Memory_Write t.external lin (1))
    (hlk : LockReady t lin (1)) :
    (X86.Instructions.INC_LOCK_MEMb ip ctx mod rm).run s =
      (.ok (), writeRmwOutputs t lin (incSpec (StatusFlags.ofRFLAGS t.RFLAGS)
          ((Operand.mem lin : Operand 8).read t)) 0
        next) := by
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
  unfold X86.Instructions.INC_LOCK_MEMb
  simp only [writeRmwOutputs, writeFlagsOutputs, oracleSkip_zero]
  refine (specM_bind_run _ _ hea).trans ?_
  refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
  spec_run [
    Logical_Mem_Read => hread,
    X86.Instructions.Operations.INC => inc_operation _ 8 (by decide) _,
    Logical_Mem_Write => hwrite _ _]

end X86Proofs
