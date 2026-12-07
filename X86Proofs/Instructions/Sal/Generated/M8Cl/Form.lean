import X86Proofs.Step.Address
import X86Proofs.Program.ReadWrite.Rmw
import X86Proofs.Instructions.Shl.Operation

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

attribute [local irreducible] X86.Instructions.Operations.SHL

theorem sal_m8_cl_form [Bindings] [MemoryModel σ] [DataModel σ] {asz : Int}
    (s t : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context)
    (mod : BitVec 2) (rm : BitVec 3) (haddr : ctx.address_size = asz)
    (hlock : ctx.lock_prefix_present = false)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin) (ht : DataModel.DataReady t)
    (hlow : lin.toNat + 1 ≤ memoryLimit σ)
    (hrmw : DataModel.Accessible .Memory_Read_Modify_Write t.external lin (1))
    (hmem : DataModel.Accessible .Memory_Write t.external lin (1)) :
    (X86.Instructions.SHL_MEMb_CL_D2r6 ip ctx mod rm).run s =
      let c := shiftCount 8 ((Operand.reg 1 : Operand 8).read t)
      (.ok (), writeRmwOutputs t lin (shlSpec (StatusFlags.ofRFLAGS t.RFLAGS)
          (oracleBit (dataAccess t "load").oracle) (shlOracleAF (dataAccess t "load").oracle c) c
          ((Operand.mem lin : Operand 8).read t))
        (shlOracleBits c)
        next) := by
  have hcontext : {ctx with address_size := asz, lock_prefix_present := false} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  have hread := logicalMemRead_run_seg t ht seg addr lin hseg 8 (by decide)
    .Memory_Read_Modify_Write (.inr rfl) hlow hrmw
  have hwrite (f : StatusFlags) (k : Nat) (v : BitVec 8) := logicalMemWrite_run_seg
    (writeFlagsOutputs (dataAccess t "load") f k next)
    (DataModel.dataReady_of_fixedPart ht (fixedPart_writeFlagsOutputs_load t _ _ _) rfl)
    seg addr lin hseg 8 (by decide) v hlow hmem
  unfold X86.Instructions.SHL_MEMb_CL_D2r6
  simp only [writeRmwOutputs, writeFlagsOutputs]
  refine (specM_bind_run _ _ hea).trans ?_
  spec_bind_with (cl_run _)
  refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
  spec_run [
    Logical_Mem_Read => hread,
    X86.Instructions.Operations.SHL => shl_operation _ 8 (by decide) _ _,
    Logical_Mem_Write => hwrite _ _ _]

end X86Proofs
