import X86Proofs.Step.Address
import X86Proofs.Core.Operand
import X86Proofs.Program.ReadWrite.WriteResult
import X86Proofs.Program.ReadWrite.Store
import X86Proofs.Instructions.Mov.Operation

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem mov_rax_m_form [Bindings] [MemoryModel σ] [DataModel σ] {asz : Int}
    (s t : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context)
    (n : Nat) (hn : n = 64 ∨ n = 32 ∨ n = 16) (hsize : ctx.operand_size = n)
    (haddr : ctx.address_size = asz)
    (hlock : ctx.lock_prefix_present = false) (seg : Segment) (moffs next : BitVec 64)
    (hoff : (Direct_Memory_Offset asz ctx ip).run s = (.ok (seg, moffs, next), t))
    (hrip : Handle_RIP_Relative_Address asz false moffs next = .ok moffs)
    (lin : BitVec 64) (hseg : SegAccess seg moffs lin)
    (ht : DataModel.DataReady t) (hlow : lin.toNat + n / 8 ≤ memoryLimit σ)
    (hmem : DataModel.Accessible .Memory_Read t.external lin (n / 8)) :
    (X86.Instructions.MOV_OrAX_MEMv ip ctx).run s =
      (.ok (), writeResult (dataAccess t "load") (.reg 0 : Operand n)
        (movSpec ((Operand.mem lin : Operand n).read t)) next) := by
  rcases hn with rfl | rfl | rfl
  · have hcontext :
        {ctx with
          operand_size := 64, address_size := asz,
          lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    have hread := logicalMemRead_run_seg t ht seg moffs lin hseg 64 (by decide) .Memory_Read
      (.inl rfl) hlow hmem
    unfold X86.Instructions.MOV_OrAX_MEMv
    refine (specM_bind_run _ _ hoff).trans ?_
    simp only [hrip]
    simp only [writeResult]
    spec_run [
      Logical_Mem_Read => hread,
      Write_RAX => writeRAX_run_of_nat _ 64 (by decide) _]
  · have hcontext :
        {ctx with
          operand_size := 32, address_size := asz,
          lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    have hread := logicalMemRead_run_seg t ht seg moffs lin hseg 32 (by decide) .Memory_Read
      (.inl rfl) hlow hmem
    unfold X86.Instructions.MOV_OrAX_MEMv
    refine (specM_bind_run _ _ hoff).trans ?_
    simp only [hrip]
    simp only [writeResult]
    spec_run [
      Logical_Mem_Read => hread,
      Write_RAX => writeRAX_run_of_nat _ 32 (by decide) _]
  · have hcontext :
        {ctx with
          operand_size := 16, address_size := asz,
          lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    have hread := logicalMemRead_run_seg t ht seg moffs lin hseg 16 (by decide) .Memory_Read
      (.inl rfl) hlow hmem
    unfold X86.Instructions.MOV_OrAX_MEMv
    refine (specM_bind_run _ _ hoff).trans ?_
    simp only [hrip]
    simp only [writeResult]
    spec_run [
      Logical_Mem_Read => hread,
      Write_RAX => writeRAX_run_of_nat _ 16 (by decide) _]

theorem mov_al_m8_form [Bindings] [MemoryModel σ] [DataModel σ] {asz : Int}
    (s t : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context)
    (haddr : ctx.address_size = asz) (hrex2 : ctx.rex2_prefix_present = false)
    (hlock : ctx.lock_prefix_present = false) (seg : Segment) (moffs next : BitVec 64)
    (hoff : (Direct_Memory_Offset asz ctx ip).run s = (.ok (seg, moffs, next), t))
    (hrip : Handle_RIP_Relative_Address asz false moffs next = .ok moffs)
    (lin : BitVec 64) (hseg : SegAccess seg moffs lin)
    (ht : DataModel.DataReady t) (hlow : lin.toNat + 1 ≤ memoryLimit σ)
    (hmem : DataModel.Accessible .Memory_Read t.external lin (1)) :
    (X86.Instructions.MOV_AL_MEMb ip ctx).run s =
      (.ok (), writeResult (dataAccess t "load") (.reg 0 : Operand 8)
        (movSpec ((Operand.mem lin : Operand 8).read t)) next) := by
  have hcontext :
      {ctx with
        address_size := asz, rex2_prefix_present := false,
        lock_prefix_present := false} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  have hread := logicalMemRead_run_seg t ht seg moffs lin hseg 8 (by decide) .Memory_Read
    (.inl rfl) hlow hmem
  unfold X86.Instructions.MOV_AL_MEMb
  refine (specM_bind_run _ _ hoff).trans ?_
  simp only [hrip]
  simp only [writeResult]
  spec_run [
    Logical_Mem_Read => hread,
    AL_write => alWrite_run _ _]

end X86Proofs
