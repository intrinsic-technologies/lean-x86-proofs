
import X86Proofs.Step.Address
import X86Proofs.Program.ReadWrite.Rmw
import X86Proofs.Instructions.Bt.Operation

namespace X86Proofs

open X86 X86.Helpers X86.Machine X86.UserProcess

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem bt_m_imm8_form [Bindings] [MemoryModel σ] [DataModel σ] {asz : Int}
    (s t u : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (rm : BitVec 3)
    (n : Nat) (hn : n = 64 ∨ n = 32) (hsize : ctx.operand_size = n)
    (haddr : ctx.address_size = asz) (hlock : ctx.lock_prefix_present = false)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool} (imm : BitVec 8)
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hfetch : (Mem_Fetch next 8).run t = (.ok imm, u))
    (hrip : Handle_RIP_Relative_Address asz isRip off (BitVec.add next 1#64) = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin) (hu : DataModel.DataReady u)
    (hlow : lin.toNat + n / 8 ≤ memoryLimit σ)
    (hmem : DataModel.Accessible .Memory_Read u.external lin (n / 8)) :
    (X86.Instructions.BT_MEMv_IMMb ip ctx mod rm).run s =
      (.ok (), writeFlagsOutputs (dataAccess u "load")
        (btSpec (fun i => oracleBit (oracleSkip (dataAccess u "load").oracle i))
          (StatusFlags.ofRFLAGS u.RFLAGS) ((Operand.mem lin : Operand n).read u) (imm.signExtend n)) 4
        (BitVec.add next 1#64)) := by
  rcases hn with rfl | rfl
  · have hread := logicalMemRead_run_seg u hu seg addr lin hseg 64 (by decide) .Memory_Read
      (.inl rfl) hlow hmem
    have hcontext :
        {ctx with operand_size := 64, address_size := asz, lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    unfold X86.Instructions.BT_MEMv_IMMb
    simp only [writeFlagsOutputs]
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
      X86.Instructions.Operations.BT => bt_operation _ 64 (by decide) _ _]
  · have hread := logicalMemRead_run_seg u hu seg addr lin hseg 32 (by decide) .Memory_Read
      (.inl rfl) hlow hmem
    have hcontext :
        {ctx with operand_size := 32, address_size := asz, lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    unfold X86.Instructions.BT_MEMv_IMMb
    simp only [writeFlagsOutputs]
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
      X86.Instructions.Operations.BT => bt_operation _ 32 (by decide) _ _]

theorem bt_m16_imm8_form [Bindings] [MemoryModel σ] [DataModel σ] {asz : Int}
    (s t u : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (rm : BitVec 3)
    (hsize : ctx.operand_size = 16)
    (haddr : ctx.address_size = asz) (hlock : ctx.lock_prefix_present = false)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool} (imm : BitVec 8)
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hfetch : (Mem_Fetch next 8).run t = (.ok imm, u))
    (hrip : Handle_RIP_Relative_Address asz isRip off (BitVec.add next 1#64) = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin) (hu : DataModel.DataReady u)
    (hlow : lin.toNat + 2 ≤ memoryLimit σ)
    (hmem : DataModel.Accessible .Memory_Read u.external lin (2)) :
    (X86.Instructions.BT_MEMv_IMMb ip ctx mod rm).run s =
      (.ok (), writeFlagsOutputs (dataAccess u "load")
        (btSpec (fun i => oracleBit (oracleSkip (dataAccess u "load").oracle i))
          (StatusFlags.ofRFLAGS u.RFLAGS) ((Operand.mem lin : Operand 16).read u) (imm.signExtend 16)) 4
        (BitVec.add next 1#64)) := by
  have hread := logicalMemRead_run_seg u hu seg addr lin hseg 16 (by decide) .Memory_Read
    (.inl rfl) hlow hmem
  have hcontext :
      {ctx with operand_size := 16, address_size := asz, lock_prefix_present := false} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  unfold X86.Instructions.BT_MEMv_IMMb
  simp only [writeFlagsOutputs]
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
    X86.Instructions.Operations.BT => bt_operation _ 16 (by decide) _ _]

end X86Proofs
