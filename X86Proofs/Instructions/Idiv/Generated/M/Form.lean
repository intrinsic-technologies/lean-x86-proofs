import X86Proofs.Step.Address
import X86Proofs.Program.ReadWrite.WritePair
import X86Proofs.Instructions.Idiv.Operation

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem idiv_m_form [Bindings] [MemoryModel σ] [DataModel σ] {asz : Int}
    (s t : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context)
    (mod : BitVec 2) (rm : BitVec 3) (n : Nat) (hn : n = 64 ∨ n = 32)
    (hsize : ctx.operand_size = n) (haddr : ctx.address_size = asz)
    (hlock : ctx.lock_prefix_present = false) (off next addr : BitVec 64) (seg : Segment)
    (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s = (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin)
    (ht : DataModel.DataReady t) (hlow : lin.toNat + n / 8 ≤ memoryLimit σ)
    (hmem : DataModel.Accessible .Memory_Read t.external lin (n / 8))
    (hdef : IdivDefined ((Operand.reg 2 : Operand n).read t ++ (Operand.reg 0 : Operand n).read t)
        ((Operand.mem lin : Operand n).read t)) :
    (X86.Instructions.IDIV_MEMv ip ctx mod rm).run s =
      let u := dataAccess t "load"
      let r := idivSpec (fun i => oracleBit (oracleSkip u.oracle i))
        ((Operand.reg 2 : Operand n).read t ++ (Operand.reg 0 : Operand n).read t)
        ((Operand.mem lin : Operand n).read t)
      (.ok (), writePairOutputs u 2 0 r.2.1 r.1 r.2.2 6 next) := by
  rcases hn with rfl | rfl
  · have hcontext :
        {ctx with operand_size := 64, address_size := asz, lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    have hread := logicalMemRead_run_seg t ht seg addr lin hseg 64 (by decide) .Memory_Read
      (.inl rfl) hlow hmem
    unfold X86.Instructions.IDIV_MEMv
    refine (specM_bind_run _ _ hea).trans ?_
    refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
    spec_run [
      Logical_Mem_Read => hread,
      X86.Instructions.Operations.IDIV => idiv_operation _ 64 (by decide) _
        (by exact hdef)]
  · have hcontext :
        {ctx with operand_size := 32, address_size := asz, lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    have hread := logicalMemRead_run_seg t ht seg addr lin hseg 32 (by decide) .Memory_Read
      (.inl rfl) hlow hmem
    unfold X86.Instructions.IDIV_MEMv
    refine (specM_bind_run _ _ hea).trans ?_
    refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
    spec_run [
      Logical_Mem_Read => hread,
      X86.Instructions.Operations.IDIV => idiv_operation _ 32 (by decide) _
        (by exact hdef)]

theorem idiv_m16_form [Bindings] [MemoryModel σ] [DataModel σ] {asz : Int}
    (s t : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context)
    (mod : BitVec 2) (rm : BitVec 3) (hsize : ctx.operand_size = 16) (haddr : ctx.address_size = asz)
    (hlock : ctx.lock_prefix_present = false) (off next addr : BitVec 64) (seg : Segment)
    (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s = (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin)
    (ht : DataModel.DataReady t) (hlow : lin.toNat + 2 ≤ memoryLimit σ)
    (hmem : DataModel.Accessible .Memory_Read t.external lin (2))
    (hdef : IdivDefined ((Operand.reg 2 : Operand 16).read t ++ (Operand.reg 0 : Operand 16).read t)
        ((Operand.mem lin : Operand 16).read t)) :
    (X86.Instructions.IDIV_MEMv ip ctx mod rm).run s =
      let u := dataAccess t "load"
      let r := idivSpec (fun i => oracleBit (oracleSkip u.oracle i))
        ((Operand.reg 2 : Operand 16).read t ++ (Operand.reg 0 : Operand 16).read t)
        ((Operand.mem lin : Operand 16).read t)
      (.ok (), writePairOutputs u 2 0 r.2.1 r.1 r.2.2 6 next) := by
  have hcontext :
      {ctx with operand_size := 16, address_size := asz, lock_prefix_present := false} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  have hread := logicalMemRead_run_seg t ht seg addr lin hseg 16 (by decide) .Memory_Read
    (.inl rfl) hlow hmem
  unfold X86.Instructions.IDIV_MEMv
  refine (specM_bind_run _ _ hea).trans ?_
  refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
  spec_run [
    Logical_Mem_Read => hread,
    X86.Instructions.Operations.IDIV => idiv_operation _ 16 (by decide) _
      (by exact hdef)]

end X86Proofs
