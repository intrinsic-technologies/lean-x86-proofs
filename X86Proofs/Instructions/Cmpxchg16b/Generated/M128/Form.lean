import X86Proofs.Step.Address
import X86Proofs.Program.ReadWrite.Rmw
import X86Proofs.Instructions.Cmpxchg16b.Operation

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem cmpxchg16b_m128_form [Bindings] [MemoryModel σ] [DataModel σ] {asz : Int}
    (s t : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (rm : BitVec 3)
    (haddr : ctx.address_size = asz) (hw : ctx.rex_w = 1)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin) (ht : DataModel.DataReady t)
    (hlow : lin.toNat + 16 ≤ memoryLimit σ)
    (hrmw : DataModel.Accessible .Memory_Read_Modify_Write t.external lin 16)
    (hmem : DataModel.Accessible .Memory_Write t.external lin 16)
    (halign : lin.toNat % 16 = 0) :
    (X86.Instructions.CMPXCHG16B_MEMdq ip ctx mod rm).run s =
      let x := (Operand.mem lin : Operand 128).read t
      let acc := (Operand.reg 2 : Operand 64).read t ++ (Operand.reg 0 : Operand 64).read t
      let rep := (Operand.reg 1 : Operand 64).read t ++ (Operand.reg 3 : Operand 64).read t
      let out := cmpxchg16bSpec (StatusFlags.ofRFLAGS t.RFLAGS) acc rep x
      (.ok (), if acc = x then writeRmwOutputs t lin out 0 next
        else
          writeRmwRegPairOutputs t lin out 0 next 2 (x.extractLsb' 64 64) 0 (x.setWidth 64)) := by
  have hcontext : {ctx with address_size := asz, rex_w := 1} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  have hal : AlignmentOk .Explicitly_Aligned lin (128 / 8) := fun _ => halign
  have hread := logicalMemRead_run_seg_align t ht seg addr lin hseg 128 (by decide)
    .Memory_Read_Modify_Write (.inr rfl) _ hal hlow hrmw
  have hwrite (u : X86.State σ) (hu : DataModel.DataReady u) (he : u.external = t.external)
      (v : BitVec 128) :=
    logicalMemWrite_run_seg_align u hu seg addr lin hseg 128 (by decide) v _ hal hlow
      (by rw [he]; exact hmem)
  have hd (u : X86.State σ) (hfix : fixedPart u = fixedPart t) (he : u.external = t.external) :
      DataModel.DataReady u :=
    DataModel.dataReady_of_fixedPart ht hfix he
  unfold X86.Instructions.CMPXCHG16B_MEMdq
  refine (specM_bind_run _ _ hea).trans ?_
  refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
  simp only [Operand.read_reg64]
  by_cases hc :
      t.GPR[gprIndex 2] ++ t.GPR[gprIndex 0] = (Operand.mem lin : Operand 128).read t
  · simp only [cmpxchg16bSpec, hc, ↓reduceIte, decide_true, writeRmwOutputs, writeFlagsOutputs,
      oracleSkip_zero]
    spec_run [
      Logical_Mem_Read => hread,
      X86.Instructions.Operations.CMPXCHG16B => cmpxchg16b_operation_eq _ _ (by exact hc),
      Logical_Mem_Write => hwrite _
        (by exact hd _ (by simp only [fixedPart, setFlags, dataAccess, beforeFetch,
          resetStepFields, clearStatusFlags_store]) rfl) (by rfl) _]
  · simp only [cmpxchg16bSpec, hc, ↓reduceIte, decide_false, writeRmwRegPairOutputs,
      writeRmwOutputs, writeFlagsOutputs, oracleSkip_zero, Operand.write_reg64]
    spec_run [
      Logical_Mem_Read => hread,
      X86.Instructions.Operations.CMPXCHG16B => cmpxchg16b_operation_ne _ _ (by exact hc),
      Logical_Mem_Write => hwrite _
        (by exact hd _ (by simp only [fixedPart, setFlags, dataAccess, beforeFetch,
          resetStepFields, clearStatusFlags_store]) rfl) (by rfl) _]

end X86Proofs
