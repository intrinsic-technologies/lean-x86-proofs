
import X86Proofs.Step.Address
import X86Proofs.Core.Operand
import X86Proofs.Instructions.Bsr.Operation

namespace X86Proofs

open X86 X86.Helpers X86.Machine X86.UserProcess

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem bsr_r_m_form [Bindings] [MemoryModel σ] [DataModel σ] {asz : Int} (s t : X86.State σ)
    (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (reg rm : BitVec 3)
    (n : Nat) (hn : n = 64 ∨ n = 32) (hsize : ctx.operand_size = n)
    (haddr : ctx.address_size = asz) (hlock : ctx.lock_prefix_present = false)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin)
    (ht : DataModel.DataReady t) (hmode : In64BitMode t)
    (hlow : lin.toNat + n / 8 ≤ memoryLimit σ)
    (hmem : DataModel.Accessible .Memory_Read t.external lin (n / 8)) :
    (X86.Instructions.BSR_GPRv_MEMv_0 ip ctx mod reg rm).run s =
      let dst : Operand 64 := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
      let x := (Operand.mem lin : Operand n).read t
      (.ok (), writeOutputs (dataAccess t "load") dst
        (bitScanDest n x (bsrSpec x).1 (dst.read t), (bsrSpec x).2)
        (if x = 0 then n else 0) next) := by
  rcases hn with rfl | rfl
  · have hcontext :
        {ctx with operand_size := 64, address_size := asz, lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    have hread := logicalMemRead_run_seg t ht seg addr lin hseg 64 (by decide) .Memory_Read
      (.inl rfl) hlow hmem
    unfold X86.Instructions.BSR_GPRv_MEMv_0
    simp only [Operand.read_reg64, writeOutputs, Operand.write_reg64]
    refine (specM_bind_run _ _ hea).trans ?_
    refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
    spec_run [
      Logical_Mem_Read => hread,
      X86.Instructions.Operations.BSR => bsr_operation _ 64 (by decide) _]
    simp only [concatBits_gprNumber, gprNumber, Int.reduceToNat]
    split_ite
    · rename_i h
      simp only [bne_iff_ne, ne_eq] at h
      simp only [h, ↓reduceIte, bitScanDest, mergeGPR_64]
      spec_run [Write_GPR => writeGPR64_run _ _ _ (hmode.of_cs_lma_eq rfl rfl)]
    · rename_i h
      simp only [Bool.not_eq_true, bne_eq_false_iff_eq] at h
      simp only [h, ↓reduceIte, bitScanDest]
      simp only [setFlags, dataAccess, Fin.getElem_fin, Vector.set_getElem_self]
      rfl
  · have hcontext :
        {ctx with operand_size := 32, address_size := asz, lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    have hread := logicalMemRead_run_seg t ht seg addr lin hseg 32 (by decide) .Memory_Read
      (.inl rfl) hlow hmem
    unfold X86.Instructions.BSR_GPRv_MEMv_0
    simp only [Operand.read_reg64, writeOutputs, Operand.write_reg64]
    refine (specM_bind_run _ _ hea).trans ?_
    refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
    spec_run [
      Logical_Mem_Read => hread,
      X86.Instructions.Operations.BSR => bsr_operation _ 32 (by decide) _]
    simp only [concatBits_gprNumber, gprNumber, Int.reduceToNat]
    split_ite
    · rename_i h
      simp only [bne_iff_ne, ne_eq] at h
      simp only [h, ↓reduceIte, bitScanDest, mergeGPR_32]
      spec_run [Write_GPR => writeGPR32_run _ _ _ (hmode.of_cs_lma_eq rfl rfl)]
    · rename_i h
      simp only [Bool.not_eq_true, bne_eq_false_iff_eq] at h
      simp only [h, ↓reduceIte, bitScanDest]
      simp only [setFlags, dataAccess, Fin.getElem_fin, Vector.set_getElem_self]
      rfl

theorem bsr_r16_m16_form [Bindings] [MemoryModel σ] [DataModel σ] {asz : Int} (s t : X86.State σ)
    (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (reg rm : BitVec 3)
    (hsize : ctx.operand_size = 16)
    (haddr : ctx.address_size = asz) (hlock : ctx.lock_prefix_present = false)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin)
    (ht : DataModel.DataReady t) (hmode : In64BitMode t)
    (hlow : lin.toNat + 2 ≤ memoryLimit σ)
    (hmem : DataModel.Accessible .Memory_Read t.external lin (2)) :
    (X86.Instructions.BSR_GPRv_MEMv_0 ip ctx mod reg rm).run s =
      let dst : Operand 64 := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
      let x := (Operand.mem lin : Operand 16).read t
      (.ok (), writeOutputs (dataAccess t "load") dst
        (bitScanDest 16 x (bsrSpec x).1 (dst.read t), (bsrSpec x).2)
        (if x = 0 then 16 else 0) next) := by
  have hcontext :
      {ctx with operand_size := 16, address_size := asz, lock_prefix_present := false} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  have hread := logicalMemRead_run_seg t ht seg addr lin hseg 16 (by decide) .Memory_Read
    (.inl rfl) hlow hmem
  unfold X86.Instructions.BSR_GPRv_MEMv_0
  simp only [Operand.read_reg64, writeOutputs, Operand.write_reg64]
  refine (specM_bind_run _ _ hea).trans ?_
  refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
  spec_run [
    Logical_Mem_Read => hread,
    X86.Instructions.Operations.BSR => bsr_operation _ 16 (by decide) _]
  simp only [concatBits_gprNumber, gprNumber, Int.reduceToNat]
  split_ite
  · rename_i h
    simp only [bne_iff_ne, ne_eq] at h
    simp only [h, ↓reduceIte, bitScanDest]
    spec_run [Write_GPR => writeGPR16_run _ _ _ (hmode.of_cs_lma_eq rfl rfl)]
  · rename_i h
    simp only [Bool.not_eq_true, bne_eq_false_iff_eq] at h
    simp only [h, ↓reduceIte, bitScanDest]
    simp only [setFlags, dataAccess, Fin.getElem_fin, Vector.set_getElem_self]
    rfl

end X86Proofs
