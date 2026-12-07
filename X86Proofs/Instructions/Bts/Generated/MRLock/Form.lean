import X86Proofs.Step.Address
import X86Proofs.Program.ReadWrite.BitString
import X86Proofs.Instructions.Bts.Operation

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem bts_lock_m_r_form [Bindings] [MemoryModel σ] [DataModel σ] {asz : Int}
    (s t : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (reg rm : BitVec 3)
    (n : Nat) (hn : n = 64 ∨ n = 32) (hsize : ctx.operand_size = n)
    (haddr : ctx.address_size = asz)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip
      (off + bitStringOffset ((Operand.reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg) : Operand n).read t))
      next = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin)
    (ht : DataModel.DataReady t) (hmode : In64BitMode t)
    (hlow : lin.toNat + n / 8 ≤ memoryLimit σ)
    (hrmw : DataModel.Accessible .Memory_Read_Modify_Write t.external lin (n / 8))
    (hmem : DataModel.Accessible .Memory_Write t.external lin (n / 8))
    (hlk : LockReady t lin (n / 8)) :
    (X86.Instructions.BTS_LOCK_MEMv_GPRv ip ctx mod reg rm).run s =
      let src : Operand n := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
      (.ok (), writeRmwOutputs t lin
        (btsSpec (fun i => oracleBit (oracleSkip (dataAccess t "load").oracle i))
          (StatusFlags.ofRFLAGS t.RFLAGS) ((Operand.mem lin : Operand n).read t) (src.read t)) 4
        next) := by
  rcases hn with rfl | rfl
  · have hcontext : {ctx with operand_size := 64, address_size := asz} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    have hread := logicalMemRead_run_seg_lock_data t ht seg addr lin hseg 64 (by decide) hlow
      hrmw hlk
    have hwrite (f : StatusFlags) (v : BitVec 64) := logicalMemWrite_run_seg_lock_data
      (writeFlagsOutputs (dataAccess t "load") f 4 next)
      (DataModel.dataReady_of_fixedPart ht (fixedPart_writeFlagsOutputs_load t _ _ _) rfl)
      seg addr lin hseg 64 (by decide) v hlow hmem
    unfold X86.Instructions.BTS_LOCK_MEMv_GPRv
    simp only [writeRmwOutputs, writeFlagsOutputs, Operand.read_reg64]
    refine (specM_bind_run _ _ hea).trans ?_
    spec_bind_with (readGPR64_run _ _ hmode)
    refine (specM_bind_run _ _ (s := t) (by
      show (liftM (Calculate_Bit_Offset (operand_size := 64) _) :
        X86.Runtime.SpecM X86.Exception (X86.State σ) (BitVec 64)).run t = _
      rw [calculateBitOffset_eq 64 (by decide)]; rfl)).trans ?_
    refine (specM_bind_run _ _ (s := t) (value := addr) (by
      show (liftM (Handle_RIP_Relative_Address asz isRip (off + bitStringOffset
        ((Operand.reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg) : Operand 64).read t)) next) :
        X86.Runtime.SpecM X86.Exception (X86.State σ) (BitVec 64)).run t = _
      rw [hrip]; rfl)).trans ?_
    spec_run [
      Logical_Mem_Read => hread,
      X86.Instructions.Operations.BTS => bts_operation _ 64 (by decide) _ _,
      Logical_Mem_Write => hwrite _ _]
  · have hcontext : {ctx with operand_size := 32, address_size := asz} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    have hread := logicalMemRead_run_seg_lock_data t ht seg addr lin hseg 32 (by decide) hlow
      hrmw hlk
    have hwrite (f : StatusFlags) (v : BitVec 32) := logicalMemWrite_run_seg_lock_data
      (writeFlagsOutputs (dataAccess t "load") f 4 next)
      (DataModel.dataReady_of_fixedPart ht (fixedPart_writeFlagsOutputs_load t _ _ _) rfl)
      seg addr lin hseg 32 (by decide) v hlow hmem
    unfold X86.Instructions.BTS_LOCK_MEMv_GPRv
    simp only [writeRmwOutputs, writeFlagsOutputs, Operand.read_reg32]
    refine (specM_bind_run _ _ hea).trans ?_
    spec_bind_with (readGPR32_run _ _ hmode)
    refine (specM_bind_run _ _ (s := t) (by
      show (liftM (Calculate_Bit_Offset (operand_size := 32) _) :
        X86.Runtime.SpecM X86.Exception (X86.State σ) (BitVec 64)).run t = _
      rw [calculateBitOffset_eq 32 (by decide)]; rfl)).trans ?_
    refine (specM_bind_run _ _ (s := t) (value := addr) (by
      show (liftM (Handle_RIP_Relative_Address asz isRip (off + bitStringOffset
        ((Operand.reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg) : Operand 32).read t)) next) :
        X86.Runtime.SpecM X86.Exception (X86.State σ) (BitVec 64)).run t = _
      rw [hrip]; rfl)).trans ?_
    spec_run [
      Logical_Mem_Read => hread,
      X86.Instructions.Operations.BTS => bts_operation _ 32 (by decide) _ _,
      Logical_Mem_Write => hwrite _ _]

theorem bts_lock_m16_r16_form [Bindings] [MemoryModel σ] [DataModel σ] {asz : Int}
    (s t : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (reg rm : BitVec 3)
    (hsize : ctx.operand_size = 16)
    (haddr : ctx.address_size = asz)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip
      (off + bitStringOffset ((Operand.reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg) : Operand 16).read t))
      next = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin)
    (ht : DataModel.DataReady t) (hmode : In64BitMode t)
    (hlow : lin.toNat + 2 ≤ memoryLimit σ)
    (hrmw : DataModel.Accessible .Memory_Read_Modify_Write t.external lin (2))
    (hmem : DataModel.Accessible .Memory_Write t.external lin (2))
    (hlk : LockReady t lin (2)) :
    (X86.Instructions.BTS_LOCK_MEMv_GPRv ip ctx mod reg rm).run s =
      let src : Operand 16 := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
      (.ok (), writeRmwOutputs t lin
        (btsSpec (fun i => oracleBit (oracleSkip (dataAccess t "load").oracle i))
          (StatusFlags.ofRFLAGS t.RFLAGS) ((Operand.mem lin : Operand 16).read t) (src.read t)) 4
        next) := by
  have hcontext : {ctx with operand_size := 16, address_size := asz} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  have hread := logicalMemRead_run_seg_lock_data t ht seg addr lin hseg 16 (by decide) hlow
    hrmw hlk
  have hwrite (f : StatusFlags) (v : BitVec 16) := logicalMemWrite_run_seg_lock_data
    (writeFlagsOutputs (dataAccess t "load") f 4 next)
    (DataModel.dataReady_of_fixedPart ht (fixedPart_writeFlagsOutputs_load t _ _ _) rfl)
    seg addr lin hseg 16 (by decide) v hlow hmem
  unfold X86.Instructions.BTS_LOCK_MEMv_GPRv
  simp only [writeRmwOutputs, writeFlagsOutputs, Operand.read_reg16]
  refine (specM_bind_run _ _ hea).trans ?_
  spec_bind_with (readGPR16_run _ _ hmode)
  refine (specM_bind_run _ _ (s := t) (by
    show (liftM (Calculate_Bit_Offset (operand_size := 16) _) :
      X86.Runtime.SpecM X86.Exception (X86.State σ) (BitVec 64)).run t = _
    rw [calculateBitOffset_eq 16 (by decide)]; rfl)).trans ?_
  refine (specM_bind_run _ _ (s := t) (value := addr) (by
    show (liftM (Handle_RIP_Relative_Address asz isRip (off + bitStringOffset
      ((Operand.reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg) : Operand 16).read t)) next) :
      X86.Runtime.SpecM X86.Exception (X86.State σ) (BitVec 64)).run t = _
    rw [hrip]; rfl)).trans ?_
  spec_run [
    Logical_Mem_Read => hread,
    X86.Instructions.Operations.BTS => bts_operation _ 16 (by decide) _ _,
    Logical_Mem_Write => hwrite _ _]

end X86Proofs
