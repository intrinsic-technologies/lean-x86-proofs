import X86Proofs.Step.Fetch
import X86Proofs.Core.Operand
import X86Proofs.Instructions.Sbb.Operation

namespace X86Proofs

open X86 X86.Helpers

theorem sbb_r_imm32_form {σ : Type} [X86.Machine.PhysicalMemory σ]
    [X86.Helpers.Translate_Linear_To_Physical.Semantics σ] [X86.Machine.Bindings]
    (s t : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (rm : BitVec 3) (imm : BitVec 32) (hmode : In64BitMode s)
    (n : Nat) (hn : n = 64 ∨ n = 32) (hsize : ctx.operand_size = n)
    (hlock : ctx.lock_prefix_present = false) (hfetch : (Mem_Fetch ip 32).run s = (.ok imm, t)) (htmode : In64BitMode t) :
    (X86.Instructions.SBB_GPRv_IMMz ip ctx rm).run s =
      let dst : Operand n := .reg (gprNumber ctx.rex_b4 ctx.rex_b3 rm)
      (.ok (), writeOutputs t dst (sbbSpec (StatusFlags.ofRFLAGS t.RFLAGS).CF (dst.read s) (imm.signExtend n)) 0
        (BitVec.add ip 4#64)) := by
  rcases hn with rfl | rfl
  · have hcontext : {ctx with operand_size := 64, lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    unfold X86.Instructions.SBB_GPRv_IMMz
    simp only [Operand.read_reg64, writeOutputs, Operand.write_reg64, oracleSkip_zero]
    spec_run [
      Read_GPR => readGPR64_run _ _ hmode,
      Mem_Fetch => hfetch,
      X86.Instructions.Operations.SBB => sbb_operation _ 64 (by decide) _ _,
      Write_GPR => writeGPR64_run _ _ _ (htmode.of_cs_lma_eq rfl rfl)]
  · have hcontext : {ctx with operand_size := 32, lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    unfold X86.Instructions.SBB_GPRv_IMMz
    simp only [Operand.read_reg32, writeOutputs, Operand.write_reg32, oracleSkip_zero]
    spec_run [
      Read_GPR => readGPR32_run _ _ hmode,
      Mem_Fetch => hfetch,
      X86.Instructions.Operations.SBB => sbb_operation _ 32 (by decide) _ _,
      Write_GPR => writeGPR32_run _ _ _ (htmode.of_cs_lma_eq rfl rfl)]

theorem sbb_r16_imm16_form {σ : Type} [X86.Machine.PhysicalMemory σ]
    [X86.Helpers.Translate_Linear_To_Physical.Semantics σ] [X86.Machine.Bindings]
    (s t : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (rm : BitVec 3) (imm : BitVec 16) (hmode : In64BitMode s)
    (hsize : ctx.operand_size = 16)
    (hlock : ctx.lock_prefix_present = false) (hfetch : (Mem_Fetch ip 16).run s = (.ok imm, t)) (htmode : In64BitMode t) :
    (X86.Instructions.SBB_GPRv_IMMz ip ctx rm).run s =
      let dst : Operand 16 := .reg (gprNumber ctx.rex_b4 ctx.rex_b3 rm)
      (.ok (), writeOutputs t dst (sbbSpec (StatusFlags.ofRFLAGS t.RFLAGS).CF (dst.read s) (imm.signExtend 16)) 0
        (BitVec.add ip 2#64)) := by
  have hcontext : {ctx with operand_size := 16, lock_prefix_present := false} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  unfold X86.Instructions.SBB_GPRv_IMMz
  simp only [Operand.read_reg16, writeOutputs, Operand.write_reg16, oracleSkip_zero]
  spec_run [
    Read_GPR => readGPR16_run _ _ hmode,
    Mem_Fetch => hfetch,
    X86.Instructions.Operations.SBB => sbb_operation _ 16 (by decide) _ _,
    Write_GPR => writeGPR16_run _ _ _ (htmode.of_cs_lma_eq rfl rfl)]

end X86Proofs
