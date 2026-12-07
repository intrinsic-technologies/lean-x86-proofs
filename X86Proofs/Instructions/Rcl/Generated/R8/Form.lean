import X86Proofs.Core.Operand
import X86Proofs.Instructions.Rcl.Operation

namespace X86Proofs

open X86 X86.Helpers

attribute [local irreducible] X86.Instructions.Operations.RCL

theorem rcl_r8_imm8_form {σ : Type} [X86.Machine.PhysicalMemory σ]
    [X86.Helpers.Translate_Linear_To_Physical.Semantics σ] [X86.Machine.Bindings]
    (s t : X86.State σ)
    (ip : BitVec 64) (ctx : Instruction_Context) (rm : BitVec 3) (count : BitVec 8)
    (hmode : In64BitMode s) (hfetch : (Mem_Fetch ip 8).run s = (.ok count, t))
    (htmode : In64BitMode t)
    (hrm : ctx.rex_prefix_present = true ∨ (gprNumber ctx.rex_b4 ctx.rex_b3 rm).toNat < 4)
    (hlock : ctx.lock_prefix_present = false) :
    (X86.Instructions.RCL_GPR8_IMMb ip ctx rm).run s =
      let dst : Operand 8 := .reg (gprNumber ctx.rex_b4 ctx.rex_b3 rm)
      let c := shiftCount 8 count
      (.ok (), writeOutputs t dst (rclSpec (StatusFlags.ofRFLAGS t.RFLAGS)
        (oracleBit t.oracle) (StatusFlags.ofRFLAGS t.RFLAGS).CF c (dst.read s)) (rclOracleBits c)
        (BitVec.add ip 1#64)) := by
  have hcontext : {ctx with lock_prefix_present := false} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  unfold X86.Instructions.RCL_GPR8_IMMb
  simp only [Operand.read_reg8, writeOutputs, Operand.write_reg8]
  spec_run [
    Read_GPR8 => readGPR8_run_of_lowByte _ _ _ (lowByte_of_rex ‹_›) hmode,
    Mem_Fetch => hfetch,
    X86.Instructions.Operations.RCL => rcl_operation _ 8 (by decide) _ _,
    Write_GPR8 => writeGPR8_run_of_lowByte _ _ _ (lowByte_of_rex ‹_›) _
      (htmode.of_cs_lma_eq rfl rfl)]

theorem rcl_r8_imm8_gpr8_form {σ : Type} [X86.Machine.PhysicalMemory σ]
    [X86.Helpers.Translate_Linear_To_Physical.Semantics σ] [X86.Machine.Bindings]
    (s t : X86.State σ)
    (ip : BitVec 64) (ctx : Instruction_Context) (rm : BitVec 3) (count : BitVec 8)
    (hmode : In64BitMode s) (hfetch : (Mem_Fetch ip 8).run s = (.ok count, t))
    (htmode : In64BitMode t)
    (hlock : ctx.lock_prefix_present = false) :
    (X86.Instructions.RCL_GPR8_IMMb ip ctx rm).run s =
      let dst : Operand 8 := .gpr8 (gprNumber ctx.rex_b4 ctx.rex_b3 rm) (byteRex ctx)
      let c := shiftCount 8 count
      (.ok (), writeOutputs t dst (rclSpec (StatusFlags.ofRFLAGS t.RFLAGS)
        (oracleBit t.oracle) (StatusFlags.ofRFLAGS t.RFLAGS).CF c (dst.read s)) (rclOracleBits c)
        (BitVec.add ip 1#64)) := by
  have hcontext : {ctx with lock_prefix_present := false} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  unfold X86.Instructions.RCL_GPR8_IMMb
  simp only [writeOutputs]
  spec_run [
    Read_GPR8 => readGPR8_run_gpr8 _ _ _ hmode,
    Mem_Fetch => hfetch,
    X86.Instructions.Operations.RCL => rcl_operation _ 8 (by decide) _ _,
    Write_GPR8 => writeGPR8_run_gpr8 _ _ _ _ (htmode.of_cs_lma_eq rfl rfl)]

theorem rcl_r8_one_form {σ : Type} [X86.Machine.PhysicalMemory σ]
    [X86.Helpers.Translate_Linear_To_Physical.Semantics σ] [X86.Machine.Bindings]
    (s : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (rm : BitVec 3) (hmode : In64BitMode s)
    (hrm : ctx.rex_prefix_present = true ∨ (gprNumber ctx.rex_b4 ctx.rex_b3 rm).toNat < 4)
    (hlock : ctx.lock_prefix_present = false) :
    (X86.Instructions.RCL_GPR8_ONE ip ctx rm).run s =
      let dst : Operand 8 := .reg (gprNumber ctx.rex_b4 ctx.rex_b3 rm)
      (.ok (), writeOutputs s dst (rclSpec (StatusFlags.ofRFLAGS s.RFLAGS)
        (oracleBit s.oracle) (StatusFlags.ofRFLAGS s.RFLAGS).CF 1 (dst.read s)) (rclOracleBits 1) ip) := by
  have hcontext : {ctx with lock_prefix_present := false} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  unfold X86.Instructions.RCL_GPR8_ONE
  simp only [Operand.read_reg8, writeOutputs, Operand.write_reg8]
  spec_run [
    Read_GPR8 => readGPR8_run_of_lowByte _ _ _ (lowByte_of_rex ‹_›) hmode,
    X86.Instructions.Operations.RCL => rcl_operation _ 8 (by decide) _ _,
    Write_GPR8 => writeGPR8_run_of_lowByte _ _ _ (lowByte_of_rex ‹_›) _
      (hmode.of_cs_lma_eq rfl rfl)]

theorem rcl_r8_one_gpr8_form {σ : Type} [X86.Machine.PhysicalMemory σ]
    [X86.Helpers.Translate_Linear_To_Physical.Semantics σ] [X86.Machine.Bindings]
    (s : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (rm : BitVec 3) (hmode : In64BitMode s)
    (hlock : ctx.lock_prefix_present = false) :
    (X86.Instructions.RCL_GPR8_ONE ip ctx rm).run s =
      let dst : Operand 8 := .gpr8 (gprNumber ctx.rex_b4 ctx.rex_b3 rm) (byteRex ctx)
      (.ok (), writeOutputs s dst (rclSpec (StatusFlags.ofRFLAGS s.RFLAGS)
        (oracleBit s.oracle) (StatusFlags.ofRFLAGS s.RFLAGS).CF 1 (dst.read s)) (rclOracleBits 1) ip) := by
  have hcontext : {ctx with lock_prefix_present := false} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  unfold X86.Instructions.RCL_GPR8_ONE
  simp only [writeOutputs]
  spec_run [
    Read_GPR8 => readGPR8_run_gpr8 _ _ _ hmode,
    X86.Instructions.Operations.RCL => rcl_operation _ 8 (by decide) _ _,
    Write_GPR8 => writeGPR8_run_gpr8 _ _ _ _ (hmode.of_cs_lma_eq rfl rfl)]

end X86Proofs
