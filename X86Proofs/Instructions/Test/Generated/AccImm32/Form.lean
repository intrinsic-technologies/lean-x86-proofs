import X86Proofs.Step.Fetch
import X86Proofs.Core.Operand
import X86Proofs.Instructions.Test.Operation

namespace X86Proofs

open X86 X86.Helpers

theorem test_rax_imm32_form {σ : Type} [X86.Machine.PhysicalMemory σ]
    [X86.Helpers.Translate_Linear_To_Physical.Semantics σ] [X86.Machine.Bindings]
    (s t : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (imm : BitVec 32)
    (n : Nat) (hn : n = 64 ∨ n = 32) (hsize : ctx.operand_size = n)
    (hrex2 : ctx.rex2_prefix_present = false)
    (hlock : ctx.lock_prefix_present = false) (hfetch : (Mem_Fetch ip 32).run s = (.ok imm, t)) :
    (X86.Instructions.TEST_OrAX_IMMz ip ctx).run s =
      let dst : Operand n := .reg 0
      (.ok (), writeFlagsOutputs t (testSpec (oracleBit t.oracle) (dst.read s) (imm.signExtend n)) 1
        (BitVec.add ip 4#64)) := by
  rcases hn with rfl | rfl
  · have hcontext : {ctx with operand_size := 64, lock_prefix_present := false, rex2_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    unfold X86.Instructions.TEST_OrAX_IMMz
    simp only [Operand.read, writeFlagsOutputs,
      bitSliceGet_zero (N := 64) (by decide) (by decide)]
    spec_run [
      RAX => rax_run _,
      Mem_Fetch => hfetch,
      X86.Instructions.Operations.TEST => test_operation _ 64 (by decide) _ _]
  · have hcontext : {ctx with operand_size := 32, lock_prefix_present := false, rex2_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    unfold X86.Instructions.TEST_OrAX_IMMz
    simp only [Operand.read, writeFlagsOutputs,
      bitSliceGet_zero (N := 32) (by decide) (by decide)]
    spec_run [
      RAX => rax_run _,
      Mem_Fetch => hfetch,
      X86.Instructions.Operations.TEST => test_operation _ 32 (by decide) _ _]

theorem test_ax_imm16_form {σ : Type} [X86.Machine.PhysicalMemory σ]
    [X86.Helpers.Translate_Linear_To_Physical.Semantics σ] [X86.Machine.Bindings]
    (s t : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (imm : BitVec 16)
    (hsize : ctx.operand_size = 16)
    (hrex2 : ctx.rex2_prefix_present = false)
    (hlock : ctx.lock_prefix_present = false) (hfetch : (Mem_Fetch ip 16).run s = (.ok imm, t)) :
    (X86.Instructions.TEST_OrAX_IMMz ip ctx).run s =
      let dst : Operand 16 := .reg 0
      (.ok (), writeFlagsOutputs t (testSpec (oracleBit t.oracle) (dst.read s) (imm.signExtend 16)) 1
        (BitVec.add ip 2#64)) := by
  have hcontext : {ctx with operand_size := 16, lock_prefix_present := false, rex2_prefix_present := false} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  unfold X86.Instructions.TEST_OrAX_IMMz
  simp only [Operand.read, writeFlagsOutputs,
    bitSliceGet_zero (N := 16) (by decide) (by decide)]
  spec_run [
    RAX => rax_run _,
    Mem_Fetch => hfetch,
    X86.Instructions.Operations.TEST => test_operation _ 16 (by decide) _ _]

end X86Proofs
