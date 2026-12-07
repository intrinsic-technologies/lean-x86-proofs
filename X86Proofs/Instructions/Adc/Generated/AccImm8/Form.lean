import X86Proofs.Step.Fetch
import X86Proofs.Core.Operand
import X86Proofs.Instructions.Adc.Operation

namespace X86Proofs

open X86 X86.Helpers

theorem adc_al_imm8_form {σ : Type} [X86.Machine.PhysicalMemory σ]
    [X86.Helpers.Translate_Linear_To_Physical.Semantics σ] [X86.Machine.Bindings]
    (s t : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (imm : BitVec 8)
    (hlock : ctx.lock_prefix_present = false) (hfetch : (Mem_Fetch ip 8).run s = (.ok imm, t)) :
    (X86.Instructions.ADC_AL_IMMb ip ctx).run s =
      let dst : Operand 8 := .reg 0
      (.ok (), writeOutputs t dst (adcSpec (StatusFlags.ofRFLAGS t.RFLAGS).CF (dst.read s) (imm.signExtend 8)) 0
        (BitVec.add ip 1#64)) := by
  have hcontext : {ctx with lock_prefix_present := false} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  unfold X86.Instructions.ADC_AL_IMMb
  simp only [Operand.read, writeOutputs, Operand.write, oracleSkip_zero]
  spec_run [
    AL => al_run _,
    Mem_Fetch => hfetch,
    X86.Instructions.Operations.ADC => adc_operation _ 8 (by decide) _ _,
    AL_write => alWrite_run _ _]

end X86Proofs
