import X86Proofs.Step.AfterStep
import X86Proofs.Step.LegacyStep
import X86Proofs.Instructions.Adc.Generated.R8Rev.Decode
import X86Proofs.Instructions.Adc.Generated.R8Rev.Form

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem adc_r8_r8_rev_step [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s) (modrm : UInt8)
    (hmod : modrmMod modrm = 3)
    (hreg8 : (modrmReg modrm).toNat < 4) (hrm8 : (modrmRm modrm).toNat < 4)
    (hcode : BytesAt s s.RIP [0x12, modrm]) (hlow : s.RIP.toNat + 2 ≤ memoryLimit σ) :
    let dst : Operand 8 := .reg (gprNumber 0 0 (modrmReg modrm))
    let src : Operand 8 := .reg (gprNumber 0 0 (modrmRm modrm))
    X86.Machine.step s translation events = some (.next (afterStep s 2 fun t =>
      writeOutputs t dst (adcSpec (StatusFlags.ofRFLAGS t.RFLAGS).CF (dst.read t) (src.read t)) 0
        (BitVec.add s.RIP 2#64))) := by
  have hdecode := decodeLegacy0_run_of_12 s h modrm hmod hcode hlow
  have hmode : In64BitMode (afterFetches (beforeFetch s) 3) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  rw [adc_r8_r8_rev_form _ _ (legacyContext s.DS) (modrmReg modrm) (modrmRm modrm) hmode
    (.inr (gprNumber_zero_lt_four hreg8)) (.inr (gprNumber_zero_lt_four hrm8)) rfl] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · first | exact h.ready.repeatClear | (simp only [writeOutputs, Operand.write_repeat]; exact h.ready.repeatClear)
  exact step_none_legacy0 s _ h 0x12 [modrm]
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow hdecode (hmode.of_cs_lma_eq rfl rfl)

theorem adc_r8_r8_rev_ready [Bindings] [MemoryModel σ] {s : X86.State σ} (h : ReadyToStep s) (modrm : UInt8) :
    let dst : Operand 8 := .reg (gprNumber 0 0 (modrmReg modrm))
    let src : Operand 8 := .reg (gprNumber 0 0 (modrmRm modrm))
    ReadyToStep (afterStep s 2 fun t =>
      writeOutputs t dst (adcSpec (StatusFlags.ofRFLAGS t.RFLAGS).CF (dst.read t) (src.read t)) 0
        (BitVec.add s.RIP 2#64)) :=
  ReadyToStep.afterStep_writeOutputs h 2 _ _ 0 _

theorem adc_r8_r8_rev_rex_step [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s) (rex modrm : UInt8)
    (hrex : RexPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (hcode : BytesAt s s.RIP [rex, 0x12, modrm]) (hlow : s.RIP.toNat + 3 ≤ memoryLimit σ) :
    let dst : Operand 8 := .reg (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
    let src : Operand 8 := .reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
    X86.Machine.step s translation events = some (.next (afterStep s 3 fun t =>
      writeOutputs t dst (adcSpec (StatusFlags.ofRFLAGS t.RFLAGS).CF (dst.read t) (src.read t)) 0
        (BitVec.add s.RIP 3#64))) := by
  have hdecode := decodeLegacy0_run_of_rex_12 s h rex modrm hmod hcode hlow
  have hmode : In64BitMode (afterFetches (beforeFetch s) 4) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  rw [adc_r8_r8_rev_form _ _ (rexContext s.DS rex.toBitVec) (modrmReg modrm) (modrmRm modrm) hmode
    (.inl rfl) (.inl rfl) rfl] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · first | exact h.ready.repeatClear | (simp only [writeOutputs, Operand.write_repeat]; exact h.ready.repeatClear)
  exact step_rex_legacy0 s _ h rex 0x12 [modrm] hrex
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow hdecode (hmode.of_cs_lma_eq rfl rfl)

theorem adc_r8_r8_rev_rex_ready [Bindings] [MemoryModel σ] {s : X86.State σ} (h : ReadyToStep s) (rex modrm : UInt8) :
    let dst : Operand 8 := .reg (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
    let src : Operand 8 := .reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
    ReadyToStep (afterStep s 3 fun t =>
      writeOutputs t dst (adcSpec (StatusFlags.ofRFLAGS t.RFLAGS).CF (dst.read t) (src.read t)) 0
        (BitVec.add s.RIP 3#64)) :=
  ReadyToStep.afterStep_writeOutputs h 3 _ _ 0 _

theorem adc_r8_r8_rev_norex_step [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hcode : BytesAt s s.RIP [0x12, modrm])
    (hlow : s.RIP.toNat + 2 ≤ memoryLimit σ) :
    let dst : Operand 8 := (Operand.byteReg (modrmReg modrm))
    let src : Operand 8 := (Operand.byteReg (modrmRm modrm))
    X86.Machine.step s translation events = some (.next (afterStep s 2 fun t =>
      writeOutputs t dst (adcSpec (StatusFlags.ofRFLAGS t.RFLAGS).CF (dst.read t) (src.read t)) 0
        (BitVec.add s.RIP 2#64))) := by
  have hdecode := decodeLegacy0_run_of_12 s h modrm hmod hcode hlow
  have hmode : In64BitMode (afterFetches (beforeFetch s) 3) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  rw [adc_r8_r8_rev_gpr8_form _ _ (legacyContext s.DS) (modrmReg modrm) (modrmRm modrm) hmode
    rfl] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · first | exact h.ready.repeatClear | (simp only [writeOutputs, Operand.write_repeat]; exact h.ready.repeatClear)
  exact step_none_legacy0 s _ h 0x12 [modrm]
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow hdecode
    (by simp only [writeOutputs_byteReg]; exact hmode.of_cs_lma_eq rfl rfl)

theorem adc_r8_r8_rev_norex_ready [Bindings] [MemoryModel σ] {s : X86.State σ} (h : ReadyToStep s) (modrm : UInt8) :
    let dst : Operand 8 := (Operand.byteReg (modrmReg modrm))
    let src : Operand 8 := (Operand.byteReg (modrmRm modrm))
    ReadyToStep (afterStep s 2 fun t =>
      writeOutputs t dst (adcSpec (StatusFlags.ofRFLAGS t.RFLAGS).CF (dst.read t) (src.read t)) 0
        (BitVec.add s.RIP 2#64)) :=
  ReadyToStep.afterStep_writeOutputs_byteReg h 2 _ _ 0 _

end X86Proofs
