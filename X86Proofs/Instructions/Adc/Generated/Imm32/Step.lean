import X86Proofs.Step.AfterStep
import X86Proofs.Step.LegacyStep
import X86Proofs.Step.PrefixScan
import X86Proofs.Step.FetchImm
import X86Proofs.Instructions.Adc.Generated.Imm32.Decode
import X86Proofs.Instructions.Adc.Generated.Imm32.Form

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem adc_r64_imm32_step [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s)
    (rex modrm : UInt8) (imm : BitVec 32) (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 2)
    (hcode : BytesAt s s.RIP (rex :: 0x81 :: modrm :: immBytes 32 imm))
    (hlow : s.RIP.toNat + 7 ≤ memoryLimit σ) :
    let dst : Operand 64 := .reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
    X86.Machine.step s translation events = some (.next (afterStep s 7 fun t =>
      writeOutputs t dst (adcSpec (StatusFlags.ofRFLAGS t.RFLAGS).CF (dst.read t) (imm.signExtend 64)) 0
        (BitVec.add s.RIP 7#64))) := by
  have hdecode := decodeLegacy0_run_of_rex_81_r2 s h rex modrm imm hmod hreg
    hcode hlow
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP (rex :: 0x81 :: modrm :: immBytes 32 imm) := hcode
  have hlow' : s.RIP.toNat + (rex :: 0x81 :: modrm :: immBytes 32 imm).length ≤ memoryLimit σ := by
    simpa using hlow
  have himm := memFetch_run_of_bytesAt_imm (beforeFetch s) 4 h.fetchReady hc hlow' 32 (by decide) imm 3
    (immBytes_getElem?_append [rex, 0x81, modrm] imm) (by simp) (by decide)
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  rw [adc_r_imm32_form _ _ (BitVec.add s.RIP 3#64) _ _ imm (hmode 4) 64 (by decide) (hrex.operand_size s.DS) rfl himm (hmode 8),
    show BitVec.add (BitVec.add s.RIP 3#64) 4#64 = BitVec.add s.RIP 7#64 from
      BitVec.add_assoc _ _ _] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · first | exact h.ready.repeatClear | (simp only [writeOutputs, Operand.write_repeat]; exact h.ready.repeatClear)
  exact step_rex_legacy0 s _ h rex 0x81 (modrm :: immBytes 32 imm) hrex.rexPrefix
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow' hdecode ((hmode 8).of_cs_lma_eq rfl rfl)

theorem adc_r64_imm32_ready [Bindings] [MemoryModel σ] {s : X86.State σ} (h : ReadyToStep s) (rex modrm : UInt8) (imm : BitVec 32) :
    let dst : Operand 64 := .reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
    ReadyToStep (afterStep s 7 fun t =>
      writeOutputs t dst (adcSpec (StatusFlags.ofRFLAGS t.RFLAGS).CF (dst.read t) (imm.signExtend 64)) 0
        (BitVec.add s.RIP 7#64)) :=
  ReadyToStep.afterStep_writeOutputs h 7 _ _ 0 _

theorem adc_r32_imm32_step [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s)
    (modrm : UInt8) (imm : BitVec 32) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 2)
    (hcode : BytesAt s s.RIP (0x81 :: modrm :: immBytes 32 imm))
    (hlow : s.RIP.toNat + 6 ≤ memoryLimit σ) :
    let dst : Operand 32 := .reg (gprNumber 0 0 (modrmRm modrm))
    X86.Machine.step s translation events = some (.next (afterStep s 6 fun t =>
      writeOutputs t dst (adcSpec (StatusFlags.ofRFLAGS t.RFLAGS).CF (dst.read t) (imm.signExtend 32)) 0
        (BitVec.add s.RIP 6#64))) := by
  have hdecode := decodeLegacy0_run_of_81_r2 s h modrm imm hmod hreg
    hcode hlow
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP (0x81 :: modrm :: immBytes 32 imm) := hcode
  have hlow' : s.RIP.toNat + (0x81 :: modrm :: immBytes 32 imm).length ≤ memoryLimit σ := by
    simpa using hlow
  have himm := memFetch_run_of_bytesAt_imm (beforeFetch s) 3 h.fetchReady hc hlow' 32 (by decide) imm 2
    (immBytes_getElem?_append [0x81, modrm] imm) (by simp) (by decide)
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  rw [adc_r_imm32_form _ _ (BitVec.add s.RIP 2#64) _ _ imm (hmode 3) 32 (by decide) (legacyContext_operand_size s.DS) rfl himm (hmode 7),
    show BitVec.add (BitVec.add s.RIP 2#64) 4#64 = BitVec.add s.RIP 6#64 from
      BitVec.add_assoc _ _ _] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · first | exact h.ready.repeatClear | (simp only [writeOutputs, Operand.write_repeat]; exact h.ready.repeatClear)
  exact step_none_legacy0 s _ h 0x81 (modrm :: immBytes 32 imm)
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow' hdecode ((hmode 7).of_cs_lma_eq rfl rfl)

theorem adc_r32_imm32_ready [Bindings] [MemoryModel σ] {s : X86.State σ} (h : ReadyToStep s) (modrm : UInt8) (imm : BitVec 32) :
    let dst : Operand 32 := .reg (gprNumber 0 0 (modrmRm modrm))
    ReadyToStep (afterStep s 6 fun t =>
      writeOutputs t dst (adcSpec (StatusFlags.ofRFLAGS t.RFLAGS).CF (dst.read t) (imm.signExtend 32)) 0
        (BitVec.add s.RIP 6#64)) :=
  ReadyToStep.afterStep_writeOutputs h 6 _ _ 0 _

theorem adc_r32_imm32_rex_step [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s)
    (rex modrm : UInt8) (imm : BitVec 32) (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 2)
    (hcode : BytesAt s s.RIP (rex :: 0x81 :: modrm :: immBytes 32 imm))
    (hlow : s.RIP.toNat + 7 ≤ memoryLimit σ) :
    let dst : Operand 32 := .reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
    X86.Machine.step s translation events = some (.next (afterStep s 7 fun t =>
      writeOutputs t dst (adcSpec (StatusFlags.ofRFLAGS t.RFLAGS).CF (dst.read t) (imm.signExtend 32)) 0
        (BitVec.add s.RIP 7#64))) := by
  have hdecode := decodeLegacy0_run_of_rex_81_r2 s h rex modrm imm hmod hreg
    hcode hlow
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP (rex :: 0x81 :: modrm :: immBytes 32 imm) := hcode
  have hlow' : s.RIP.toNat + (rex :: 0x81 :: modrm :: immBytes 32 imm).length ≤ memoryLimit σ := by
    simpa using hlow
  have himm := memFetch_run_of_bytesAt_imm (beforeFetch s) 4 h.fetchReady hc hlow' 32 (by decide) imm 3
    (immBytes_getElem?_append [rex, 0x81, modrm] imm) (by simp) (by decide)
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  rw [adc_r_imm32_form _ _ (BitVec.add s.RIP 3#64) _ _ imm (hmode 4) 32 (by decide) (hrex.operand_size s.DS) rfl himm (hmode 8),
    show BitVec.add (BitVec.add s.RIP 3#64) 4#64 = BitVec.add s.RIP 7#64 from
      BitVec.add_assoc _ _ _] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · first | exact h.ready.repeatClear | (simp only [writeOutputs, Operand.write_repeat]; exact h.ready.repeatClear)
  exact step_rex_legacy0 s _ h rex 0x81 (modrm :: immBytes 32 imm) hrex.rexPrefix
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow' hdecode ((hmode 8).of_cs_lma_eq rfl rfl)

theorem adc_r32_imm32_rex_ready [Bindings] [MemoryModel σ] {s : X86.State σ} (h : ReadyToStep s) (rex modrm : UInt8) (imm : BitVec 32) :
    let dst : Operand 32 := .reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
    ReadyToStep (afterStep s 7 fun t =>
      writeOutputs t dst (adcSpec (StatusFlags.ofRFLAGS t.RFLAGS).CF (dst.read t) (imm.signExtend 32)) 0
        (BitVec.add s.RIP 7#64)) :=
  ReadyToStep.afterStep_writeOutputs h 7 _ _ 0 _

theorem adc_r16_imm16_step [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s)
    (modrm : UInt8) (imm : BitVec 16) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 2)
    (hcode : BytesAt s s.RIP (0x66 :: 0x81 :: modrm :: immBytes 16 imm))
    (hlow : s.RIP.toNat + 5 ≤ memoryLimit σ) :
    let dst : Operand 16 := .reg (gprNumber 0 0 (modrmRm modrm))
    X86.Machine.step s translation events = some (.next (afterStep s 5 fun t =>
      writeOutputs t dst (adcSpec (StatusFlags.ofRFLAGS t.RFLAGS).CF (dst.read t) (imm.signExtend 16)) 0
        (BitVec.add s.RIP 5#64))) := by
  have hdecode := decodeLegacy0_run_of_66_81_r2 s h modrm imm hmod hreg
    hcode hlow
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP (0x66 :: 0x81 :: modrm :: immBytes 16 imm) := hcode
  have hlow' : s.RIP.toNat + (0x66 :: 0x81 :: modrm :: immBytes 16 imm).length ≤ memoryLimit σ := by
    simpa using hlow
  have himm := memFetch_run_of_bytesAt_imm (beforeFetch s) 4 h.fetchReady hc hlow' 16 (by decide) imm 3
    (immBytes_getElem?_append [0x66, 0x81, modrm] imm) (by simp) (by decide)
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  rw [adc_r16_imm16_form _ _ (BitVec.add s.RIP 3#64) _ _ imm (hmode 4) (oszContext_operand_size s.DS) rfl himm (hmode 6),
    show BitVec.add (BitVec.add s.RIP 3#64) 2#64 = BitVec.add s.RIP 5#64 from
      BitVec.add_assoc _ _ _] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · first | exact h.ready.repeatClear | (simp only [writeOutputs, Operand.write_repeat]; exact h.ready.repeatClear)
  exact step_66_legacy0 s _ h 0x81 (modrm :: immBytes 16 imm)
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow' hdecode ((hmode 6).of_cs_lma_eq rfl rfl)

theorem adc_r16_imm16_ready [Bindings] [MemoryModel σ] {s : X86.State σ} (h : ReadyToStep s) (modrm : UInt8) (imm : BitVec 16) :
    let dst : Operand 16 := .reg (gprNumber 0 0 (modrmRm modrm))
    ReadyToStep (afterStep s 5 fun t =>
      writeOutputs t dst (adcSpec (StatusFlags.ofRFLAGS t.RFLAGS).CF (dst.read t) (imm.signExtend 16)) 0
        (BitVec.add s.RIP 5#64)) :=
  ReadyToStep.afterStep_writeOutputs h 5 _ _ 0 _

theorem adc_r16_imm16_rex_step [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s)
    (rex modrm : UInt8) (imm : BitVec 16) (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 2)
    (hcode : BytesAt s s.RIP (0x66 :: rex :: 0x81 :: modrm :: immBytes 16 imm))
    (hlow : s.RIP.toNat + 6 ≤ memoryLimit σ) :
    let dst : Operand 16 := .reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
    X86.Machine.step s translation events = some (.next (afterStep s 6 fun t =>
      writeOutputs t dst (adcSpec (StatusFlags.ofRFLAGS t.RFLAGS).CF (dst.read t) (imm.signExtend 16)) 0
        (BitVec.add s.RIP 6#64))) := by
  have hdecode := decodeLegacy0_run_of_66_rex_81_r2 s h rex modrm imm hmod hreg
    hcode hlow
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP (0x66 :: rex :: 0x81 :: modrm :: immBytes 16 imm) := hcode
  have hlow' : s.RIP.toNat + (0x66 :: rex :: 0x81 :: modrm :: immBytes 16 imm).length ≤ memoryLimit σ := by
    simpa using hlow
  have himm := memFetch_run_of_bytesAt_imm (beforeFetch s) 5 h.fetchReady hc hlow' 16 (by decide) imm 4
    (immBytes_getElem?_append [0x66, rex, 0x81, modrm] imm) (by simp) (by decide)
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  rw [adc_r16_imm16_form _ _ (BitVec.add s.RIP 4#64) _ _ imm (hmode 5) (hrex.operand_size_osz s.DS) rfl himm (hmode 7),
    show BitVec.add (BitVec.add s.RIP 4#64) 2#64 = BitVec.add s.RIP 6#64 from
      BitVec.add_assoc _ _ _] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · first | exact h.ready.repeatClear | (simp only [writeOutputs, Operand.write_repeat]; exact h.ready.repeatClear)
  exact step_66_rex_legacy0 s _ h rex 0x81 (modrm :: immBytes 16 imm) hrex.rexPrefix
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow' hdecode ((hmode 7).of_cs_lma_eq rfl rfl)

theorem adc_r16_imm16_rex_ready [Bindings] [MemoryModel σ] {s : X86.State σ} (h : ReadyToStep s) (rex modrm : UInt8) (imm : BitVec 16) :
    let dst : Operand 16 := .reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
    ReadyToStep (afterStep s 6 fun t =>
      writeOutputs t dst (adcSpec (StatusFlags.ofRFLAGS t.RFLAGS).CF (dst.read t) (imm.signExtend 16)) 0
        (BitVec.add s.RIP 6#64)) :=
  ReadyToStep.afterStep_writeOutputs h 6 _ _ 0 _

end X86Proofs
