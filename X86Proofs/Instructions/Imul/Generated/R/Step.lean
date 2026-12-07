import X86Proofs.Step.AfterStep
import X86Proofs.Step.LegacyStep
import X86Proofs.Step.PrefixScan
import X86Proofs.Instructions.Imul.Generated.R.Decode
import X86Proofs.Instructions.Imul.Generated.R.Form

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem imul_r64_step [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s) (rex modrm : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 5)
    (hcode : BytesAt s s.RIP [rex, 0xF7, modrm]) (hlow : s.RIP.toNat + 3 ≤ memoryLimit σ) :
    let src : Operand 64 := .reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
    X86.Machine.step s translation events = some (.next (afterStep s 3 fun t =>
      let r := imulWideSpec (fun i => oracleBit (oracleSkip t.oracle i))
            ((Operand.reg 0 : Operand 64).read t) (src.read t)
      writePairOutputs t 0 2 r.1 r.2.1 r.2.2 4 (BitVec.add s.RIP 3#64))) := by
  have hdecode := decodeLegacy0_run_of_rex_F7_imul s h rex modrm hmod hreg hcode hlow
  have hmode : In64BitMode (afterFetches (beforeFetch s) 4) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  rw [imul_r_form _ _ _ _ hmode 64 (by decide)
    (hrex.operand_size s.DS) rfl] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_rex_legacy0 s _ h rex 0xF7 [modrm] hrex.rexPrefix
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow hdecode (hmode.of_cs_lma_eq rfl rfl)

theorem imul_r64_ready [Bindings] [MemoryModel σ] {s : X86.State σ} (h : ReadyToStep s) (rex modrm : UInt8) :
    let src : Operand 64 := .reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
    ReadyToStep (afterStep s 3 fun t =>
      let r := imulWideSpec (fun i => oracleBit (oracleSkip t.oracle i))
            ((Operand.reg 0 : Operand 64).read t) (src.read t)
      writePairOutputs t 0 2 r.1 r.2.1 r.2.2 4 (BitVec.add s.RIP 3#64)) :=
  ReadyToStep.afterStep_writePairOutputs h 3 _ _ _ _ _ 4 _

theorem imul_r32_step [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 5)
    (hcode : BytesAt s s.RIP [0xF7, modrm]) (hlow : s.RIP.toNat + 2 ≤ memoryLimit σ) :
    let src : Operand 32 := .reg (gprNumber 0 0 (modrmRm modrm))
    X86.Machine.step s translation events = some (.next (afterStep s 2 fun t =>
      let r := imulWideSpec (fun i => oracleBit (oracleSkip t.oracle i))
            ((Operand.reg 0 : Operand 32).read t) (src.read t)
      writePairOutputs t 0 2 r.1 r.2.1 r.2.2 4 (BitVec.add s.RIP 2#64))) := by
  have hdecode := decodeLegacy0_run_of_F7_imul s h modrm hmod hreg hcode hlow
  have hmode : In64BitMode (afterFetches (beforeFetch s) 3) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  rw [imul_r_form _ _ _ _ hmode 32 (by decide)
    (legacyContext_operand_size s.DS) rfl] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_none_legacy0 s _ h 0xF7 [modrm]
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow hdecode (hmode.of_cs_lma_eq rfl rfl)

theorem imul_r32_ready [Bindings] [MemoryModel σ] {s : X86.State σ} (h : ReadyToStep s) (modrm : UInt8) :
    let src : Operand 32 := .reg (gprNumber 0 0 (modrmRm modrm))
    ReadyToStep (afterStep s 2 fun t =>
      let r := imulWideSpec (fun i => oracleBit (oracleSkip t.oracle i))
            ((Operand.reg 0 : Operand 32).read t) (src.read t)
      writePairOutputs t 0 2 r.1 r.2.1 r.2.2 4 (BitVec.add s.RIP 2#64)) :=
  ReadyToStep.afterStep_writePairOutputs h 2 _ _ _ _ _ 4 _

theorem imul_r32_rex_step [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s) (rex modrm : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 5)
    (hcode : BytesAt s s.RIP [rex, 0xF7, modrm]) (hlow : s.RIP.toNat + 3 ≤ memoryLimit σ) :
    let src : Operand 32 := .reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
    X86.Machine.step s translation events = some (.next (afterStep s 3 fun t =>
      let r := imulWideSpec (fun i => oracleBit (oracleSkip t.oracle i))
            ((Operand.reg 0 : Operand 32).read t) (src.read t)
      writePairOutputs t 0 2 r.1 r.2.1 r.2.2 4 (BitVec.add s.RIP 3#64))) := by
  have hdecode := decodeLegacy0_run_of_rex_F7_imul s h rex modrm hmod hreg hcode hlow
  have hmode : In64BitMode (afterFetches (beforeFetch s) 4) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  rw [imul_r_form _ _ _ _ hmode 32 (by decide)
    (hrex.operand_size s.DS) rfl] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_rex_legacy0 s _ h rex 0xF7 [modrm] hrex.rexPrefix
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow hdecode (hmode.of_cs_lma_eq rfl rfl)

theorem imul_r32_rex_ready [Bindings] [MemoryModel σ] {s : X86.State σ} (h : ReadyToStep s) (rex modrm : UInt8) :
    let src : Operand 32 := .reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
    ReadyToStep (afterStep s 3 fun t =>
      let r := imulWideSpec (fun i => oracleBit (oracleSkip t.oracle i))
            ((Operand.reg 0 : Operand 32).read t) (src.read t)
      writePairOutputs t 0 2 r.1 r.2.1 r.2.2 4 (BitVec.add s.RIP 3#64)) :=
  ReadyToStep.afterStep_writePairOutputs h 3 _ _ _ _ _ 4 _

theorem imul_r16_step [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 5)
    (hcode : BytesAt s s.RIP [0x66, 0xF7, modrm]) (hlow : s.RIP.toNat + 3 ≤ memoryLimit σ) :
    let src : Operand 16 := .reg (gprNumber 0 0 (modrmRm modrm))
    X86.Machine.step s translation events = some (.next (afterStep s 3 fun t =>
      let r := imulWideSpec (fun i => oracleBit (oracleSkip t.oracle i))
            ((Operand.reg 0 : Operand 16).read t) (src.read t)
      writePairOutputs t 0 2 r.1 r.2.1 r.2.2 4 (BitVec.add s.RIP 3#64))) := by
  have hdecode := decodeLegacy0_run_of_66_F7_imul s h modrm hmod hreg hcode hlow
  have hmode : In64BitMode (afterFetches (beforeFetch s) 4) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  rw [imul_r16_form _ _ _ _ hmode
    (oszContext_operand_size s.DS) rfl] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_66_legacy0 s _ h 0xF7 [modrm]
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow hdecode (hmode.of_cs_lma_eq rfl rfl)

theorem imul_r16_ready [Bindings] [MemoryModel σ] {s : X86.State σ} (h : ReadyToStep s) (modrm : UInt8) :
    let src : Operand 16 := .reg (gprNumber 0 0 (modrmRm modrm))
    ReadyToStep (afterStep s 3 fun t =>
      let r := imulWideSpec (fun i => oracleBit (oracleSkip t.oracle i))
            ((Operand.reg 0 : Operand 16).read t) (src.read t)
      writePairOutputs t 0 2 r.1 r.2.1 r.2.2 4 (BitVec.add s.RIP 3#64)) :=
  ReadyToStep.afterStep_writePairOutputs h 3 _ _ _ _ _ 4 _

theorem imul_r16_rex_step [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s) (rex modrm : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 5)
    (hcode : BytesAt s s.RIP [0x66, rex, 0xF7, modrm]) (hlow : s.RIP.toNat + 4 ≤ memoryLimit σ) :
    let src : Operand 16 := .reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
    X86.Machine.step s translation events = some (.next (afterStep s 4 fun t =>
      let r := imulWideSpec (fun i => oracleBit (oracleSkip t.oracle i))
            ((Operand.reg 0 : Operand 16).read t) (src.read t)
      writePairOutputs t 0 2 r.1 r.2.1 r.2.2 4 (BitVec.add s.RIP 4#64))) := by
  have hdecode := decodeLegacy0_run_of_66_rex_F7_imul s h rex modrm hmod hreg hcode hlow
  have hmode : In64BitMode (afterFetches (beforeFetch s) 5) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  rw [imul_r16_form _ _ _ _ hmode
    (hrex.operand_size_osz s.DS) rfl] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_66_rex_legacy0 s _ h rex 0xF7 [modrm] hrex.rexPrefix
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow hdecode (hmode.of_cs_lma_eq rfl rfl)

theorem imul_r16_rex_ready [Bindings] [MemoryModel σ] {s : X86.State σ} (h : ReadyToStep s) (rex modrm : UInt8) :
    let src : Operand 16 := .reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
    ReadyToStep (afterStep s 4 fun t =>
      let r := imulWideSpec (fun i => oracleBit (oracleSkip t.oracle i))
            ((Operand.reg 0 : Operand 16).read t) (src.read t)
      writePairOutputs t 0 2 r.1 r.2.1 r.2.2 4 (BitVec.add s.RIP 4#64)) :=
  ReadyToStep.afterStep_writePairOutputs h 4 _ _ _ _ _ 4 _

end X86Proofs
