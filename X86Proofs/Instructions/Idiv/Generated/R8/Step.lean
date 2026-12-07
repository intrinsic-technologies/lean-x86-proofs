import X86Proofs.Step.AfterStep
import X86Proofs.Step.LegacyStep
import X86Proofs.Instructions.Idiv.Generated.R8.Decode
import X86Proofs.Instructions.Idiv.Generated.R8.Form

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem idiv_r8_step [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 7)
    (hrm8 : (modrmRm modrm).toNat < 4)
    (hcode : BytesAt s s.RIP [0xF6, modrm]) (hlow : s.RIP.toNat + 2 ≤ memoryLimit σ)
    (hdef : IdivDefined ((Operand.reg 0 : Operand 16).read s) ((Operand.reg (gprNumber 0 0 (modrmRm modrm)) : Operand 8).read s)) :
    let src : Operand 8 := .reg (gprNumber 0 0 (modrmRm modrm))
    X86.Machine.step s translation events = some (.next (afterStep s 2 fun t =>
      let r := idivSpec (fun i => oracleBit (oracleSkip t.oracle i))
            ((Operand.reg 0 : Operand 16).read t) (src.read t)
      writeOutputs t (.reg 0 : Operand 16) (r.2.1 ++ r.1, r.2.2) 6 (BitVec.add s.RIP 2#64))) := by
  have hdecode := decodeLegacy0_run_of_F6_idiv s h modrm hmod hreg hcode hlow
  have hmode : In64BitMode (afterFetches (beforeFetch s) 3) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hdef' : IdivDefined
      ((Operand.reg 0 : Operand 16).read (afterFetches (beforeFetch s) 3))
      ((Operand.reg (gprNumber (legacyContext s.DS).rex_b4 (legacyContext s.DS).rex_b3
        (modrmRm modrm)) : Operand 8).read (afterFetches (beforeFetch s) 3)) := by
    simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    exact hdef
  rw [idiv_r8_form _ _ (legacyContext s.DS) (modrmRm modrm) hmode
    (.inr (gprNumber_zero_lt_four hrm8)) rfl hdef'] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_none_legacy0 s _ h 0xF6 [modrm]
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow hdecode (hmode.of_cs_lma_eq rfl rfl)

theorem idiv_r8_ready [Bindings] [MemoryModel σ] {s : X86.State σ} (h : ReadyToStep s) (modrm : UInt8) :
    let src : Operand 8 := .reg (gprNumber 0 0 (modrmRm modrm))
    ReadyToStep (afterStep s 2 fun t =>
      let r := idivSpec (fun i => oracleBit (oracleSkip t.oracle i))
            ((Operand.reg 0 : Operand 16).read t) (src.read t)
      writeOutputs t (.reg 0 : Operand 16) (r.2.1 ++ r.1, r.2.2) 6 (BitVec.add s.RIP 2#64)) :=
  ReadyToStep.afterStep_writeOutputs h 2 _ _ 6 _

theorem idiv_r8_rex_step [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s) (rex modrm : UInt8)
    (hrex : RexPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 7)
    (hcode : BytesAt s s.RIP [rex, 0xF6, modrm]) (hlow : s.RIP.toNat + 3 ≤ memoryLimit σ)
    (hdef : IdivDefined ((Operand.reg 0 : Operand 16).read s) ((Operand.reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) : Operand 8).read s)) :
    let src : Operand 8 := .reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
    X86.Machine.step s translation events = some (.next (afterStep s 3 fun t =>
      let r := idivSpec (fun i => oracleBit (oracleSkip t.oracle i))
            ((Operand.reg 0 : Operand 16).read t) (src.read t)
      writeOutputs t (.reg 0 : Operand 16) (r.2.1 ++ r.1, r.2.2) 6 (BitVec.add s.RIP 3#64))) := by
  have hdecode := decodeLegacy0_run_of_rex_F6_idiv s h rex modrm hmod hreg hcode hlow
  have hmode : In64BitMode (afterFetches (beforeFetch s) 4) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hdef' : IdivDefined
      ((Operand.reg 0 : Operand 16).read (afterFetches (beforeFetch s) 4))
      ((Operand.reg (gprNumber (rexContext s.DS rex.toBitVec).rex_b4 (rexContext s.DS rex.toBitVec).rex_b3
        (modrmRm modrm)) : Operand 8).read (afterFetches (beforeFetch s) 4)) := by
    simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    exact hdef
  rw [idiv_r8_form _ _ (rexContext s.DS rex.toBitVec) (modrmRm modrm) hmode
    (.inl rfl) rfl hdef'] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_rex_legacy0 s _ h rex 0xF6 [modrm] hrex
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow hdecode (hmode.of_cs_lma_eq rfl rfl)

theorem idiv_r8_rex_ready [Bindings] [MemoryModel σ] {s : X86.State σ} (h : ReadyToStep s) (rex modrm : UInt8) :
    let src : Operand 8 := .reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
    ReadyToStep (afterStep s 3 fun t =>
      let r := idivSpec (fun i => oracleBit (oracleSkip t.oracle i))
            ((Operand.reg 0 : Operand 16).read t) (src.read t)
      writeOutputs t (.reg 0 : Operand 16) (r.2.1 ++ r.1, r.2.2) 6 (BitVec.add s.RIP 3#64)) :=
  ReadyToStep.afterStep_writeOutputs h 3 _ _ 6 _

theorem idiv_r8_norex_step [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 7)
    (hcode : BytesAt s s.RIP [0xF6, modrm]) (hlow : s.RIP.toNat + 2 ≤ memoryLimit σ)
    (hdef : IdivDefined ((Operand.reg 0 : Operand 16).read s)
      ((Operand.byteReg (modrmRm modrm)).read s)) :
    let src : Operand 8 := Operand.byteReg (modrmRm modrm)
    X86.Machine.step s translation events = some (.next (afterStep s 2 fun t =>
      let r := idivSpec (fun i => oracleBit (oracleSkip t.oracle i))
            ((Operand.reg 0 : Operand 16).read t) (src.read t)
      writeOutputs t (.reg 0 : Operand 16) (r.2.1 ++ r.1, r.2.2) 6 (BitVec.add s.RIP 2#64))) := by
  have hdecode := decodeLegacy0_run_of_F6_idiv s h modrm hmod hreg hcode hlow
  have hmode : In64BitMode (afterFetches (beforeFetch s) 3) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hdef' : IdivDefined ((Operand.reg 0 : Operand 16).read (afterFetches (beforeFetch s) 3))
      ((Operand.byteReg (modrmRm modrm)).read (afterFetches (beforeFetch s) 3)) := by
    simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    exact hdef
  rw [idiv_r8_gpr8_form _ _ (legacyContext s.DS) (modrmRm modrm) hmode rfl hdef'] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_none_legacy0 s _ h 0xF6 [modrm]
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow hdecode
    (hmode.of_cs_lma_eq rfl rfl)

theorem idiv_r8_norex_ready [Bindings] [MemoryModel σ] {s : X86.State σ} (h : ReadyToStep s) (modrm : UInt8) :
    let src : Operand 8 := Operand.byteReg (modrmRm modrm)
    ReadyToStep (afterStep s 2 fun t =>
      let r := idivSpec (fun i => oracleBit (oracleSkip t.oracle i))
            ((Operand.reg 0 : Operand 16).read t) (src.read t)
      writeOutputs t (.reg 0 : Operand 16) (r.2.1 ++ r.1, r.2.2) 6 (BitVec.add s.RIP 2#64)) :=
  ReadyToStep.afterStep_writeOutputs h 2 _ _ 6 _

end X86Proofs
