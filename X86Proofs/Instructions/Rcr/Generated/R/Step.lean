import X86Proofs.Step.AfterStep
import X86Proofs.Step.LegacyStep
import X86Proofs.Step.PrefixScan
import X86Proofs.Instructions.Rcr.Generated.R.Decode
import X86Proofs.Instructions.Rcr.Generated.R.Form

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem rcr_r64_imm8_step [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s) (rex modrm imm : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 3)
    (hcode : BytesAt s s.RIP [rex, 0xC1, modrm, imm]) (hlow : s.RIP.toNat + 4 ≤ memoryLimit σ) :
    let dst : Operand 64 := .reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
    let c := shiftCount 64 imm.toBitVec
    X86.Machine.step s translation events = some (.next (afterStep s 4 fun t =>
      writeOutputs t dst (rcrSpec (StatusFlags.ofRFLAGS t.RFLAGS)
        (oracleBit t.oracle) (StatusFlags.ofRFLAGS t.RFLAGS).CF c (dst.read t))
        (rcrOracleBits c) (BitVec.add s.RIP 4#64))) := by
  have hdecode := decodeLegacy0_run_of_rex_C1_rcr s h rex modrm imm hmod hreg hcode hlow
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have himm : (Mem_Fetch (BitVec.add s.RIP 3#64) 8).run (afterFetches (beforeFetch s) 4) =
      (.ok imm.toBitVec, afterFetches (beforeFetch s) 5) :=
    memFetch_run_of_bytesAt (beforeFetch s) 4 h.fetchReady hcode hlow 3 (by simp) (by decide)
  rw [rcr_r_imm8_form _ _ _ _ _ _ (hmode 4) himm (hmode 5) 64 (by decide)
    (hrex.operand_size s.DS) rfl,
    show BitVec.add (BitVec.add s.RIP 3#64) 1#64 = BitVec.add s.RIP 4#64 from
      BitVec.add_assoc s.RIP 3#64 1#64] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · first | exact h.ready.repeatClear | (simp only [writeOutputs, Operand.write_repeat]; exact h.ready.repeatClear)
  exact step_rex_legacy0 s _ h rex 0xC1 [modrm, imm] hrex.rexPrefix
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow hdecode ((hmode 5).of_cs_lma_eq rfl rfl)

theorem rcr_r64_imm8_ready [Bindings] [MemoryModel σ] {s : X86.State σ} (h : ReadyToStep s)
    (rex modrm imm : UInt8) :
    let dst : Operand 64 := .reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
    let c := shiftCount 64 imm.toBitVec
    ReadyToStep (afterStep s 4 fun t =>
      writeOutputs t dst (rcrSpec (StatusFlags.ofRFLAGS t.RFLAGS)
        (oracleBit t.oracle) (StatusFlags.ofRFLAGS t.RFLAGS).CF c (dst.read t))
        (rcrOracleBits c) (BitVec.add s.RIP 4#64)) :=
  ReadyToStep.afterStep_writeOutputs h 4 _ _ _ _

theorem rcr_r32_imm8_step [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s) (modrm imm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 3)
    (hcode : BytesAt s s.RIP [0xC1, modrm, imm]) (hlow : s.RIP.toNat + 3 ≤ memoryLimit σ) :
    let dst : Operand 32 := .reg (gprNumber 0 0 (modrmRm modrm))
    let c := shiftCount 32 imm.toBitVec
    X86.Machine.step s translation events = some (.next (afterStep s 3 fun t =>
      writeOutputs t dst (rcrSpec (StatusFlags.ofRFLAGS t.RFLAGS)
        (oracleBit t.oracle) (StatusFlags.ofRFLAGS t.RFLAGS).CF c (dst.read t))
        (rcrOracleBits c) (BitVec.add s.RIP 3#64))) := by
  have hdecode := decodeLegacy0_run_of_C1_rcr s h modrm imm hmod hreg hcode hlow
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have himm : (Mem_Fetch (BitVec.add s.RIP 2#64) 8).run (afterFetches (beforeFetch s) 3) =
      (.ok imm.toBitVec, afterFetches (beforeFetch s) 4) :=
    memFetch_run_of_bytesAt (beforeFetch s) 3 h.fetchReady hcode hlow 2 (by simp) (by decide)
  rw [rcr_r_imm8_form _ _ _ _ _ _ (hmode 3) himm (hmode 4) 32 (by decide)
    (legacyContext_operand_size s.DS) rfl,
    show BitVec.add (BitVec.add s.RIP 2#64) 1#64 = BitVec.add s.RIP 3#64 from
      BitVec.add_assoc s.RIP 2#64 1#64] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · first | exact h.ready.repeatClear | (simp only [writeOutputs, Operand.write_repeat]; exact h.ready.repeatClear)
  exact step_none_legacy0 s _ h 0xC1 [modrm, imm]
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow hdecode ((hmode 4).of_cs_lma_eq rfl rfl)

theorem rcr_r32_imm8_ready [Bindings] [MemoryModel σ] {s : X86.State σ} (h : ReadyToStep s)
    (modrm imm : UInt8) :
    let dst : Operand 32 := .reg (gprNumber 0 0 (modrmRm modrm))
    let c := shiftCount 32 imm.toBitVec
    ReadyToStep (afterStep s 3 fun t =>
      writeOutputs t dst (rcrSpec (StatusFlags.ofRFLAGS t.RFLAGS)
        (oracleBit t.oracle) (StatusFlags.ofRFLAGS t.RFLAGS).CF c (dst.read t))
        (rcrOracleBits c) (BitVec.add s.RIP 3#64)) :=
  ReadyToStep.afterStep_writeOutputs h 3 _ _ _ _

theorem rcr_r32_imm8_rex_step [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s) (rex modrm imm : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 3)
    (hcode : BytesAt s s.RIP [rex, 0xC1, modrm, imm]) (hlow : s.RIP.toNat + 4 ≤ memoryLimit σ) :
    let dst : Operand 32 := .reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
    let c := shiftCount 32 imm.toBitVec
    X86.Machine.step s translation events = some (.next (afterStep s 4 fun t =>
      writeOutputs t dst (rcrSpec (StatusFlags.ofRFLAGS t.RFLAGS)
        (oracleBit t.oracle) (StatusFlags.ofRFLAGS t.RFLAGS).CF c (dst.read t))
        (rcrOracleBits c) (BitVec.add s.RIP 4#64))) := by
  have hdecode := decodeLegacy0_run_of_rex_C1_rcr s h rex modrm imm hmod hreg hcode hlow
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have himm : (Mem_Fetch (BitVec.add s.RIP 3#64) 8).run (afterFetches (beforeFetch s) 4) =
      (.ok imm.toBitVec, afterFetches (beforeFetch s) 5) :=
    memFetch_run_of_bytesAt (beforeFetch s) 4 h.fetchReady hcode hlow 3 (by simp) (by decide)
  rw [rcr_r_imm8_form _ _ _ _ _ _ (hmode 4) himm (hmode 5) 32 (by decide)
    (hrex.operand_size s.DS) rfl,
    show BitVec.add (BitVec.add s.RIP 3#64) 1#64 = BitVec.add s.RIP 4#64 from
      BitVec.add_assoc s.RIP 3#64 1#64] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · first | exact h.ready.repeatClear | (simp only [writeOutputs, Operand.write_repeat]; exact h.ready.repeatClear)
  exact step_rex_legacy0 s _ h rex 0xC1 [modrm, imm] hrex.rexPrefix
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow hdecode ((hmode 5).of_cs_lma_eq rfl rfl)

theorem rcr_r32_imm8_rex_ready [Bindings] [MemoryModel σ] {s : X86.State σ} (h : ReadyToStep s)
    (rex modrm imm : UInt8) :
    let dst : Operand 32 := .reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
    let c := shiftCount 32 imm.toBitVec
    ReadyToStep (afterStep s 4 fun t =>
      writeOutputs t dst (rcrSpec (StatusFlags.ofRFLAGS t.RFLAGS)
        (oracleBit t.oracle) (StatusFlags.ofRFLAGS t.RFLAGS).CF c (dst.read t))
        (rcrOracleBits c) (BitVec.add s.RIP 4#64)) :=
  ReadyToStep.afterStep_writeOutputs h 4 _ _ _ _

theorem rcr_r16_imm8_step [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s) (modrm imm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 3)
    (hcode : BytesAt s s.RIP [0x66, 0xC1, modrm, imm]) (hlow : s.RIP.toNat + 4 ≤ memoryLimit σ) :
    let dst : Operand 16 := .reg (gprNumber 0 0 (modrmRm modrm))
    let c := shiftCount 16 imm.toBitVec
    X86.Machine.step s translation events = some (.next (afterStep s 4 fun t =>
      writeOutputs t dst (rcrSpec (StatusFlags.ofRFLAGS t.RFLAGS)
        (oracleBit t.oracle) (StatusFlags.ofRFLAGS t.RFLAGS).CF c (dst.read t))
        (rcrOracleBits c) (BitVec.add s.RIP 4#64))) := by
  have hdecode := decodeLegacy0_run_of_66_C1_rcr s h modrm imm hmod hreg hcode hlow
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have himm : (Mem_Fetch (BitVec.add s.RIP 3#64) 8).run (afterFetches (beforeFetch s) 4) =
      (.ok imm.toBitVec, afterFetches (beforeFetch s) 5) :=
    memFetch_run_of_bytesAt (beforeFetch s) 4 h.fetchReady hcode hlow 3 (by simp) (by decide)
  rw [rcr_r16_imm8_form _ _ _ _ _ _ (hmode 4) himm (hmode 5)
    (oszContext_operand_size s.DS) rfl,
    show BitVec.add (BitVec.add s.RIP 3#64) 1#64 = BitVec.add s.RIP 4#64 from
      BitVec.add_assoc s.RIP 3#64 1#64] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · first | exact h.ready.repeatClear | (simp only [writeOutputs, Operand.write_repeat]; exact h.ready.repeatClear)
  exact step_66_legacy0 s _ h 0xC1 [modrm, imm]
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow hdecode ((hmode 5).of_cs_lma_eq rfl rfl)

theorem rcr_r16_imm8_ready [Bindings] [MemoryModel σ] {s : X86.State σ} (h : ReadyToStep s)
    (modrm imm : UInt8) :
    let dst : Operand 16 := .reg (gprNumber 0 0 (modrmRm modrm))
    let c := shiftCount 16 imm.toBitVec
    ReadyToStep (afterStep s 4 fun t =>
      writeOutputs t dst (rcrSpec (StatusFlags.ofRFLAGS t.RFLAGS)
        (oracleBit t.oracle) (StatusFlags.ofRFLAGS t.RFLAGS).CF c (dst.read t))
        (rcrOracleBits c) (BitVec.add s.RIP 4#64)) :=
  ReadyToStep.afterStep_writeOutputs h 4 _ _ _ _

theorem rcr_r16_imm8_rex_step [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s) (rex modrm imm : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 3)
    (hcode : BytesAt s s.RIP [0x66, rex, 0xC1, modrm, imm]) (hlow : s.RIP.toNat + 5 ≤ memoryLimit σ) :
    let dst : Operand 16 := .reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
    let c := shiftCount 16 imm.toBitVec
    X86.Machine.step s translation events = some (.next (afterStep s 5 fun t =>
      writeOutputs t dst (rcrSpec (StatusFlags.ofRFLAGS t.RFLAGS)
        (oracleBit t.oracle) (StatusFlags.ofRFLAGS t.RFLAGS).CF c (dst.read t))
        (rcrOracleBits c) (BitVec.add s.RIP 5#64))) := by
  have hdecode := decodeLegacy0_run_of_66_rex_C1_rcr s h rex modrm imm hmod hreg hcode hlow
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have himm : (Mem_Fetch (BitVec.add s.RIP 4#64) 8).run (afterFetches (beforeFetch s) 5) =
      (.ok imm.toBitVec, afterFetches (beforeFetch s) 6) :=
    memFetch_run_of_bytesAt (beforeFetch s) 5 h.fetchReady hcode hlow 4 (by simp) (by decide)
  rw [rcr_r16_imm8_form _ _ _ _ _ _ (hmode 5) himm (hmode 6)
    (hrex.operand_size_osz s.DS) rfl,
    show BitVec.add (BitVec.add s.RIP 4#64) 1#64 = BitVec.add s.RIP 5#64 from
      BitVec.add_assoc s.RIP 4#64 1#64] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · first | exact h.ready.repeatClear | (simp only [writeOutputs, Operand.write_repeat]; exact h.ready.repeatClear)
  exact step_66_rex_legacy0 s _ h rex 0xC1 [modrm, imm] hrex.rexPrefix
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow hdecode ((hmode 6).of_cs_lma_eq rfl rfl)

theorem rcr_r16_imm8_rex_ready [Bindings] [MemoryModel σ] {s : X86.State σ} (h : ReadyToStep s)
    (rex modrm imm : UInt8) :
    let dst : Operand 16 := .reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
    let c := shiftCount 16 imm.toBitVec
    ReadyToStep (afterStep s 5 fun t =>
      writeOutputs t dst (rcrSpec (StatusFlags.ofRFLAGS t.RFLAGS)
        (oracleBit t.oracle) (StatusFlags.ofRFLAGS t.RFLAGS).CF c (dst.read t))
        (rcrOracleBits c) (BitVec.add s.RIP 5#64)) :=
  ReadyToStep.afterStep_writeOutputs h 5 _ _ _ _

theorem rcr_r64_one_step [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s) (rex modrm : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 3)
    (hcode : BytesAt s s.RIP [rex, 0xD1, modrm]) (hlow : s.RIP.toNat + 3 ≤ memoryLimit σ) :
    let dst : Operand 64 := .reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
    X86.Machine.step s translation events = some (.next (afterStep s 3 fun t =>
      writeOutputs t dst (rcrSpec (StatusFlags.ofRFLAGS t.RFLAGS)
        (oracleBit t.oracle) (StatusFlags.ofRFLAGS t.RFLAGS).CF 1 (dst.read t))
        (rcrOracleBits 1) (BitVec.add s.RIP 3#64))) := by
  have hdecode := decodeLegacy0_run_of_rex_D1_rcr s h rex modrm hmod hreg hcode hlow
  have hmode : In64BitMode (afterFetches (beforeFetch s) 4) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  rw [rcr_r_one_form _ _ _ _ hmode 64 (by decide)
    (hrex.operand_size s.DS) rfl] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · first | exact h.ready.repeatClear | (simp only [writeOutputs, Operand.write_repeat]; exact h.ready.repeatClear)
  exact step_rex_legacy0 s _ h rex 0xD1 [modrm] hrex.rexPrefix
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow hdecode (hmode.of_cs_lma_eq rfl rfl)

theorem rcr_r64_one_ready [Bindings] [MemoryModel σ] {s : X86.State σ} (h : ReadyToStep s)
    (rex modrm : UInt8) :
    let dst : Operand 64 := .reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
    ReadyToStep (afterStep s 3 fun t =>
      writeOutputs t dst (rcrSpec (StatusFlags.ofRFLAGS t.RFLAGS)
        (oracleBit t.oracle) (StatusFlags.ofRFLAGS t.RFLAGS).CF 1 (dst.read t))
        (rcrOracleBits 1) (BitVec.add s.RIP 3#64)) :=
  ReadyToStep.afterStep_writeOutputs h 3 _ _ _ _

theorem rcr_r32_one_step [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 3)
    (hcode : BytesAt s s.RIP [0xD1, modrm]) (hlow : s.RIP.toNat + 2 ≤ memoryLimit σ) :
    let dst : Operand 32 := .reg (gprNumber 0 0 (modrmRm modrm))
    X86.Machine.step s translation events = some (.next (afterStep s 2 fun t =>
      writeOutputs t dst (rcrSpec (StatusFlags.ofRFLAGS t.RFLAGS)
        (oracleBit t.oracle) (StatusFlags.ofRFLAGS t.RFLAGS).CF 1 (dst.read t))
        (rcrOracleBits 1) (BitVec.add s.RIP 2#64))) := by
  have hdecode := decodeLegacy0_run_of_D1_rcr s h modrm hmod hreg hcode hlow
  have hmode : In64BitMode (afterFetches (beforeFetch s) 3) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  rw [rcr_r_one_form _ _ _ _ hmode 32 (by decide)
    (legacyContext_operand_size s.DS) rfl] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · first | exact h.ready.repeatClear | (simp only [writeOutputs, Operand.write_repeat]; exact h.ready.repeatClear)
  exact step_none_legacy0 s _ h 0xD1 [modrm]
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow hdecode (hmode.of_cs_lma_eq rfl rfl)

theorem rcr_r32_one_ready [Bindings] [MemoryModel σ] {s : X86.State σ} (h : ReadyToStep s)
    (modrm : UInt8) :
    let dst : Operand 32 := .reg (gprNumber 0 0 (modrmRm modrm))
    ReadyToStep (afterStep s 2 fun t =>
      writeOutputs t dst (rcrSpec (StatusFlags.ofRFLAGS t.RFLAGS)
        (oracleBit t.oracle) (StatusFlags.ofRFLAGS t.RFLAGS).CF 1 (dst.read t))
        (rcrOracleBits 1) (BitVec.add s.RIP 2#64)) :=
  ReadyToStep.afterStep_writeOutputs h 2 _ _ _ _

theorem rcr_r32_one_rex_step [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s) (rex modrm : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 3)
    (hcode : BytesAt s s.RIP [rex, 0xD1, modrm]) (hlow : s.RIP.toNat + 3 ≤ memoryLimit σ) :
    let dst : Operand 32 := .reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
    X86.Machine.step s translation events = some (.next (afterStep s 3 fun t =>
      writeOutputs t dst (rcrSpec (StatusFlags.ofRFLAGS t.RFLAGS)
        (oracleBit t.oracle) (StatusFlags.ofRFLAGS t.RFLAGS).CF 1 (dst.read t))
        (rcrOracleBits 1) (BitVec.add s.RIP 3#64))) := by
  have hdecode := decodeLegacy0_run_of_rex_D1_rcr s h rex modrm hmod hreg hcode hlow
  have hmode : In64BitMode (afterFetches (beforeFetch s) 4) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  rw [rcr_r_one_form _ _ _ _ hmode 32 (by decide)
    (hrex.operand_size s.DS) rfl] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · first | exact h.ready.repeatClear | (simp only [writeOutputs, Operand.write_repeat]; exact h.ready.repeatClear)
  exact step_rex_legacy0 s _ h rex 0xD1 [modrm] hrex.rexPrefix
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow hdecode (hmode.of_cs_lma_eq rfl rfl)

theorem rcr_r32_one_rex_ready [Bindings] [MemoryModel σ] {s : X86.State σ} (h : ReadyToStep s)
    (rex modrm : UInt8) :
    let dst : Operand 32 := .reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
    ReadyToStep (afterStep s 3 fun t =>
      writeOutputs t dst (rcrSpec (StatusFlags.ofRFLAGS t.RFLAGS)
        (oracleBit t.oracle) (StatusFlags.ofRFLAGS t.RFLAGS).CF 1 (dst.read t))
        (rcrOracleBits 1) (BitVec.add s.RIP 3#64)) :=
  ReadyToStep.afterStep_writeOutputs h 3 _ _ _ _

theorem rcr_r16_one_step [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 3)
    (hcode : BytesAt s s.RIP [0x66, 0xD1, modrm]) (hlow : s.RIP.toNat + 3 ≤ memoryLimit σ) :
    let dst : Operand 16 := .reg (gprNumber 0 0 (modrmRm modrm))
    X86.Machine.step s translation events = some (.next (afterStep s 3 fun t =>
      writeOutputs t dst (rcrSpec (StatusFlags.ofRFLAGS t.RFLAGS)
        (oracleBit t.oracle) (StatusFlags.ofRFLAGS t.RFLAGS).CF 1 (dst.read t))
        (rcrOracleBits 1) (BitVec.add s.RIP 3#64))) := by
  have hdecode := decodeLegacy0_run_of_66_D1_rcr s h modrm hmod hreg hcode hlow
  have hmode : In64BitMode (afterFetches (beforeFetch s) 4) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  rw [rcr_r16_one_form _ _ _ _ hmode
    (oszContext_operand_size s.DS) rfl] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · first | exact h.ready.repeatClear | (simp only [writeOutputs, Operand.write_repeat]; exact h.ready.repeatClear)
  exact step_66_legacy0 s _ h 0xD1 [modrm]
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow hdecode (hmode.of_cs_lma_eq rfl rfl)

theorem rcr_r16_one_ready [Bindings] [MemoryModel σ] {s : X86.State σ} (h : ReadyToStep s)
    (modrm : UInt8) :
    let dst : Operand 16 := .reg (gprNumber 0 0 (modrmRm modrm))
    ReadyToStep (afterStep s 3 fun t =>
      writeOutputs t dst (rcrSpec (StatusFlags.ofRFLAGS t.RFLAGS)
        (oracleBit t.oracle) (StatusFlags.ofRFLAGS t.RFLAGS).CF 1 (dst.read t))
        (rcrOracleBits 1) (BitVec.add s.RIP 3#64)) :=
  ReadyToStep.afterStep_writeOutputs h 3 _ _ _ _

theorem rcr_r16_one_rex_step [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s) (rex modrm : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 3)
    (hcode : BytesAt s s.RIP [0x66, rex, 0xD1, modrm]) (hlow : s.RIP.toNat + 4 ≤ memoryLimit σ) :
    let dst : Operand 16 := .reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
    X86.Machine.step s translation events = some (.next (afterStep s 4 fun t =>
      writeOutputs t dst (rcrSpec (StatusFlags.ofRFLAGS t.RFLAGS)
        (oracleBit t.oracle) (StatusFlags.ofRFLAGS t.RFLAGS).CF 1 (dst.read t))
        (rcrOracleBits 1) (BitVec.add s.RIP 4#64))) := by
  have hdecode := decodeLegacy0_run_of_66_rex_D1_rcr s h rex modrm hmod hreg hcode hlow
  have hmode : In64BitMode (afterFetches (beforeFetch s) 5) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  rw [rcr_r16_one_form _ _ _ _ hmode
    (hrex.operand_size_osz s.DS) rfl] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · first | exact h.ready.repeatClear | (simp only [writeOutputs, Operand.write_repeat]; exact h.ready.repeatClear)
  exact step_66_rex_legacy0 s _ h rex 0xD1 [modrm] hrex.rexPrefix
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow hdecode (hmode.of_cs_lma_eq rfl rfl)

theorem rcr_r16_one_rex_ready [Bindings] [MemoryModel σ] {s : X86.State σ} (h : ReadyToStep s)
    (rex modrm : UInt8) :
    let dst : Operand 16 := .reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
    ReadyToStep (afterStep s 4 fun t =>
      writeOutputs t dst (rcrSpec (StatusFlags.ofRFLAGS t.RFLAGS)
        (oracleBit t.oracle) (StatusFlags.ofRFLAGS t.RFLAGS).CF 1 (dst.read t))
        (rcrOracleBits 1) (BitVec.add s.RIP 4#64)) :=
  ReadyToStep.afterStep_writeOutputs h 4 _ _ _ _

end X86Proofs
