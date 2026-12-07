import X86Proofs.Step.AfterStep
import X86Proofs.Step.LegacyStep
import X86Proofs.Step.FetchImm
import X86Proofs.Instructions.Sbb.Generated.AccImm8.Decode
import X86Proofs.Instructions.Sbb.Generated.AccImm8.Form

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem sbb_al_imm8_step [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s)
    (imm : BitVec 8)
    (hcode : BytesAt s s.RIP (0x1C :: immBytes 8 imm))
    (hlow : s.RIP.toNat + 2 ≤ memoryLimit σ) :
    let dst : Operand 8 := .reg 0
    X86.Machine.step s translation events = some (.next (afterStep s 2 fun t =>
      writeOutputs t dst (sbbSpec (StatusFlags.ofRFLAGS t.RFLAGS).CF (dst.read t) (imm.signExtend 8)) 0
        (BitVec.add s.RIP 2#64))) := by
  have hdecode := decodeLegacy0_run_of_1C_acc s h imm
    hcode hlow
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP (0x1C :: immBytes 8 imm) := hcode
  have hlow' : s.RIP.toNat + (0x1C :: immBytes 8 imm).length ≤ memoryLimit σ := by
    simpa using hlow
  have himm := memFetch_run_of_bytesAt_imm (beforeFetch s) 2 h.fetchReady hc hlow' 8 (by decide) imm 1
    (immBytes_getElem?_append [0x1C] imm) (by simp) (by decide)
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  rw [sbb_al_imm8_form _ _ (BitVec.add s.RIP 1#64) _ imm rfl himm,
    show BitVec.add (BitVec.add s.RIP 1#64) 1#64 = BitVec.add s.RIP 2#64 from
      BitVec.add_assoc _ _ _] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · first | exact h.ready.repeatClear | (simp only [writeOutputs, Operand.write_repeat]; exact h.ready.repeatClear)
  exact step_none_legacy0 s _ h 0x1C (immBytes 8 imm)
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow' hdecode ((hmode 3).of_cs_lma_eq rfl rfl)

theorem sbb_al_imm8_ready [Bindings] [MemoryModel σ] {s : X86.State σ} (h : ReadyToStep s) (imm : BitVec 8) :
    let dst : Operand 8 := .reg 0
    ReadyToStep (afterStep s 2 fun t =>
      writeOutputs t dst (sbbSpec (StatusFlags.ofRFLAGS t.RFLAGS).CF (dst.read t) (imm.signExtend 8)) 0
        (BitVec.add s.RIP 2#64)) :=
  ReadyToStep.afterStep_writeOutputs h 2 _ _ 0 _

end X86Proofs
