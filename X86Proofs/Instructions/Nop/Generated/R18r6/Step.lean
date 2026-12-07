import X86Proofs.Step.AfterStep
import X86Proofs.Instructions.Nop.Step
import X86Proofs.Instructions.Nop.Generated.R18r6.Decode
import X86Proofs.Instructions.Nop.Generated.R18r6.Form

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem nop_18r6_r_step [Bindings] [MemoryModel σ] (s : X86.State σ)
    (h : ReadyToStep s) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 6)
    (hcode : BytesAt s s.RIP [0x0F, 0x18, modrm]) (hlow : s.RIP.toNat + 3 ≤ memoryLimit σ) :
    X86.Machine.step s translation events =
      some (.next (afterStep s 3 fun t => withNextIP t (BitVec.add s.RIP 3#64))) := by
  have hdecode := decodeLegacy1_run_of_0F_18_r6_register s h modrm hmod hreg hcode hlow
  rw [nop_18r6_r_form _ _ _ rfl] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_none_legacy1 s _ h 0x18 [modrm] (by decide) hcode hlow hdecode
    (in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma)

end X86Proofs
