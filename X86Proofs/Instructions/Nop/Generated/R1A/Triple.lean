import X86Proofs.Instructions.Nop.Generated.R1A.Step
import X86Proofs.Instructions.Nop.Triple

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem nop_1a_r_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    StepEffect (σ := σ) (fun s => s.RIP = p) (codeRange p [0x0F, 0x1A, modrm])
      (fun _ => nopEffect p 3) := by
  rintro s h hcode rfl
  exact ⟨_, nop_1a_r_step s h modrm hmod hcode.bytesAt (hcode.below (by simp) (by simp)),
    ReadyToStep.afterStep_withNextIP h 3 _, nopEffect_holds h 3⟩

theorem nop_1a_r_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    StepExact (σ := σ) (fun s => s.RIP = p) (codeRange p [0x0F, 0x1A, modrm])
      (fun _ => nopEffect p 3) :=
  StepExact.of_keeps (fun s h hcode hpre => by
      obtain rfl := hpre
      exact ⟨_, nop_1a_r_step s h modrm hmod hcode.bytesAt
        (hcode.below (by simp) (by simp)), rfl⟩)
    (fun _ _ => by simp [Component.isMem])

theorem nop_1a_r_triple [Bindings] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    Triple (fun s => s.RIP = p) (codeRange p [0x0F, 0x1A, modrm])
      (Effect.post fun _ => nopEffect p 3) :=
  Triple.of_effect (fun _ _ => nopEffect_avoids p 3 _)
    (nop_1a_r_effect_step p modrm hmod)

end X86Proofs
