import X86Proofs.Instructions.Nop.Generated.R18r5.Step
import X86Proofs.Instructions.Nop.Triple

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem nop_18r5_r_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 5) :
    StepEffect (σ := σ) (fun s => s.RIP = p) (codeRange p [0x0F, 0x18, modrm])
      (fun _ => nopEffect p 3) := by
  rintro s h hcode rfl
  exact ⟨_, nop_18r5_r_step s h modrm hmod hreg hcode.bytesAt (hcode.below (by simp) (by simp)),
    ReadyToStep.afterStep_withNextIP h 3 _, nopEffect_holds h 3⟩

theorem nop_18r5_r_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 5) :
    StepExact (σ := σ) (fun s => s.RIP = p) (codeRange p [0x0F, 0x18, modrm])
      (fun _ => nopEffect p 3) :=
  StepExact.of_keeps (fun s h hcode hpre => by
      obtain rfl := hpre
      exact ⟨_, nop_18r5_r_step s h modrm hmod hreg hcode.bytesAt
        (hcode.below (by simp) (by simp)), rfl⟩)
    (fun _ _ => by simp [Component.isMem])

theorem nop_18r5_r_triple [Bindings] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 5) :
    Triple (fun s => s.RIP = p) (codeRange p [0x0F, 0x18, modrm])
      (Effect.post fun _ => nopEffect p 3) :=
  Triple.of_effect (fun _ _ => nopEffect_avoids p 3 _)
    (nop_18r5_r_effect_step p modrm hmod hreg)

end X86Proofs
