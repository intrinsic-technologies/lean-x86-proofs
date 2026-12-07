import X86Proofs.Instructions.Endbr64.Step
import X86Proofs.Instructions.Nop.Triple

/-!
# ENDBR64 triple

`endbr64_triple p`: `F3 0F 1E FA` at `p` has the effect of a NOP of 4 bytes (`nopEffect p 4`:
only RIP moves), whether CPUID reports CET_SS or not: end-branch tracking needs `CR4.CET`, which a
ready state has clear. The precondition is RIP = `p` alone. `endbr64_effect_step` and
`endbr64_effect_exact` hold on any machine with end-branch tracking off (`EndBranchModel`).
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

/-- The step behind `endbr64_triple`, on any machine with end-branch tracking off in its ready
states (`EndBranchModel`): only RIP moves, to `p + 4`. -/
theorem endbr64_effect_step [Bindings] [MemoryModel σ] [EndBranchModel σ] (p : BitVec 64) :
    StepEffect (σ := σ) (fun s => s.RIP = p) (codeRange p [0xF3, 0x0F, 0x1E, 0xFA])
      (fun _ => nopEffect p 4) := by
  rintro s h hcode rfl
  exact ⟨_, endbr64_step s h [0xF3] (by simpa using scanPrefix_f3) (by simp) rfl rfl rfl
      hcode.bytesAt (hcode.below (by simp) (by simp)),
    ReadyToStep.afterStep_withNextIP h 4 _, nopEffect_holds h 4⟩

/-- The step of `endbr64` keeps memory, as its effect, which writes none, says. -/
theorem endbr64_effect_exact [Bindings] [MemoryModel σ] [EndBranchModel σ] (p : BitVec 64) :
    StepExact (σ := σ) (fun s => s.RIP = p) (codeRange p [0xF3, 0x0F, 0x1E, 0xFA])
      (fun _ => nopEffect p 4) :=
  StepExact.of_keeps (fun s h hcode hpre => by
      obtain rfl := hpre
      exact ⟨_, endbr64_step s h [0xF3] (by simpa using scanPrefix_f3) (by simp) rfl rfl rfl
        hcode.bytesAt (hcode.below (by simp) (by simp)), rfl⟩)
    (fun _ _ => by simp [Component.isMem])

/-- The triple for `endbr64` (`F3 0F 1E FA`) at `p`: only RIP moves, to `p + 4`. -/
theorem endbr64_triple [Bindings] (p : BitVec 64) :
    Triple (fun s => s.RIP = p) (codeRange p [0xF3, 0x0F, 0x1E, 0xFA])
      (Effect.post fun _ => nopEffect p 4) :=
  Triple.of_effect (fun _ _ => nopEffect_avoids p 4 _) (endbr64_effect_step p)

end X86Proofs
