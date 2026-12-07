
import X86Proofs.Instructions.Cmc.Generated.Flags.Step
import X86Proofs.Program.Compose

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {τ : Type} [PhysicalMemory τ] {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

def cmcEffect (p : BitVec 64) (len : Nat) (s : X86.State τ) : Effect :=
  { rip := p + BitVec.ofNat 64 len
    flags := some (.ofStatusFlags (cmcSpec (StatusFlags.ofRFLAGS s.RFLAGS))) }

omit [PhysicalMemory τ] in
@[simp] theorem cmcEffect_components (p : BitVec 64) (len : Nat) (s : X86.State τ) :
    (cmcEffect p len s).components = [.flags, .rip] := rfl

theorem cmc_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) :
    StepEffect (σ := σ) (fun s => s.RIP = p) (codeRange p [0xF5]) (cmcEffect p 1) := by
  rintro s h hcode hp
  subst hp
  have hlow : s.RIP.toNat + 1 ≤ memoryLimit σ := by
    have := hcode.below (by simp) (by simp)
    simp only [List.length_cons, List.length_nil] at this
    omega
  have hstep := cmc_step s h [] (by simp) (by simp) rfl rfl hcode.bytesAt hlow
  exact ⟨_, hstep, ReadyToStep.afterStep_writeFlagsOutputs h _ _ _ _,
    ⟨afterStep_writeFlagsOutputs_rip h _ _ _ _, trivial,
      StatusFlagsOutcome.allows_store (StatusFlagsOutcome.allows_ofStatusFlags _) _,
      AgreesExcept.afterStep_writeFlagsOutputs s _ _ _ _⟩⟩

theorem cmc_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) :
    StepExact (σ := σ) (fun s => s.RIP = p) (codeRange p [0xF5]) (cmcEffect p 1) :=
  StepExact.of_keeps (fun s h hcode hp => by
      subst hp
      have hlow : s.RIP.toNat + 1 ≤ memoryLimit σ := by
        have := hcode.below (by simp) (by simp)
        simp only [List.length_cons, List.length_nil] at this
        omega
      exact ⟨_, cmc_step s h [] (by simp) (by simp) rfl rfl hcode.bytesAt hlow, rfl⟩)
    (fun _ _ => by simp [Component.isMem])

theorem cmc_triple [Bindings] (p : BitVec 64) :
    Triple (fun s => s.RIP = p) (codeRange p [0xF5]) (Effect.post (cmcEffect p 1)) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [cmcEffect_components]; simp [Component.Covers]) _)
    (cmc_effect_step p)

attribute [x86_compose] cmcEffect

@[x86_local] theorem cmcEffect_local {p : BitVec 64} {len : Nat} :
    Effect.Local (σ := τ) (cmcEffect p len) := by
  effect_local [cmcEffect, cmcSpec]

end X86Proofs
