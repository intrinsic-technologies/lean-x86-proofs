
import X86Proofs.Instructions.Cld.Generated.Flags.Step
import X86Proofs.Program.ReadWrite.Rflags
import X86Proofs.Program.Compose

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {τ : Type} [PhysicalMemory τ] {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

def cldEffect (p : BitVec 64) (len : Nat) (_s : X86.State τ) : Effect :=
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.df : Operand 1), cldSpec⟩] }

omit [PhysicalMemory τ] in
@[simp] theorem cldEffect_components (p : BitVec 64) (len : Nat) (s : X86.State τ) :
    (cldEffect p len s).components = [.df, .rip] := rfl

theorem cld_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) :
    StepEffect (σ := σ) (fun s => s.RIP = p) (codeRange p [0xFC]) (cldEffect p 1) := by
  rintro s h hcode hp
  subst hp
  have hlow : s.RIP.toNat + 1 ≤ memoryLimit σ := by
    have := hcode.below (by simp) (by simp)
    simp only [List.length_cons, List.length_nil] at this
    omega
  have hstep := cld_step s h [] (by simp) (by simp) rfl rfl hcode.bytesAt hlow
  exact ⟨_, hstep, ReadyToStep.afterStep_writeResult_df h _ _ _,
    ⟨afterStep_writeResult_rip h _ _ _ _, Operand.read_afterStep_writeResult_df s _ _ _, trivial,
      AgreesExcept.afterStep_writeResult_df s _ _ _⟩⟩

theorem cld_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) :
    StepExact (σ := σ) (fun s => s.RIP = p) (codeRange p [0xFC]) (cldEffect p 1) :=
  StepExact.of_keeps (fun s h hcode hp => by
      subst hp
      have hlow : s.RIP.toNat + 1 ≤ memoryLimit σ := by
        have := hcode.below (by simp) (by simp)
        simp only [List.length_cons, List.length_nil] at this
        omega
      exact ⟨_, cld_step s h [] (by simp) (by simp) rfl rfl hcode.bytesAt hlow, rfl⟩)
    (fun _ _ => by simp [Component.isMem])

theorem cld_triple [Bindings] (p : BitVec 64) :
    Triple (fun s => s.RIP = p) (codeRange p [0xFC]) (Effect.post (cldEffect p 1)) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [cldEffect_components]; simp [Component.Covers]) _)
    (cld_effect_step p)

attribute [x86_compose] cldEffect

@[x86_local] theorem cldEffect_local {p : BitVec 64} {len : Nat} :
    Effect.Local (σ := τ) (cldEffect p len) := by
  effect_local [cldEffect, cldSpec]

end X86Proofs
