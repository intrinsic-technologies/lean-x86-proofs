import X86Proofs.Instructions.Cmp.Generated.R8Rev.Step
import X86Proofs.Instructions.Cmp.Generated.R8Rev.Encode
import X86Proofs.Program.Compose
import X86Proofs.Instructions.Cmp.Generated.R8.Triple

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {τ : Type} [PhysicalMemory τ] {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem cmp_r8_r8_rev_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3)
    (hreg8 : (modrmReg modrm).toNat < 4) (hrm8 : (modrmRm modrm).toNat < 4) :
    StepEffect (σ := σ) (fun s => s.RIP = p) (codeRange p [0x3A, modrm])
      (cmpR8R8Effect p 2 (gprNumber 0 0 (modrmReg modrm))
        (gprNumber 0 0 (modrmRm modrm))) := by
  rintro s h hcode rfl
  refine ⟨_, cmp_r8_r8_rev_step s h modrm hmod hreg8 hrm8 hcode.bytesAt
    (hcode.below (by simp) (by simp)), cmp_r8_r8_rev_ready h modrm,
    ⟨afterStep_writeFlagsOutputs_rip h 2 _ 0 _, trivial, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_writeFlagsOutputs s 2 _ 0 _⟩⟩
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem cmp_r8_r8_rev_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3)
    (hreg8 : (modrmReg modrm).toNat < 4) (hrm8 : (modrmRm modrm).toNat < 4) :
    StepExact (σ := σ) (fun s => s.RIP = p) (codeRange p [0x3A, modrm])
      (cmpR8R8Effect p 2 (gprNumber 0 0 (modrmReg modrm))
        (gprNumber 0 0 (modrmRm modrm))) :=
  StepExact.of_keeps (fun s h hcode hpre => by
      obtain rfl := hpre
      exact ⟨_, cmp_r8_r8_rev_step s h modrm hmod hreg8 hrm8 hcode.bytesAt
        (hcode.below (by simp) (by simp)), rfl⟩)
    (fun _ _ => by simp [Component.isMem])

theorem cmp_r8_r8_rev_triple_of_bytes [Bindings] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3)
    (hreg8 : (modrmReg modrm).toNat < 4) (hrm8 : (modrmRm modrm).toNat < 4) :
    Triple (fun s => s.RIP = p) (codeRange p [0x3A, modrm])
      (Effect.post (cmpR8R8Effect p 2 (gprNumber 0 0 (modrmReg modrm))
        (gprNumber 0 0 (modrmRm modrm)))) :=
  Triple.of_effect (fun s _ => cmpR8R8Effect_avoids p _ _ _ s _)
    (cmp_r8_r8_rev_effect_step p modrm hmod hreg8 hrm8)

theorem cmp_r8_r8_rev_rex_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (rex modrm : UInt8)
    (hrex : RexPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) :
    StepEffect (σ := σ) (fun s => s.RIP = p) (codeRange p [rex, 0x3A, modrm])
      (cmpR8R8Effect p 3 (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
        (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))) := by
  rintro s h hcode rfl
  refine ⟨_, cmp_r8_r8_rev_rex_step s h rex modrm hrex hmod hcode.bytesAt
    (hcode.below (by simp) (by simp)), cmp_r8_r8_rev_rex_ready h rex modrm,
    ⟨afterStep_writeFlagsOutputs_rip h 3 _ 0 _, trivial, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_writeFlagsOutputs s 3 _ 0 _⟩⟩
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem cmp_r8_r8_rev_rex_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (rex modrm : UInt8)
    (hrex : RexPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) :
    StepExact (σ := σ) (fun s => s.RIP = p) (codeRange p [rex, 0x3A, modrm])
      (cmpR8R8Effect p 3 (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
        (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))) :=
  StepExact.of_keeps (fun s h hcode hpre => by
      obtain rfl := hpre
      exact ⟨_, cmp_r8_r8_rev_rex_step s h rex modrm hrex hmod hcode.bytesAt
        (hcode.below (by simp) (by simp)), rfl⟩)
    (fun _ _ => by simp [Component.isMem])

theorem cmp_r8_r8_rev_rex_triple_of_bytes [Bindings] (p : BitVec 64) (rex modrm : UInt8)
    (hrex : RexPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) :
    Triple (fun s => s.RIP = p) (codeRange p [rex, 0x3A, modrm])
      (Effect.post (cmpR8R8Effect p 3 (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
        (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)))) :=
  Triple.of_effect (fun s _ => cmpR8R8Effect_avoids p _ _ _ s _)
    (cmp_r8_r8_rev_rex_effect_step p rex modrm hrex hmod)

theorem cmp_r8_r8_rev_triple [Bindings] (p : BitVec 64) (dst src : BitVec 4) :
    Triple (fun s => s.RIP = p) (codeRange p (encodeCmpR8R8Rev dst src))
      (Effect.post (cmpR8R8Effect p (encodeCmpR8R8Rev dst src).length (dst.setWidth 5)
        (src.setWidth 5))) := by
  rcases encodeCmpR8R8Rev_spec dst src with ⟨modrm, hbytes, hmod, hreg8, hrm8, hdst, hsrc⟩ |
    ⟨rex, modrm, hbytes, hrex, hmod, hdst, hsrc⟩
  · rw [hbytes, ← hdst, ← hsrc]
    exact cmp_r8_r8_rev_triple_of_bytes p modrm hmod hreg8 hrm8
  · rw [hbytes, ← hdst, ← hsrc]
    exact cmp_r8_r8_rev_rex_triple_of_bytes p rex modrm hrex hmod

theorem cmp_r8_r8_rev_norex_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    StepEffect (σ := σ) (fun s => s.RIP = p) (codeRange p [0x3A, modrm])
      (cmpR8R8NoRexEffect p 2 (modrmReg modrm) (modrmRm modrm)) := by
  rintro s h hcode rfl
  have hs := cmp_r8_r8_rev_norex_step s h modrm hmod hcode.bytesAt (hcode.below (by simp) (by simp))
  have hr := cmp_r8_r8_rev_norex_ready h modrm
  refine ⟨_, hs, hr,
    ⟨afterStep_writeFlagsOutputs_rip h 2 _ 0 _, trivial, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_writeFlagsOutputs s 2 _ 0 _⟩⟩
  · simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem cmp_r8_r8_rev_norex_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    StepExact (σ := σ) (fun s => s.RIP = p) (codeRange p [0x3A, modrm])
      (cmpR8R8NoRexEffect p 2 (modrmReg modrm) (modrmRm modrm)) :=
  StepExact.of_keeps (fun s h hcode hpre => by
      obtain rfl := hpre
      have hs := cmp_r8_r8_rev_norex_step s h modrm hmod hcode.bytesAt
        (hcode.below (by simp) (by simp))
      exact ⟨_, hs, rfl⟩)
    (fun _ _ => by simp [Component.isMem])

theorem cmp_r8_r8_rev_norex_triple_of_bytes [Bindings] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    Triple (fun s => s.RIP = p) (codeRange p [0x3A, modrm])
      (Effect.post (cmpR8R8NoRexEffect p 2 (modrmReg modrm) (modrmRm modrm))) :=
  Triple.of_effect (fun s _ => cmpR8R8NoRexEffect_avoids p _ _ _ s _)
    (cmp_r8_r8_rev_norex_effect_step p modrm hmod)

theorem cmp_r8_r8_rev_norex_triple [Bindings] (p : BitVec 64) (dst src : BitVec 3) :
    Triple (fun s => s.RIP = p) (codeRange p (encodeCmpR8R8RevNoRex dst src))
      (Effect.post (cmpR8R8NoRexEffect p 2 dst src)) := by
  have h := cmp_r8_r8_rev_norex_triple_of_bytes p (modrmRegs dst src) (modrmMod_modrmRegs _ _)
  rwa [modrmRm_modrmRegs, modrmReg_modrmRegs] at h

end X86Proofs
