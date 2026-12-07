import X86Proofs.Instructions.Shufpd.Generated.XXI.Step
import X86Proofs.Instructions.Shufpd.Generated.XXI.Encode
import X86Proofs.Program.Effect
import X86Proofs.Program.Compose

namespace X86Proofs

open X86 X86.Machine X86.UserProcess

variable {σ : Type} [PhysicalMemory σ]
  [translation : X86.Helpers.Translate_Linear_To_Physical.Semantics σ]
  [events : X86.Helpers.Handle_Vectored_Event.Semantics σ]

def shufpdXmmXmmImm8Effect {τ : Type} [PhysicalMemory τ] (p : BitVec 64) (len : Nat) (dst src : BitVec 5) (imm : BitVec 8)
    (s : X86.State τ) : Effect :=
  let a := (Operand.xmm dst : Operand 128).read s
  let b := (Operand.xmm src : Operand 128).read s
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.xmm dst : Operand 128), shufpdSpec a b imm⟩] }

@[simp] theorem shufpdXmmXmmImm8Effect_components {τ : Type} [PhysicalMemory τ] (p : BitVec 64) (len : Nat) (dst src : BitVec 5)
    (imm : BitVec 8) (s : X86.State τ) :
    (shufpdXmmXmmImm8Effect p len dst src imm s).components = [.xmm dst, .rip] := rfl

theorem shufpd_xmm_xmm_imm8_effect_step [Bindings] [MemoryModel σ]
    (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (imm : BitVec 8) :
    StepEffect (σ := σ)
      (Sse2Pre p)
      (codeRange p (0x66 :: 0x0F :: 0xC6 :: modrm :: immBytes 8 imm))
      (shufpdXmmXmmImm8Effect p 5 (gprNumber 0 0 (modrmReg modrm))
        (gprNumber 0 0 (modrmRm modrm)) imm) := by

  rintro s h hcode ⟨⟨hp, hsse⟩, hfeat⟩
  subst hp
  have hlow : s.RIP.toNat + 5 ≤ memoryLimit σ := by
    have := hcode.below (by simp) (by simp)
    simp only [List.length_cons, immBytes_length] at this
    omega
  have hstep := shufpd_xmm_xmm_imm8_step s h hsse hfeat [0x66]
    (by simpa using scanPrefix_66) (by simp)
    rfl rfl rfl
    rfl rfl rfl
    modrm hmod imm hcode.bytesAt hlow
  dsimp only at hstep
  have hdst : gprNumber (scanContext s.DS (PrefixSegments.ofState s) [0x66]).rex_r4
      (scanContext s.DS (PrefixSegments.ofState s) [0x66]).rex_r3 (modrmReg modrm) =
      (gprNumber 0 0 (modrmReg modrm)) := rfl
  have hsrc : gprNumber (scanContext s.DS (PrefixSegments.ofState s) [0x66]).rex_b4
      (scanContext s.DS (PrefixSegments.ofState s) [0x66]).rex_b3 (modrmRm modrm) =
      (gprNumber 0 0 (modrmRm modrm)) := rfl
  rw [hdst, hsrc] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_writeResult_xmm h _ _ _ _,
    ⟨afterStep_writeResult_rip h _ _ _ _, ?_, trivial,
      AgreesExcept.afterStep_writeResult_xmm s _ _ _ _⟩⟩
  show Operand.read _ _ = _
  rw [Operand.read_afterStep_writeResult_xmm]

theorem shufpd_xmm_xmm_imm8_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (imm : BitVec 8) :
    StepExact (σ := σ) (Sse2Pre p) (codeRange p (0x66 :: 0x0F :: 0xC6 :: modrm :: immBytes 8 imm)) (shufpdXmmXmmImm8Effect p 5 (gprNumber 0 0 (modrmReg modrm))
        (gprNumber 0 0 (modrmRm modrm)) imm) := by
  apply StepExact.of_keeps
  ·
    rintro s h hcode ⟨⟨hp, hsse⟩, hfeat⟩
    subst hp
    have hlow : s.RIP.toNat + 5 ≤ memoryLimit σ := by
      have := hcode.below (by simp) (by simp)
      simp only [List.length_cons, immBytes_length] at this
      omega
    have hstep := shufpd_xmm_xmm_imm8_step s h hsse hfeat [0x66]
      (by simpa using scanPrefix_66) (by simp)
      rfl rfl rfl
      rfl rfl rfl
      modrm hmod imm hcode.bytesAt hlow
    dsimp only at hstep
    exact ⟨_, hstep, rfl⟩
  · intro s _
    simp [shufpdXmmXmmImm8Effect_components, Component.isMem]

theorem shufpd_xmm_xmm_imm8_triple_of_bytes [Bindings]
    (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (imm : BitVec 8) :
    Triple
      (Sse2Pre p)
      (codeRange p (0x66 :: 0x0F :: 0xC6 :: modrm :: immBytes 8 imm))
      (Effect.post (shufpdXmmXmmImm8Effect p 5 (gprNumber 0 0 (modrmReg modrm))
        (gprNumber 0 0 (modrmRm modrm)) imm)) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [shufpdXmmXmmImm8Effect_components]; simp [Component.Covers]) _)
    (shufpd_xmm_xmm_imm8_effect_step p modrm hmod imm)

theorem shufpd_xmm_xmm_imm8_rex_effect_step [Bindings] [MemoryModel σ]
    (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (imm : BitVec 8) :
    StepEffect (σ := σ)
      (Sse2Pre p)
      (codeRange p (0x66 :: rex :: 0x0F :: 0xC6 :: modrm :: immBytes 8 imm))
      (shufpdXmmXmmImm8Effect p 6 (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
        (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm) := by

  rintro s h hcode ⟨⟨hp, hsse⟩, hfeat⟩
  subst hp
  have hlow : s.RIP.toNat + 6 ≤ memoryLimit σ := by
    have := hcode.below (by simp) (by simp)
    simp only [List.length_cons, immBytes_length] at this
    omega
  have hc := scanContext_66_rex s.DS (PrefixSegments.ofState s) hr
  have hstep := shufpd_xmm_xmm_imm8_step s h hsse hfeat [0x66, rex]
    (by simp [scanPrefix_66, hr.scanPrefix]) (by simp)
    (by rw [hc]; rfl) (by rw [hc]; rfl) (by rw [hc]; rfl)
    (by rw [hc]; rfl) (by rw [hc]; rfl) (by rw [hc]; rfl)
    modrm hmod imm hcode.bytesAt hlow
  simp only [hc] at hstep
  have hdst : gprNumber (oszRexContext s.DS rex.toBitVec).rex_r4
      (oszRexContext s.DS rex.toBitVec).rex_r3 (modrmReg modrm) =
      (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)) := rfl
  have hsrc : gprNumber (oszRexContext s.DS rex.toBitVec).rex_b4
      (oszRexContext s.DS rex.toBitVec).rex_b3 (modrmRm modrm) =
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) := rfl
  rw [hdst, hsrc] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_writeResult_xmm h _ _ _ _,
    ⟨afterStep_writeResult_rip h _ _ _ _, ?_, trivial,
      AgreesExcept.afterStep_writeResult_xmm s _ _ _ _⟩⟩
  show Operand.read _ _ = _
  rw [Operand.read_afterStep_writeResult_xmm]

theorem shufpd_xmm_xmm_imm8_rex_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (imm : BitVec 8) :
    StepExact (σ := σ) (Sse2Pre p) (codeRange p (0x66 :: rex :: 0x0F :: 0xC6 :: modrm :: immBytes 8 imm)) (shufpdXmmXmmImm8Effect p 6 (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
        (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm) := by
  apply StepExact.of_keeps
  ·
    rintro s h hcode ⟨⟨hp, hsse⟩, hfeat⟩
    subst hp
    have hlow : s.RIP.toNat + 6 ≤ memoryLimit σ := by
      have := hcode.below (by simp) (by simp)
      simp only [List.length_cons, immBytes_length] at this
      omega
    have hc := scanContext_66_rex s.DS (PrefixSegments.ofState s) hr
    have hstep := shufpd_xmm_xmm_imm8_step s h hsse hfeat [0x66, rex]
      (by simp [scanPrefix_66, hr.scanPrefix]) (by simp)
      (by rw [hc]; rfl) (by rw [hc]; rfl) (by rw [hc]; rfl)
      (by rw [hc]; rfl) (by rw [hc]; rfl) (by rw [hc]; rfl)
      modrm hmod imm hcode.bytesAt hlow
    simp only [hc] at hstep
    exact ⟨_, hstep, rfl⟩
  · intro s _
    simp [shufpdXmmXmmImm8Effect_components, Component.isMem]

theorem shufpd_xmm_xmm_imm8_rex_triple_of_bytes [Bindings]
    (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (imm : BitVec 8) :
    Triple
      (Sse2Pre p)
      (codeRange p (0x66 :: rex :: 0x0F :: 0xC6 :: modrm :: immBytes 8 imm))
      (Effect.post (shufpdXmmXmmImm8Effect p 6 (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
        (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm)) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [shufpdXmmXmmImm8Effect_components]; simp [Component.Covers]) _)
    (shufpd_xmm_xmm_imm8_rex_effect_step p rex hr modrm hmod imm)

theorem shufpd_xmm_xmm_imm8_triple [Bindings] (p : BitVec 64) (dst src : BitVec 4)
    (imm : BitVec 8) :
    Triple (Sse2Pre p) (codeRange p (encodeShufpdXmmXmmImm8 dst src imm))
      (Effect.post (shufpdXmmXmmImm8Effect p (encodeShufpdXmmXmmImm8 dst src imm).length
        (dst.setWidth 5) (src.setWidth 5) imm)) := by
  unfold encodeShufpdXmmXmmImm8
  rcases encodeSseRegReg_spec 0xC6 dst src with ⟨modrm, hbytes, hmod, hdst, hsrc⟩ |
    ⟨rex, modrm, hbytes, hrex, hmod, hdst, hsrc⟩
  · rw [hbytes, ← hdst, ← hsrc]
    exact shufpd_xmm_xmm_imm8_triple_of_bytes p modrm hmod imm
  · rw [hbytes, ← hdst, ← hsrc]
    exact shufpd_xmm_xmm_imm8_rex_triple_of_bytes p rex hrex modrm hmod imm

attribute [x86_compose] shufpdXmmXmmImm8Effect

@[x86_local] theorem shufpdXmmXmmImm8Effect_local {τ : Type} [PhysicalMemory τ] {p : BitVec 64} {len : Nat} {dst : BitVec 5}
    {src : BitVec 5} {imm : BitVec 8} :
    Effect.Local (σ := τ) (shufpdXmmXmmImm8Effect p len dst src imm) := by
  effect_local [shufpdXmmXmmImm8Effect]

end X86Proofs
