
import X86Proofs.Instructions.Punpckhdq.Generated.XX.Step
import X86Proofs.Instructions.Punpckhdq.Generated.XX.Encode
import X86Proofs.Program.Effect
import X86Proofs.Program.Compose

namespace X86Proofs

open X86 X86.Machine X86.UserProcess

variable {σ : Type} [PhysicalMemory σ]
  [translation : X86.Helpers.Translate_Linear_To_Physical.Semantics σ]
  [events : X86.Helpers.Handle_Vectored_Event.Semantics σ]

def punpckhdqXmmXmmEffect {τ : Type} [PhysicalMemory τ] (p : BitVec 64) (len : Nat) (dst src : BitVec 5)
    (s : X86.State τ) : Effect :=
  let a := (Operand.xmm dst : Operand 128).read s
  let b := (Operand.xmm src : Operand 128).read s
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.xmm dst : Operand 128), punpckhSpec 32 a b⟩] }

@[simp] theorem punpckhdqXmmXmmEffect_components {τ : Type} [PhysicalMemory τ] (p : BitVec 64) (len : Nat)
    (dst src : BitVec 5) (s : X86.State τ) :
    (punpckhdqXmmXmmEffect p len dst src s).components = [.xmm dst, .rip] := rfl

theorem punpckhdq_xmm_xmm_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    StepEffect (σ := σ)
      (Sse2Pre p)
      (codeRange p ([0x66, 0x0F, 0x6A, modrm]))
      (punpckhdqXmmXmmEffect p 4 (gprNumber 0 0 (modrmReg modrm))
        (gprNumber 0 0 (modrmRm modrm))) := by
  rintro s h hcode ⟨⟨hp, hsse⟩, hfeat⟩
  subst hp
  have hlow : s.RIP.toNat + 4 ≤ memoryLimit σ := by
    have := hcode.below (by simp) (by simp)
    simp only [List.length_cons, List.length_nil] at this
    omega
  have hstep := punpckhdq_xmm_xmm_step s h hsse hfeat [0x66]
    (by simpa using scanPrefix_66) (by simp)
    rfl rfl rfl
    rfl rfl rfl modrm hmod hcode.bytesAt hlow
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
  simp only [Operand.read_afterFetches, Operand.read_beforeFetch]

theorem punpckhdq_xmm_xmm_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    StepExact (σ := σ)
      (Sse2Pre p)
      (codeRange p ([0x66, 0x0F, 0x6A, modrm]))
      (punpckhdqXmmXmmEffect p 4 (gprNumber 0 0 (modrmReg modrm))
        (gprNumber 0 0 (modrmRm modrm))) :=
  StepExact.of_keeps (fun s h hcode hpre => by
    obtain ⟨⟨hp, hsse⟩, hfeat⟩ := hpre
    subst hp
    have hlow : s.RIP.toNat + 4 ≤ memoryLimit σ := by
      have := hcode.below (by simp) (by simp)
      simp only [List.length_cons, List.length_nil] at this
      omega
    exact ⟨_, punpckhdq_xmm_xmm_step s h hsse hfeat [0x66]
      (by simpa using scanPrefix_66) (by simp)
      rfl rfl rfl
      rfl rfl rfl modrm hmod hcode.bytesAt hlow, rfl⟩)
    (fun _ _ => by simp [punpckhdqXmmXmmEffect_components, Component.isMem])

theorem punpckhdq_xmm_xmm_triple_of_bytes [Bindings]
    (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    Triple
      (Sse2Pre p)
      (codeRange p ([0x66, 0x0F, 0x6A, modrm]))
      (Effect.post (punpckhdqXmmXmmEffect p 4 (gprNumber 0 0 (modrmReg modrm))
        (gprNumber 0 0 (modrmRm modrm)))) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [punpckhdqXmmXmmEffect_components]; simp [Component.Covers]) _)
    (punpckhdq_xmm_xmm_effect_step p modrm hmod)

theorem punpckhdq_xmm_xmm_rex_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    StepEffect (σ := σ)
      (Sse2Pre p)
      (codeRange p ([0x66, rex, 0x0F, 0x6A, modrm]))
      (punpckhdqXmmXmmEffect p 5 (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
        (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))) := by
  rintro s h hcode ⟨⟨hp, hsse⟩, hfeat⟩
  subst hp
  have hlow : s.RIP.toNat + 5 ≤ memoryLimit σ := by
    have := hcode.below (by simp) (by simp)
    simp only [List.length_cons, List.length_nil] at this
    omega
  have hc := scanContext_66_rex s.DS (PrefixSegments.ofState s) hr
  have hstep := punpckhdq_xmm_xmm_step s h hsse hfeat [0x66, rex]
    (by simp [scanPrefix_66, hr.scanPrefix]) (by simp)
    (by rw [hc]; rfl) (by rw [hc]; rfl) (by rw [hc]; rfl)
    (by rw [hc]; rfl) (by rw [hc]; rfl) (by rw [hc]; rfl) modrm hmod hcode.bytesAt hlow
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
  simp only [Operand.read_afterFetches, Operand.read_beforeFetch]

theorem punpckhdq_xmm_xmm_rex_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    StepExact (σ := σ)
      (Sse2Pre p)
      (codeRange p ([0x66, rex, 0x0F, 0x6A, modrm]))
      (punpckhdqXmmXmmEffect p 5 (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
        (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))) :=
  StepExact.of_keeps (fun s h hcode hpre => by
    obtain ⟨⟨hp, hsse⟩, hfeat⟩ := hpre
    subst hp
    have hlow : s.RIP.toNat + 5 ≤ memoryLimit σ := by
      have := hcode.below (by simp) (by simp)
      simp only [List.length_cons, List.length_nil] at this
      omega
    have hc := scanContext_66_rex s.DS (PrefixSegments.ofState s) hr
    exact ⟨_, punpckhdq_xmm_xmm_step s h hsse hfeat [0x66, rex]
      (by simp [scanPrefix_66, hr.scanPrefix]) (by simp)
      (by rw [hc]; rfl) (by rw [hc]; rfl) (by rw [hc]; rfl)
      (by rw [hc]; rfl) (by rw [hc]; rfl) (by rw [hc]; rfl) modrm hmod hcode.bytesAt hlow, rfl⟩)
    (fun _ _ => by simp [punpckhdqXmmXmmEffect_components, Component.isMem])

theorem punpckhdq_xmm_xmm_rex_triple_of_bytes [Bindings]
    (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    Triple
      (Sse2Pre p)
      (codeRange p ([0x66, rex, 0x0F, 0x6A, modrm]))
      (Effect.post (punpckhdqXmmXmmEffect p 5 (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
        (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)))) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [punpckhdqXmmXmmEffect_components]; simp [Component.Covers]) _)
    (punpckhdq_xmm_xmm_rex_effect_step p rex hr modrm hmod)

theorem punpckhdq_xmm_xmm_triple [Bindings] (p : BitVec 64) (dst src : BitVec 4) :
    Triple (Sse2Pre p) (codeRange p (encodePunpckhdqXmmXmm dst src))
      (Effect.post (punpckhdqXmmXmmEffect p (encodePunpckhdqXmmXmm dst src).length
        (dst.setWidth 5) (src.setWidth 5))) := by
  unfold encodePunpckhdqXmmXmm
  rcases encodeSseRegReg_spec 0x6A dst src with ⟨modrm, hbytes, hmod, hdst, hsrc⟩ |
    ⟨rex, modrm, hbytes, hrex, hmod, hdst, hsrc⟩
  · rw [hbytes, ← hdst, ← hsrc]
    exact punpckhdq_xmm_xmm_triple_of_bytes p modrm hmod
  · rw [hbytes, ← hdst, ← hsrc]
    exact punpckhdq_xmm_xmm_rex_triple_of_bytes p rex hrex modrm hmod

attribute [x86_compose] punpckhdqXmmXmmEffect

@[x86_local] theorem punpckhdqXmmXmmEffect_local {τ : Type} [PhysicalMemory τ] {p : BitVec 64} {len : Nat} {dst : BitVec 5}
    {src : BitVec 5} :
    Effect.Local (σ := τ) (punpckhdqXmmXmmEffect p len dst src) := by
  effect_local [punpckhdqXmmXmmEffect]

end X86Proofs
