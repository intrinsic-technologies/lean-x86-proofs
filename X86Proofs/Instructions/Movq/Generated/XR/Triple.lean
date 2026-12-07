import X86Proofs.Instructions.Movq.Generated.XR.Step
import X86Proofs.Instructions.Movq.Generated.XR.Encode
import X86Proofs.Program.Effect
import X86Proofs.Program.Compose

namespace X86Proofs

open X86 X86.Machine X86.UserProcess

variable {σ : Type} [PhysicalMemory σ]
  [translation : X86.Helpers.Translate_Linear_To_Physical.Semantics σ]
  [events : X86.Helpers.Handle_Vectored_Event.Semantics σ]

def movqXmmR64Effect {τ : Type} [PhysicalMemory τ] (p : BitVec 64) (len : Nat) (dst src : BitVec 5)
    (s : X86.State τ) : Effect :=
  let a := (Operand.reg src : Operand 64).read s
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.xmm dst : Operand 128), movdSpec 64 128 a⟩] }

@[simp] theorem movqXmmR64Effect_components {τ : Type} [PhysicalMemory τ] (p : BitVec 64) (len : Nat)
    (dst src : BitVec 5) (s : X86.State τ) :
    (movqXmmR64Effect p len dst src s).components = [.xmm dst, .rip] := rfl

theorem movq_xmm_r64_rex_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (rex : UInt8)
    (hr : RexWPrefix rex.toBitVec) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    StepEffect (σ := σ)
      (Sse2Pre p)
      (codeRange p ([0x66, rex, 0x0F, 0x6E, modrm]))
      (movqXmmR64Effect p 5 (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
        (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))) := by
  rintro s h hcode ⟨⟨hp, hsse⟩, hfeat⟩
  subst hp
  have hlow : s.RIP.toNat + 5 ≤ memoryLimit σ := by
    have := hcode.below (by simp) (by simp)
    simp only [List.length_cons, List.length_nil] at this
    omega
  have hc := scanContext_66_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have hstep := movq_xmm_r64_step s h hsse hfeat [0x66, rex]
    (by simp [scanPrefix_66, hr.rexPrefix.scanPrefix]) (by simp)
    (by rw [hc]; rfl) (by rw [hc]; rfl) (by rw [hc]; rfl)
    (by rw [hc]; rfl) (by rw [hc]; exact hr.rex_w s.DS) (by rw [hc]; rfl)
    (by rw [hc]; rfl)
    modrm hmod hcode.bytesAt hlow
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

theorem movq_xmm_r64_rex_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (rex : UInt8)
    (hr : RexWPrefix rex.toBitVec) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    StepExact (σ := σ)
      (Sse2Pre p)
      (codeRange p ([0x66, rex, 0x0F, 0x6E, modrm]))
      (movqXmmR64Effect p 5 (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
        (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))) :=
  StepExact.of_keeps (fun s h hcode hpre => by
    obtain ⟨⟨hp, hsse⟩, hfeat⟩ := hpre
    subst hp
    have hlow : s.RIP.toNat + 5 ≤ memoryLimit σ := by
      have := hcode.below (by simp) (by simp)
      simp only [List.length_cons, List.length_nil] at this
      omega
    have hc := scanContext_66_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
    exact ⟨_, movq_xmm_r64_step s h hsse hfeat [0x66, rex]
      (by simp [scanPrefix_66, hr.rexPrefix.scanPrefix]) (by simp)
      (by rw [hc]; rfl) (by rw [hc]; rfl) (by rw [hc]; rfl)
      (by rw [hc]; rfl) (by rw [hc]; exact hr.rex_w s.DS) (by rw [hc]; rfl)
      (by rw [hc]; rfl)
      modrm hmod hcode.bytesAt hlow, rfl⟩)
    (fun _ _ => by simp [movqXmmR64Effect_components, Component.isMem])

theorem movq_xmm_r64_rex_triple_of_bytes [Bindings]
    (p : BitVec 64) (rex : UInt8)
    (hr : RexWPrefix rex.toBitVec) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    Triple
      (Sse2Pre p)
      (codeRange p ([0x66, rex, 0x0F, 0x6E, modrm]))
      (Effect.post (movqXmmR64Effect p 5 (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
        (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)))) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [movqXmmR64Effect_components]; simp [Component.Covers]) _)
    (movq_xmm_r64_rex_effect_step p rex hr modrm hmod)

theorem movq_xmm_r64_triple [Bindings] (p : BitVec 64) (dst src : BitVec 4) :
    Triple (Sse2Pre p) (codeRange p (encodeMovqXmmR64 dst src))
      (Effect.post (movqXmmR64Effect p (encodeMovqXmmR64 dst src).length
        (dst.setWidth 5) (src.setWidth 5))) := by
  unfold encodeMovqXmmR64
  obtain ⟨rex, modrm, hbytes, hrex, hmod, hreg, hrm⟩ := encodeSseRegRegW_spec 0x6E dst src
  rw [hbytes, ← hreg, ← hrm]
  exact movq_xmm_r64_rex_triple_of_bytes p rex hrex modrm hmod

attribute [x86_compose] movqXmmR64Effect

@[x86_local] theorem movqXmmR64Effect_local {τ : Type} [PhysicalMemory τ] {p : BitVec 64} {len : Nat}
    {dst src : BitVec 5} : Effect.Local (σ := τ) (movqXmmR64Effect p len dst src) := by
  effect_local [movqXmmR64Effect]

end X86Proofs
