import X86Proofs.Instructions.Movss.Generated.XXRev.Step
import X86Proofs.Instructions.Movss.Generated.XXRev.Encode
import X86Proofs.Program.Effect
import X86Proofs.Program.Compose

namespace X86Proofs

open X86 X86.Machine X86.UserProcess

variable {σ : Type} [PhysicalMemory σ]
  [translation : X86.Helpers.Translate_Linear_To_Physical.Semantics σ]
  [events : X86.Helpers.Handle_Vectored_Event.Semantics σ]

def movssXmmXmmRevEffect {τ : Type} [PhysicalMemory τ] (p : BitVec 64) (len : Nat) (dst src : BitVec 5) (s : X86.State τ) :
    Effect :=
  let a := (Operand.xmm dst : Operand 128).read s
  let b := (Operand.xmm src : Operand 128).read s
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.xmm dst : Operand 128), movsRegSpec 32 a b⟩] }

@[simp] theorem movssXmmXmmRevEffect_components {τ : Type} [PhysicalMemory τ] (p : BitVec 64) (len : Nat) (dst src : BitVec 5)
    (s : X86.State τ) : (movssXmmXmmRevEffect p len dst src s).components = [.xmm dst, .rip] := rfl
theorem movss_xmm_xmm_rev_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    StepEffect (σ := σ)
      (SsePre p)
      (codeRange p ([0xF3, 0x0F, 0x11, modrm]))
      (movssXmmXmmRevEffect p 4 (gprNumber 0 0 (modrmRm modrm))
        (gprNumber 0 0 (modrmReg modrm))) := by
  intro s h hcode hpre
  have hp := hpre.rip
  subst hp
  have hlow : s.RIP.toNat + 4 ≤ memoryLimit σ := by
    have := hcode.below (by simp) (by simp)
    simp only [List.length_cons, List.length_nil] at this
    omega
  have hstep := movss_xmm_xmm_rev_step s h hpre.sse hpre.sse.feature [0xF3]
    (by simpa using scanPrefix_f3) (by simp)
    rfl rfl rfl
    rfl rfl
    modrm hmod hcode.bytesAt hlow
  dsimp only at hstep
  have hdst : gprNumber (scanContext s.DS (PrefixSegments.ofState s) [0xF3]).rex_b4
      (scanContext s.DS (PrefixSegments.ofState s) [0xF3]).rex_b3 (modrmRm modrm) =
      (gprNumber 0 0 (modrmRm modrm)) := rfl
  have hsrc : gprNumber (scanContext s.DS (PrefixSegments.ofState s) [0xF3]).rex_r4
      (scanContext s.DS (PrefixSegments.ofState s) [0xF3]).rex_r3 (modrmReg modrm) =
      (gprNumber 0 0 (modrmReg modrm)) := rfl
  rw [hdst, hsrc] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_writeResult_xmm h _ _ _ _,
    ⟨afterStep_writeResult_rip h _ _ _ _, ?_, trivial,
      AgreesExcept.afterStep_writeResult_xmm s _ _ _ _⟩⟩
  show Operand.read _ _ = _
  rw [Operand.read_afterStep_writeResult_xmm]
  simp only [Operand.read_afterFetches, Operand.read_beforeFetch]

theorem movss_xmm_xmm_rev_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    StepExact (σ := σ) (SsePre p) (codeRange p ([0xF3, 0x0F, 0x11, modrm])) (movssXmmXmmRevEffect p 4 (gprNumber 0 0 (modrmRm modrm))
        (gprNumber 0 0 (modrmReg modrm))) :=
  StepExact.of_keeps (fun s h hcode hpre => by
    have hp := hpre.rip
    subst hp
    have hlow : s.RIP.toNat + 4 ≤ memoryLimit σ := by
      have := hcode.below (by simp) (by simp)
      simpa using this
    exact ⟨_, movss_xmm_xmm_rev_step s h hpre.sse hpre.sse.feature [0xF3]
      (by simpa using scanPrefix_f3) (by simp)
      rfl rfl rfl rfl rfl modrm hmod hcode.bytesAt hlow, rfl⟩)
    (fun _ _ => by simp [movssXmmXmmRevEffect_components, Component.isMem])

theorem movss_xmm_xmm_rev_triple_of_bytes [Bindings]
    (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    Triple
      (SsePre p)
      (codeRange p ([0xF3, 0x0F, 0x11, modrm]))
      (Effect.post (movssXmmXmmRevEffect p 4 (gprNumber 0 0 (modrmRm modrm))
        (gprNumber 0 0 (modrmReg modrm)))) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [movssXmmXmmRevEffect_components]; simp [Component.Covers]) _)
    (movss_xmm_xmm_rev_effect_step p modrm hmod)
theorem movss_xmm_xmm_rev_rex_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    StepEffect (σ := σ)
      (SsePre p)
      (codeRange p ([0xF3, rex, 0x0F, 0x11, modrm]))
      (movssXmmXmmRevEffect p 5 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
        (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))) := by
  intro s h hcode hpre
  have hp := hpre.rip
  subst hp
  have hlow : s.RIP.toNat + 5 ≤ memoryLimit σ := by
    have := hcode.below (by simp) (by simp)
    simp only [List.length_cons, List.length_nil] at this
    omega
  have hc := scanContext_f3_rex s.DS (PrefixSegments.ofState s) hr
  have hstep := movss_xmm_xmm_rev_step s h hpre.sse hpre.sse.feature [0xF3, rex]
    (by simp [scanPrefix_f3, hr.scanPrefix]) (by simp)
    (by rw [hc]; rfl) (by rw [hc]; rfl) (by rw [hc]; rfl)
    (by rw [hc]; rfl) (by rw [hc]; rfl)
    modrm hmod hcode.bytesAt hlow
  simp only [hc] at hstep
  have hdst : gprNumber (repRexContext s.DS rex.toBitVec).rex_b4
      (repRexContext s.DS rex.toBitVec).rex_b3 (modrmRm modrm) =
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) := rfl
  have hsrc : gprNumber (repRexContext s.DS rex.toBitVec).rex_r4
      (repRexContext s.DS rex.toBitVec).rex_r3 (modrmReg modrm) =
      (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)) := rfl
  rw [hdst, hsrc] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_writeResult_xmm h _ _ _ _,
    ⟨afterStep_writeResult_rip h _ _ _ _, ?_, trivial,
      AgreesExcept.afterStep_writeResult_xmm s _ _ _ _⟩⟩
  show Operand.read _ _ = _
  rw [Operand.read_afterStep_writeResult_xmm]
  simp only [Operand.read_afterFetches, Operand.read_beforeFetch]

theorem movss_xmm_xmm_rev_rex_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    StepExact (σ := σ) (SsePre p) (codeRange p ([0xF3, rex, 0x0F, 0x11, modrm])) (movssXmmXmmRevEffect p 5 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
        (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))) :=
  StepExact.of_keeps (fun s h hcode hpre => by
    have hp := hpre.rip
    subst hp
    have hlow : s.RIP.toNat + 5 ≤ memoryLimit σ := by
      have := hcode.below (by simp) (by simp)
      simpa using this
    have hc := scanContext_f3_rex s.DS (PrefixSegments.ofState s) hr
    exact ⟨_, movss_xmm_xmm_rev_step s h hpre.sse hpre.sse.feature [0xF3, rex]
      (by simp [scanPrefix_f3, hr.scanPrefix]) (by simp)
      (by rw [hc]; rfl) (by rw [hc]; rfl) (by rw [hc]; rfl) (by rw [hc]; rfl) (by rw [hc]; rfl) modrm hmod hcode.bytesAt hlow, rfl⟩)
    (fun _ _ => by simp [movssXmmXmmRevEffect_components, Component.isMem])

theorem movss_xmm_xmm_rev_rex_triple_of_bytes [Bindings]
    (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    Triple
      (SsePre p)
      (codeRange p ([0xF3, rex, 0x0F, 0x11, modrm]))
      (Effect.post (movssXmmXmmRevEffect p 5 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
        (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)))) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [movssXmmXmmRevEffect_components]; simp [Component.Covers]) _)
    (movss_xmm_xmm_rev_rex_effect_step p rex hr modrm hmod)

theorem movss_xmm_xmm_rev_triple [Bindings] (p : BitVec 64) (dst src : BitVec 4) :
    Triple (SsePre p) (codeRange p (encodeMovssXmmXmmRev dst src))
      (Effect.post (movssXmmXmmRevEffect p (encodeMovssXmmXmmRev dst src).length
        (dst.setWidth 5) (src.setWidth 5))) := by
  unfold encodeMovssXmmXmmRev
  rcases encodeSseRegReg_spec 0x11 src dst with ⟨modrm, hbytes, hmod, hreg, hrm⟩ |
    ⟨rex, modrm, hbytes, hrex, hmod, hreg, hrm⟩
  · rw [hbytes, ← hrm, ← hreg]
    exact movss_xmm_xmm_rev_triple_of_bytes p modrm hmod
  · rw [hbytes, ← hrm, ← hreg]
    exact movss_xmm_xmm_rev_rex_triple_of_bytes p rex hrex modrm hmod

attribute [x86_compose] movssXmmXmmRevEffect

@[x86_local] theorem movssXmmXmmRevEffect_local {p : BitVec 64} {len : Nat} {dst src : BitVec 5} {τ : Type} [PhysicalMemory τ] :
    Effect.Local (σ := τ) (movssXmmXmmRevEffect p len dst src) := by
  effect_local [movssXmmXmmRevEffect]

end X86Proofs
