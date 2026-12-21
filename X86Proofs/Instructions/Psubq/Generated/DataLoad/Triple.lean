import X86Proofs.Instructions.Psubq.Generated.DataLoad.Step
import X86Proofs.Program.Effect
import X86Proofs.Program.Compose

namespace X86Proofs

open X86 X86.Machine X86.UserProcess

variable {σ : Type} [PhysicalMemory σ]
  [translation : X86.Helpers.Translate_Linear_To_Physical.Semantics σ]
  [events : X86.Helpers.Handle_Vectored_Event.Semantics σ]

def psubqXmmM128Effect {τ : Type} [PhysicalMemory τ] (p : BitVec 64) (len : Nat) (dst : BitVec 5)
    (am : AddrMode) (s : X86.State τ) : Effect :=
  let a := (Operand.xmm dst : Operand 128).read s
  let b := (Operand.mem (am.addr s (p + BitVec.ofNat 64 len)) : Operand 128).read s
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.xmm dst : Operand 128), psubSpec 64 a b⟩] }

@[simp] theorem psubqXmmM128Effect_components {τ : Type} [PhysicalMemory τ] (p : BitVec 64) (len : Nat)
    (dst : BitVec 5) (am : AddrMode) (s : X86.State τ) :
    (psubqXmmM128Effect p len dst am s).components = [.xmm dst, .rip] := rfl

theorem psubq_xmm_m128_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
    StepEffect (σ := σ)
      (DataSse2AlignedLoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length))))
      (codeRange p (0x66 :: 0x0F :: 0xFB :: am.modrm reg :: am.tail))
      (psubqXmmM128Effect p (4 + am.tail.length)
        (gprNumber 0 0 reg) am) := by
    intro s h hcode hpre
    have hp := hpre.rip
    subst hp
    have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ memoryLimit σ := by
      have := am.tail_length_le
      have := hcode.below (by simp) (by simp; omega)
      simp only [List.length_cons] at this
      omega
    have hstep := psubq_xmm_m128_step_data s h hpre.sse hpre.sse2 [0x66]
      (by simpa using scanPrefix_66) (by simp)
      rfl rfl rfl
      rfl rfl rfl
      rfl
      reg am hv (AddrContext.osz _ am hx hb)
      hcode.bytesAt hlow hpre.aligned hpre.read
    dsimp only at hstep
    have hdst : gprNumber (scanContext s.DS (PrefixSegments.ofState s) [0x66]).rex_r4
        (scanContext s.DS (PrefixSegments.ofState s) [0x66]).rex_r3 reg = (gprNumber 0 0 reg) := rfl
    rw [hdst] at hstep
    refine ⟨_, hstep, ReadyToStep.afterStep_load_xmm h _ _ _ _,
      ⟨afterStep_load_rip h _ _ _ _, ?_, trivial, AgreesExcept.afterStep_load_xmm s _ _ _ _⟩⟩
    show Operand.read _ _ = _
    rw [Operand.read_afterStep_load_xmm]
    simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    rfl

theorem psubq_xmm_m128_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
    StepExact (σ := σ)
      (DataSse2AlignedLoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length))))
      (codeRange p (0x66 :: 0x0F :: 0xFB :: am.modrm reg :: am.tail))
      (psubqXmmM128Effect p (4 + am.tail.length)
        (gprNumber 0 0 reg) am) :=
  StepExact.of_keeps (fun s h hcode hpre => by
    have hp := hpre.rip
    subst hp
    have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ memoryLimit σ := by
      have := am.tail_length_le
      have := hcode.below (by simp) (by simp; omega)
      simp only [List.length_cons] at this
      omega
    have hstep := psubq_xmm_m128_step_data s h hpre.sse hpre.sse2 [0x66]
      (by simpa using scanPrefix_66) (by simp)
      rfl rfl rfl
      rfl rfl rfl
      rfl
      reg am hv (AddrContext.osz _ am hx hb)
      hcode.bytesAt hlow hpre.aligned hpre.read
    dsimp only at hstep
    exact ⟨_, hstep, rfl⟩)
    (fun _ _ => by simp [psubqXmmM128Effect_components, Component.isMem])

theorem psubq_xmm_m128_rex_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepEffect (σ := σ)
      (DataSse2AlignedLoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (5 + am.tail.length))))
      (codeRange p (0x66 :: rex :: 0x0F :: 0xFB :: am.modrm reg :: am.tail))
      (psubqXmmM128Effect p (5 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am) := by
    intro s h hcode hpre
    have hc := scanContext_66_rex s.DS (PrefixSegments.ofState s) hr
    have hp := hpre.rip
    subst hp
    have hlow : s.RIP.toNat + (5 + am.tail.length) ≤ memoryLimit σ := by
      have := am.tail_length_le
      have := hcode.below (by simp) (by simp; omega)
      simp only [List.length_cons] at this
      omega
    have hstep := psubq_xmm_m128_step_data s h hpre.sse hpre.sse2 [0x66, rex]
      (by simp [scanPrefix_66, hr.scanPrefix]) (by simp)
      (by rw [hc]; rfl) (by rw [hc]; rfl) (by rw [hc]; rfl)
      (by rw [hc]; rfl) (by rw [hc]; rfl) (by rw [hc]; rfl)
      (by rw [hc]; rfl)
      reg am hv (by rw [hc]; exact AddrContext.oszRex _ _ am hx hb)
      hcode.bytesAt hlow hpre.aligned hpre.read
    dsimp only at hstep
    simp only [hc] at hstep
    have hdst : gprNumber (oszRexContext s.DS rex.toBitVec).rex_r4
        (oszRexContext s.DS rex.toBitVec).rex_r3 reg = (gprNumber 0 (rexR rex.toBitVec) reg) := rfl
    rw [hdst] at hstep
    refine ⟨_, hstep, ReadyToStep.afterStep_load_xmm h _ _ _ _,
      ⟨afterStep_load_rip h _ _ _ _, ?_, trivial, AgreesExcept.afterStep_load_xmm s _ _ _ _⟩⟩
    show Operand.read _ _ = _
    rw [Operand.read_afterStep_load_xmm]
    simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    rfl

theorem psubq_xmm_m128_rex_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepExact (σ := σ)
      (DataSse2AlignedLoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (5 + am.tail.length))))
      (codeRange p (0x66 :: rex :: 0x0F :: 0xFB :: am.modrm reg :: am.tail))
      (psubqXmmM128Effect p (5 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am) :=
  StepExact.of_keeps (fun s h hcode hpre => by
    have hc := scanContext_66_rex s.DS (PrefixSegments.ofState s) hr
    have hp := hpre.rip
    subst hp
    have hlow : s.RIP.toNat + (5 + am.tail.length) ≤ memoryLimit σ := by
      have := am.tail_length_le
      have := hcode.below (by simp) (by simp; omega)
      simp only [List.length_cons] at this
      omega
    have hstep := psubq_xmm_m128_step_data s h hpre.sse hpre.sse2 [0x66, rex]
      (by simp [scanPrefix_66, hr.scanPrefix]) (by simp)
      (by rw [hc]; rfl) (by rw [hc]; rfl) (by rw [hc]; rfl)
      (by rw [hc]; rfl) (by rw [hc]; rfl) (by rw [hc]; rfl)
      (by rw [hc]; rfl)
      reg am hv (by rw [hc]; exact AddrContext.oszRex _ _ am hx hb)
      hcode.bytesAt hlow hpre.aligned hpre.read
    dsimp only at hstep
    simp only [hc] at hstep
    exact ⟨_, hstep, rfl⟩)
    (fun _ _ => by simp [psubqXmmM128Effect_components, Component.isMem])

end X86Proofs
