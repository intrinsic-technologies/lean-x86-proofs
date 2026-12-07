import X86Proofs.Instructions.Xchg.Generated.RR.Step
import X86Proofs.Instructions.Xchg.Generated.RR.Encode
import X86Proofs.Program.Compose

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {τ : Type} [PhysicalMemory τ] {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

def xchgR64R64Effect (p : BitVec 64) (len : Nat) (dst src : BitVec 5) (s : X86.State τ) :
    Effect :=
  let a := (Operand.reg dst : Operand 64).read s
  let b := (Operand.reg src : Operand 64).read s
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.reg src : Operand 64),
        a⟩,
      ⟨(Operand.reg dst : Operand 64), b⟩] }

@[simp] theorem xchgR64R64Effect_components (p : BitVec 64) (len : Nat) (dst src : BitVec 5)
    (s : X86.State τ) :
    (xchgR64R64Effect p len dst src s).components = [.reg src, .reg dst, .rip] := rfl

def xchgR32R32Effect (p : BitVec 64) (len : Nat) (dst src : BitVec 5) (s : X86.State τ) :
    Effect :=
  let a := (Operand.reg dst : Operand 32).read s
  let b := (Operand.reg src : Operand 32).read s
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.reg src : Operand 64),
        (a).setWidth 64⟩,
      ⟨(Operand.reg dst : Operand 64), (b).setWidth 64⟩] }

@[simp] theorem xchgR32R32Effect_components (p : BitVec 64) (len : Nat) (dst src : BitVec 5)
    (s : X86.State τ) :
    (xchgR32R32Effect p len dst src s).components = [.reg src, .reg dst, .rip] := rfl

def xchgR16R16Effect (p : BitVec 64) (len : Nat) (dst src : BitVec 5) (s : X86.State τ) :
    Effect :=
  let a := (Operand.reg dst : Operand 16).read s
  let b := (Operand.reg src : Operand 16).read s
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.reg src : Operand 64),
        mergeGPR 16 (a) ((Operand.reg src : Operand 64).read s)⟩,
      ⟨(Operand.reg dst : Operand 64), mergeGPR 16 (b) ((Operand.reg dst : Operand 64).read s)⟩] }

@[simp] theorem xchgR16R16Effect_components (p : BitVec 64) (len : Nat) (dst src : BitVec 5)
    (s : X86.State τ) :
    (xchgR16R16Effect p len dst src s).components = [.reg src, .reg dst, .rip] := rfl

theorem xchg_r64_r64_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    StepEffect (σ := σ) (fun s => s.RIP = p)
      (codeRange p ([rex, 0x87, modrm]))
      (xchgR64R64Effect p 3 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
        (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))) := by
  have hr := hrex.rexPrefix
  rintro s h hcode hp
  subst hp
  have hlow : s.RIP.toNat + 3 ≤ memoryLimit σ := by
    have := hcode.below (by simp) (by simp)
    simp only [List.length_cons, List.length_nil] at this
    omega
  have hstep := xchg_r_r_step s h [rex] (by simpa using hr.scanPrefix)
    (by simp) 64 (.inl rfl)
    (by rw [scanContext_rex _ _ hr]; exact hrex.operand_size s.DS)
    (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl) modrm hmod
    hcode.bytesAt hlow
  simp only [scanContext_rex _ _ hr] at hstep
  have hdst : gprNumber (rexContext s.DS rex.toBitVec).rex_b4
      (rexContext s.DS rex.toBitVec).rex_b3 (modrmRm modrm) =
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) := rfl
  have hsrc : gprNumber (rexContext s.DS rex.toBitVec).rex_r4
      (rexContext s.DS rex.toBitVec).rex_r3 (modrmReg modrm) =
      (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)) := rfl
  rw [hdst, hsrc] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_writeResultPair h _ _ _ _ _ _,
    ⟨afterStep_writeResultPair_rip h _ _ _ _ _ _, ?_, trivial,
      AgreesExcept.afterStep_writeResultPair s _ _ _ _ _ _⟩⟩
  show Operand.read _ _ = _ ∧ Operand.read _ _ = _
  rw [Operand.read_afterStep, Operand.read_afterStep]
  by_cases heq : (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)) =
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
  · rw [heq, Operand.read_writeResultPair_same (by decide)]
    simp only [xchgSpec, Operand.read_afterFetches, Operand.read_beforeFetch, mergeGPR_64, and_self]
  · rw [Operand.read_writeResultPair_fst _ heq, Operand.read_writeResultPair_snd _ heq]
    simp only [xchgSpec, Operand.read_afterFetches, Operand.read_beforeFetch, mergeGPR_64, and_self]

theorem xchg_r64_r64_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    StepExact (σ := σ) (fun s => s.RIP = p)
      (codeRange p ([rex, 0x87, modrm]))
      (xchgR64R64Effect p 3 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
        (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))) := by
  have hr := hrex.rexPrefix
  refine StepExact.of_keeps (fun s h hcode hpre => ?_) (fun _ _ => by simp [Component.isMem])
  have hp := hpre
  subst hp
  have hlow : s.RIP.toNat + 3 ≤ memoryLimit σ := by
    have := hcode.below (by simp) (by simp)
    simp only [List.length_cons, List.length_nil] at this
    omega
  have hstep := xchg_r_r_step s h [rex] (by simpa using hr.scanPrefix)
    (by simp) 64 (.inl rfl)
    (by rw [scanContext_rex _ _ hr]; exact hrex.operand_size s.DS)
    (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl) modrm hmod
    hcode.bytesAt hlow
  simp only [scanContext_rex _ _ hr] at hstep
  exact ⟨_, hstep, rfl⟩

theorem xchg_r64_r64_triple_of_bytes [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    Triple (fun s => s.RIP = p)
      (codeRange p ([rex, 0x87, modrm]))
      (Effect.post (xchgR64R64Effect p 3 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
        (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)))) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [xchgR64R64Effect_components]; simp [Component.Covers]) _)
    (xchg_r64_r64_effect_step p rex hrex modrm hmod)

theorem xchg_r32_r32_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    StepEffect (σ := σ) (fun s => s.RIP = p)
      (codeRange p ([0x87, modrm]))
      (xchgR32R32Effect p 2 (gprNumber 0 0 (modrmRm modrm))
        (gprNumber 0 0 (modrmReg modrm))) := by
  rintro s h hcode hp
  subst hp
  have hlow : s.RIP.toNat + 2 ≤ memoryLimit σ := by
    have := hcode.below (by simp) (by simp)
    simp only [List.length_cons, List.length_nil] at this
    omega
  have hstep := xchg_r_r_step s h [] (by simp)
    (by simp) 32 (.inr rfl)
    (by exact rfl)
    (by rfl) (by rfl) modrm hmod
    hcode.bytesAt hlow
  dsimp only at hstep
  have hdst : gprNumber (scanContext s.DS (PrefixSegments.ofState s) []).rex_b4
      (scanContext s.DS (PrefixSegments.ofState s) []).rex_b3 (modrmRm modrm) =
      (gprNumber 0 0 (modrmRm modrm)) := rfl
  have hsrc : gprNumber (scanContext s.DS (PrefixSegments.ofState s) []).rex_r4
      (scanContext s.DS (PrefixSegments.ofState s) []).rex_r3 (modrmReg modrm) =
      (gprNumber 0 0 (modrmReg modrm)) := rfl
  rw [hdst, hsrc] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_writeResultPair h _ _ _ _ _ _,
    ⟨afterStep_writeResultPair_rip h _ _ _ _ _ _, ?_, trivial,
      AgreesExcept.afterStep_writeResultPair s _ _ _ _ _ _⟩⟩
  show Operand.read _ _ = _ ∧ Operand.read _ _ = _
  rw [Operand.read_afterStep, Operand.read_afterStep]
  by_cases heq : (gprNumber 0 0 (modrmReg modrm)) =
      (gprNumber 0 0 (modrmRm modrm))
  · rw [heq, Operand.read_writeResultPair_same (by decide)]
    simp only [xchgSpec, Operand.read_afterFetches, Operand.read_beforeFetch, mergeGPR_32, and_self]
  · rw [Operand.read_writeResultPair_fst _ heq, Operand.read_writeResultPair_snd _ heq]
    simp only [xchgSpec, Operand.read_afterFetches, Operand.read_beforeFetch, mergeGPR_32, and_self]

theorem xchg_r32_r32_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    StepExact (σ := σ) (fun s => s.RIP = p)
      (codeRange p ([0x87, modrm]))
      (xchgR32R32Effect p 2 (gprNumber 0 0 (modrmRm modrm))
        (gprNumber 0 0 (modrmReg modrm))) := by
  refine StepExact.of_keeps (fun s h hcode hpre => ?_) (fun _ _ => by simp [Component.isMem])
  have hp := hpre
  subst hp
  have hlow : s.RIP.toNat + 2 ≤ memoryLimit σ := by
    have := hcode.below (by simp) (by simp)
    simp only [List.length_cons, List.length_nil] at this
    omega
  have hstep := xchg_r_r_step s h [] (by simp)
    (by simp) 32 (.inr rfl)
    (by exact rfl)
    (by rfl) (by rfl) modrm hmod
    hcode.bytesAt hlow
  dsimp only at hstep
  exact ⟨_, hstep, rfl⟩

theorem xchg_r32_r32_triple_of_bytes [Bindings] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    Triple (fun s => s.RIP = p)
      (codeRange p ([0x87, modrm]))
      (Effect.post (xchgR32R32Effect p 2 (gprNumber 0 0 (modrmRm modrm))
        (gprNumber 0 0 (modrmReg modrm)))) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [xchgR32R32Effect_components]; simp [Component.Covers]) _)
    (xchg_r32_r32_effect_step p modrm hmod)

theorem xchg_r32_r32_rex_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    StepEffect (σ := σ) (fun s => s.RIP = p)
      (codeRange p ([rex, 0x87, modrm]))
      (xchgR32R32Effect p 3 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
        (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))) := by
  have hr := hrex.rexPrefix
  rintro s h hcode hp
  subst hp
  have hlow : s.RIP.toNat + 3 ≤ memoryLimit σ := by
    have := hcode.below (by simp) (by simp)
    simp only [List.length_cons, List.length_nil] at this
    omega
  have hstep := xchg_r_r_step s h [rex] (by simpa using hr.scanPrefix)
    (by simp) 32 (.inr rfl)
    (by rw [scanContext_rex _ _ hr]; exact hrex.operand_size s.DS)
    (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl) modrm hmod
    hcode.bytesAt hlow
  simp only [scanContext_rex _ _ hr] at hstep
  have hdst : gprNumber (rexContext s.DS rex.toBitVec).rex_b4
      (rexContext s.DS rex.toBitVec).rex_b3 (modrmRm modrm) =
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) := rfl
  have hsrc : gprNumber (rexContext s.DS rex.toBitVec).rex_r4
      (rexContext s.DS rex.toBitVec).rex_r3 (modrmReg modrm) =
      (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)) := rfl
  rw [hdst, hsrc] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_writeResultPair h _ _ _ _ _ _,
    ⟨afterStep_writeResultPair_rip h _ _ _ _ _ _, ?_, trivial,
      AgreesExcept.afterStep_writeResultPair s _ _ _ _ _ _⟩⟩
  show Operand.read _ _ = _ ∧ Operand.read _ _ = _
  rw [Operand.read_afterStep, Operand.read_afterStep]
  by_cases heq : (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)) =
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
  · rw [heq, Operand.read_writeResultPair_same (by decide)]
    simp only [xchgSpec, Operand.read_afterFetches, Operand.read_beforeFetch, mergeGPR_32, and_self]
  · rw [Operand.read_writeResultPair_fst _ heq, Operand.read_writeResultPair_snd _ heq]
    simp only [xchgSpec, Operand.read_afterFetches, Operand.read_beforeFetch, mergeGPR_32, and_self]

theorem xchg_r32_r32_rex_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    StepExact (σ := σ) (fun s => s.RIP = p)
      (codeRange p ([rex, 0x87, modrm]))
      (xchgR32R32Effect p 3 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
        (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))) := by
  have hr := hrex.rexPrefix
  refine StepExact.of_keeps (fun s h hcode hpre => ?_) (fun _ _ => by simp [Component.isMem])
  have hp := hpre
  subst hp
  have hlow : s.RIP.toNat + 3 ≤ memoryLimit σ := by
    have := hcode.below (by simp) (by simp)
    simp only [List.length_cons, List.length_nil] at this
    omega
  have hstep := xchg_r_r_step s h [rex] (by simpa using hr.scanPrefix)
    (by simp) 32 (.inr rfl)
    (by rw [scanContext_rex _ _ hr]; exact hrex.operand_size s.DS)
    (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl) modrm hmod
    hcode.bytesAt hlow
  simp only [scanContext_rex _ _ hr] at hstep
  exact ⟨_, hstep, rfl⟩

theorem xchg_r32_r32_rex_triple_of_bytes [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    Triple (fun s => s.RIP = p)
      (codeRange p ([rex, 0x87, modrm]))
      (Effect.post (xchgR32R32Effect p 3 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
        (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)))) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [xchgR32R32Effect_components]; simp [Component.Covers]) _)
    (xchg_r32_r32_rex_effect_step p rex hrex modrm hmod)

theorem xchg_r16_r16_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    StepEffect (σ := σ) (fun s => s.RIP = p)
      (codeRange p ([0x66, 0x87, modrm]))
      (xchgR16R16Effect p 3 (gprNumber 0 0 (modrmRm modrm))
        (gprNumber 0 0 (modrmReg modrm))) := by
  rintro s h hcode hp
  subst hp
  have hlow : s.RIP.toNat + 3 ≤ memoryLimit σ := by
    have := hcode.below (by simp) (by simp)
    simp only [List.length_cons, List.length_nil] at this
    omega
  have hstep := xchg_r16_r16_step s h [0x66] (by simpa using scanPrefix_66)
    (by simp)
    (by exact rfl)
    (by rfl) (by rfl) modrm hmod
    hcode.bytesAt hlow
  dsimp only at hstep
  have hdst : gprNumber (scanContext s.DS (PrefixSegments.ofState s) [0x66]).rex_b4
      (scanContext s.DS (PrefixSegments.ofState s) [0x66]).rex_b3 (modrmRm modrm) =
      (gprNumber 0 0 (modrmRm modrm)) := rfl
  have hsrc : gprNumber (scanContext s.DS (PrefixSegments.ofState s) [0x66]).rex_r4
      (scanContext s.DS (PrefixSegments.ofState s) [0x66]).rex_r3 (modrmReg modrm) =
      (gprNumber 0 0 (modrmReg modrm)) := rfl
  rw [hdst, hsrc] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_writeResultPair h _ _ _ _ _ _,
    ⟨afterStep_writeResultPair_rip h _ _ _ _ _ _, ?_, trivial,
      AgreesExcept.afterStep_writeResultPair s _ _ _ _ _ _⟩⟩
  show Operand.read _ _ = _ ∧ Operand.read _ _ = _
  rw [Operand.read_afterStep, Operand.read_afterStep]
  by_cases heq : (gprNumber 0 0 (modrmReg modrm)) =
      (gprNumber 0 0 (modrmRm modrm))
  · rw [heq, Operand.read_writeResultPair_same (by decide)]
    simp only [xchgSpec, Operand.read_afterFetches, Operand.read_beforeFetch, and_self]
  · rw [Operand.read_writeResultPair_fst _ heq, Operand.read_writeResultPair_snd _ heq]
    simp only [xchgSpec, Operand.read_afterFetches, Operand.read_beforeFetch, and_self]

theorem xchg_r16_r16_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    StepExact (σ := σ) (fun s => s.RIP = p)
      (codeRange p ([0x66, 0x87, modrm]))
      (xchgR16R16Effect p 3 (gprNumber 0 0 (modrmRm modrm))
        (gprNumber 0 0 (modrmReg modrm))) := by
  refine StepExact.of_keeps (fun s h hcode hpre => ?_) (fun _ _ => by simp [Component.isMem])
  have hp := hpre
  subst hp
  have hlow : s.RIP.toNat + 3 ≤ memoryLimit σ := by
    have := hcode.below (by simp) (by simp)
    simp only [List.length_cons, List.length_nil] at this
    omega
  have hstep := xchg_r16_r16_step s h [0x66] (by simpa using scanPrefix_66)
    (by simp)
    (by exact rfl)
    (by rfl) (by rfl) modrm hmod
    hcode.bytesAt hlow
  dsimp only at hstep
  exact ⟨_, hstep, rfl⟩

theorem xchg_r16_r16_triple_of_bytes [Bindings] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    Triple (fun s => s.RIP = p)
      (codeRange p ([0x66, 0x87, modrm]))
      (Effect.post (xchgR16R16Effect p 3 (gprNumber 0 0 (modrmRm modrm))
        (gprNumber 0 0 (modrmReg modrm)))) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [xchgR16R16Effect_components]; simp [Component.Covers]) _)
    (xchg_r16_r16_effect_step p modrm hmod)

theorem xchg_r16_r16_rex_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    StepEffect (σ := σ) (fun s => s.RIP = p)
      (codeRange p ([0x66, rex, 0x87, modrm]))
      (xchgR16R16Effect p 4 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
        (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))) := by
  have hr := hrex.rexPrefix
  rintro s h hcode hp
  subst hp
  have hlow : s.RIP.toNat + 4 ≤ memoryLimit σ := by
    have := hcode.below (by simp) (by simp)
    simp only [List.length_cons, List.length_nil] at this
    omega
  have hstep := xchg_r16_r16_step s h [0x66, rex] (by simp [scanPrefix_66, hr.scanPrefix])
    (by simp)
    (by rw [scanContext_66_rex _ _ hr]; exact hrex.operand_size_osz s.DS)
    (by rw [scanContext_66_rex _ _ hr]; rfl) (by rw [scanContext_66_rex _ _ hr]; rfl) modrm hmod
    hcode.bytesAt hlow
  simp only [scanContext_66_rex _ _ hr] at hstep
  have hdst : gprNumber (oszRexContext s.DS rex.toBitVec).rex_b4
      (oszRexContext s.DS rex.toBitVec).rex_b3 (modrmRm modrm) =
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) := rfl
  have hsrc : gprNumber (oszRexContext s.DS rex.toBitVec).rex_r4
      (oszRexContext s.DS rex.toBitVec).rex_r3 (modrmReg modrm) =
      (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)) := rfl
  rw [hdst, hsrc] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_writeResultPair h _ _ _ _ _ _,
    ⟨afterStep_writeResultPair_rip h _ _ _ _ _ _, ?_, trivial,
      AgreesExcept.afterStep_writeResultPair s _ _ _ _ _ _⟩⟩
  show Operand.read _ _ = _ ∧ Operand.read _ _ = _
  rw [Operand.read_afterStep, Operand.read_afterStep]
  by_cases heq : (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)) =
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
  · rw [heq, Operand.read_writeResultPair_same (by decide)]
    simp only [xchgSpec, Operand.read_afterFetches, Operand.read_beforeFetch, and_self]
  · rw [Operand.read_writeResultPair_fst _ heq, Operand.read_writeResultPair_snd _ heq]
    simp only [xchgSpec, Operand.read_afterFetches, Operand.read_beforeFetch, and_self]

theorem xchg_r16_r16_rex_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    StepExact (σ := σ) (fun s => s.RIP = p)
      (codeRange p ([0x66, rex, 0x87, modrm]))
      (xchgR16R16Effect p 4 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
        (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))) := by
  have hr := hrex.rexPrefix
  refine StepExact.of_keeps (fun s h hcode hpre => ?_) (fun _ _ => by simp [Component.isMem])
  have hp := hpre
  subst hp
  have hlow : s.RIP.toNat + 4 ≤ memoryLimit σ := by
    have := hcode.below (by simp) (by simp)
    simp only [List.length_cons, List.length_nil] at this
    omega
  have hstep := xchg_r16_r16_step s h [0x66, rex] (by simp [scanPrefix_66, hr.scanPrefix])
    (by simp)
    (by rw [scanContext_66_rex _ _ hr]; exact hrex.operand_size_osz s.DS)
    (by rw [scanContext_66_rex _ _ hr]; rfl) (by rw [scanContext_66_rex _ _ hr]; rfl) modrm hmod
    hcode.bytesAt hlow
  simp only [scanContext_66_rex _ _ hr] at hstep
  exact ⟨_, hstep, rfl⟩

theorem xchg_r16_r16_rex_triple_of_bytes [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    Triple (fun s => s.RIP = p)
      (codeRange p ([0x66, rex, 0x87, modrm]))
      (Effect.post (xchgR16R16Effect p 4 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
        (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)))) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [xchgR16R16Effect_components]; simp [Component.Covers]) _)
    (xchg_r16_r16_rex_effect_step p rex hrex modrm hmod)

theorem xchg_r64_r64_triple [Bindings] (p : BitVec 64) (dst src : BitVec 4) :
    Triple (fun s => s.RIP = p)
      (codeRange p (encodeXchgR64R64 dst src))
      (Effect.post (xchgR64R64Effect p (encodeXchgR64R64 dst src).length (dst.setWidth 5)
        (src.setWidth 5))) := by
  obtain ⟨rex, modrm, hbytes, hrex, hmod, hdst, hsrc⟩ := encodeXchgR64R64_spec dst src
  rw [hbytes, ← hdst, ← hsrc]
  exact xchg_r64_r64_triple_of_bytes p rex hrex modrm hmod

theorem xchg_r32_r32_triple [Bindings] (p : BitVec 64) (dst src : BitVec 4) :
    Triple (fun s => s.RIP = p)
      (codeRange p (encodeXchgR32R32 dst src))
      (Effect.post (xchgR32R32Effect p (encodeXchgR32R32 dst src).length (dst.setWidth 5)
        (src.setWidth 5))) := by
  rcases encodeXchgR32R32_spec dst src with ⟨modrm, hbytes, hmod, hdst, hsrc⟩ |
    ⟨rex, modrm, hbytes, hrex, hmod, hdst, hsrc⟩
  · rw [hbytes, ← hdst, ← hsrc]
    exact xchg_r32_r32_triple_of_bytes p modrm hmod
  · rw [hbytes, ← hdst, ← hsrc]
    exact xchg_r32_r32_rex_triple_of_bytes p rex hrex modrm hmod

theorem xchg_r16_r16_triple [Bindings] (p : BitVec 64) (dst src : BitVec 4) :
    Triple (fun s => s.RIP = p)
      (codeRange p (encodeXchgR16R16 dst src))
      (Effect.post (xchgR16R16Effect p (encodeXchgR16R16 dst src).length (dst.setWidth 5)
        (src.setWidth 5))) := by
  rcases encodeXchgR16R16_spec dst src with ⟨modrm, hbytes, hmod, hdst, hsrc⟩ |
    ⟨rex, modrm, hbytes, hrex, hmod, hdst, hsrc⟩
  · rw [hbytes, ← hdst, ← hsrc]
    exact xchg_r16_r16_triple_of_bytes p modrm hmod
  · rw [hbytes, ← hdst, ← hsrc]
    exact xchg_r16_r16_rex_triple_of_bytes p rex hrex modrm hmod

attribute [x86_compose] xchgR64R64Effect xchgR32R32Effect xchgR16R16Effect

@[x86_local] theorem xchgR64R64Effect_local {p : BitVec 64} {len : Nat} {dst src : BitVec 5} :
    Effect.Local (σ := τ) (xchgR64R64Effect p len dst src) := by
  effect_local [xchgR64R64Effect]

@[x86_local] theorem xchgR32R32Effect_local {p : BitVec 64} {len : Nat} {dst src : BitVec 5} :
    Effect.Local (σ := τ) (xchgR32R32Effect p len dst src) := by
  effect_local [xchgR32R32Effect]

@[x86_local] theorem xchgR16R16Effect_local {p : BitVec 64} {len : Nat} {dst src : BitVec 5} :
    Effect.Local (σ := τ) (xchgR16R16Effect p len dst src) := by
  effect_local [xchgR16R16Effect]

end X86Proofs
