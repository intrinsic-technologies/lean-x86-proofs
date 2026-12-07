import X86Proofs.Instructions.Btr.Generated.Imm8.Step
import X86Proofs.Instructions.Btr.Generated.Imm8.Encode
import X86Proofs.Program.Compose

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {τ : Type} [PhysicalMemory τ] {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

def btrR64Imm8Effect (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8)
    (s : X86.State τ) : Effect :=
  let a := (Operand.reg dst : Operand 64).read s
  let b := imm.signExtend 64
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.reg dst : Operand 64),
      a &&& ~~~BitVec.twoPow 64 (bitOffset b)⟩]
    flags := some (btFlags (StatusFlags.ofRFLAGS s.RFLAGS) a b) }

@[simp] theorem btrR64Imm8Effect_components (p : BitVec 64) (len : Nat)
    (dst : BitVec 5) (imm : BitVec 8) (s : X86.State τ) :
    (btrR64Imm8Effect p len dst imm s).components =
      [.reg dst, .flags, .rip] := rfl

def btrR32Imm8Effect (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8)
    (s : X86.State τ) : Effect :=
  let a := (Operand.reg dst : Operand 32).read s
  let b := imm.signExtend 32
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.reg dst : Operand 64),
      (a &&& ~~~BitVec.twoPow 32 (bitOffset b)).setWidth 64⟩]
    flags := some (btFlags (StatusFlags.ofRFLAGS s.RFLAGS) a b) }

@[simp] theorem btrR32Imm8Effect_components (p : BitVec 64) (len : Nat)
    (dst : BitVec 5) (imm : BitVec 8) (s : X86.State τ) :
    (btrR32Imm8Effect p len dst imm s).components =
      [.reg dst, .flags, .rip] := rfl

def btrR16Imm8Effect (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8)
    (s : X86.State τ) : Effect :=
  let a := (Operand.reg dst : Operand 16).read s
  let b := imm.signExtend 16
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.reg dst : Operand 64),
      mergeGPR 16 (a &&& ~~~BitVec.twoPow 16 (bitOffset b))
        ((Operand.reg dst : Operand 64).read s)⟩]
    flags := some (btFlags (StatusFlags.ofRFLAGS s.RFLAGS) a b) }

@[simp] theorem btrR16Imm8Effect_components (p : BitVec 64) (len : Nat)
    (dst : BitVec 5) (imm : BitVec 8) (s : X86.State τ) :
    (btrR16Imm8Effect p len dst imm s).components =
      [.reg dst, .flags, .rip] := rfl

theorem btr_r64_imm8_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 6) (imm : BitVec 8) :
    StepEffect (σ := σ) (fun s => s.RIP = p)
      (codeRange p (rex :: 0x0F :: 0xBA :: modrm :: immBytes 8 imm))
      (btrR64Imm8Effect p 5 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm) := by
  have hr := hrex.rexPrefix
  rintro s h hcode hp
  subst hp
  have hlow : s.RIP.toNat + 5 ≤ memoryLimit σ := by
    have := hcode.below (by simp) (by simp)
    simp only [List.length_cons, immBytes_length] at this
    omega
  have hstep := btr_r_imm8_step s h [rex] (by simpa using hr.scanPrefix) (by simp) 64 (.inl rfl)
    (by rw [scanContext_rex _ _ hr]; exact hrex.operand_size s.DS)
    (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl) modrm hmod hreg imm
    hcode.bytesAt hlow
  simp only [scanContext_rex _ _ hr] at hstep
  have hdst : gprNumber (rexContext s.DS rex.toBitVec).rex_b4
      (rexContext s.DS rex.toBitVec).rex_b3 (modrmRm modrm) =
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) := rfl
  rw [hdst] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_writeOutputs h _ _ _ _ _,
    ⟨afterStep_writeOutputs_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_writeOutputs s _ _ _ _ _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self, btrSpec]
  · simp only [afterFetches_RFLAGS, beforeFetch_RFLAGS]
    exact btFlags_allows _ _ _ _

theorem btr_r64_imm8_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 6) (imm : BitVec 8) :
    StepExact (σ := σ) (fun s => s.RIP = p)
      (codeRange p (rex :: 0x0F :: 0xBA :: modrm :: immBytes 8 imm))
      (btrR64Imm8Effect p 5 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm) := by
  have hr := hrex.rexPrefix
  refine StepExact.of_keeps (fun s h hcode hpre => ?_)
    (fun _ _ => by simp [Component.isMem])
  have hp := hpre
  subst hp
  have hlow : s.RIP.toNat + 5 ≤ memoryLimit σ := by
    have := hcode.below (by simp) (by simp)
    simp only [List.length_cons, immBytes_length] at this
    omega
  have hstep := btr_r_imm8_step s h [rex] (by simpa using hr.scanPrefix) (by simp) 64 (.inl rfl)
    (by rw [scanContext_rex _ _ hr]; exact hrex.operand_size s.DS)
    (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl) modrm hmod hreg imm
    hcode.bytesAt hlow
  simp only [scanContext_rex _ _ hr] at hstep
  exact ⟨_, hstep, rfl⟩

theorem btr_r64_imm8_triple_of_bytes [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 6) (imm : BitVec 8) :
    Triple (fun s => s.RIP = p)
      (codeRange p (rex :: 0x0F :: 0xBA :: modrm :: immBytes 8 imm))
      (Effect.post (btrR64Imm8Effect p 5 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm)) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [btrR64Imm8Effect_components]; simp [Component.Covers]) _)
    (btr_r64_imm8_effect_step p rex hrex modrm hmod hreg imm)

theorem btr_r32_imm8_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 6) (imm : BitVec 8) :
    StepEffect (σ := σ) (fun s => s.RIP = p)
      (codeRange p (0x0F :: 0xBA :: modrm :: immBytes 8 imm))
      (btrR32Imm8Effect p 4 (gprNumber 0 0 (modrmRm modrm)) imm) := by
  rintro s h hcode hp
  subst hp
  have hlow : s.RIP.toNat + 4 ≤ memoryLimit σ := by
    have := hcode.below (by simp) (by simp)
    simp only [List.length_cons, immBytes_length] at this
    omega
  have hstep := btr_r_imm8_step s h [] (by simp) (by simp) 32 (.inr rfl)
    (by exact rfl)
    (by rfl) (by rfl) modrm hmod hreg imm
    hcode.bytesAt hlow
  dsimp only at hstep
  have hdst : gprNumber (scanContext s.DS (PrefixSegments.ofState s) []).rex_b4
      (scanContext s.DS (PrefixSegments.ofState s) []).rex_b3 (modrmRm modrm) =
      (gprNumber 0 0 (modrmRm modrm)) := rfl
  rw [hdst] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_writeOutputs h _ _ _ _ _,
    ⟨afterStep_writeOutputs_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_writeOutputs s _ _ _ _ _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self32, btrSpec]
  · simp only [afterFetches_RFLAGS, beforeFetch_RFLAGS]
    exact btFlags_allows _ _ _ _

theorem btr_r32_imm8_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 6) (imm : BitVec 8) :
    StepExact (σ := σ) (fun s => s.RIP = p)
      (codeRange p (0x0F :: 0xBA :: modrm :: immBytes 8 imm))
      (btrR32Imm8Effect p 4 (gprNumber 0 0 (modrmRm modrm)) imm) := by
  refine StepExact.of_keeps (fun s h hcode hpre => ?_)
    (fun _ _ => by simp [Component.isMem])
  have hp := hpre
  subst hp
  have hlow : s.RIP.toNat + 4 ≤ memoryLimit σ := by
    have := hcode.below (by simp) (by simp)
    simp only [List.length_cons, immBytes_length] at this
    omega
  have hstep := btr_r_imm8_step s h [] (by simp) (by simp) 32 (.inr rfl)
    (by exact rfl)
    (by rfl) (by rfl) modrm hmod hreg imm
    hcode.bytesAt hlow
  dsimp only at hstep
  exact ⟨_, hstep, rfl⟩

theorem btr_r32_imm8_triple_of_bytes [Bindings] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 6) (imm : BitVec 8) :
    Triple (fun s => s.RIP = p)
      (codeRange p (0x0F :: 0xBA :: modrm :: immBytes 8 imm))
      (Effect.post (btrR32Imm8Effect p 4 (gprNumber 0 0 (modrmRm modrm)) imm)) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [btrR32Imm8Effect_components]; simp [Component.Covers]) _)
    (btr_r32_imm8_effect_step p modrm hmod hreg imm)

theorem btr_r32_imm8_rex_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 6) (imm : BitVec 8) :
    StepEffect (σ := σ) (fun s => s.RIP = p)
      (codeRange p (rex :: 0x0F :: 0xBA :: modrm :: immBytes 8 imm))
      (btrR32Imm8Effect p 5 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm) := by
  have hr := hrex.rexPrefix
  rintro s h hcode hp
  subst hp
  have hlow : s.RIP.toNat + 5 ≤ memoryLimit σ := by
    have := hcode.below (by simp) (by simp)
    simp only [List.length_cons, immBytes_length] at this
    omega
  have hstep := btr_r_imm8_step s h [rex] (by simpa using hr.scanPrefix) (by simp) 32 (.inr rfl)
    (by rw [scanContext_rex _ _ hr]; exact hrex.operand_size s.DS)
    (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl) modrm hmod hreg imm
    hcode.bytesAt hlow
  simp only [scanContext_rex _ _ hr] at hstep
  have hdst : gprNumber (rexContext s.DS rex.toBitVec).rex_b4
      (rexContext s.DS rex.toBitVec).rex_b3 (modrmRm modrm) =
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) := rfl
  rw [hdst] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_writeOutputs h _ _ _ _ _,
    ⟨afterStep_writeOutputs_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_writeOutputs s _ _ _ _ _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self32, btrSpec]
  · simp only [afterFetches_RFLAGS, beforeFetch_RFLAGS]
    exact btFlags_allows _ _ _ _

theorem btr_r32_imm8_rex_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 6) (imm : BitVec 8) :
    StepExact (σ := σ) (fun s => s.RIP = p)
      (codeRange p (rex :: 0x0F :: 0xBA :: modrm :: immBytes 8 imm))
      (btrR32Imm8Effect p 5 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm) := by
  have hr := hrex.rexPrefix
  refine StepExact.of_keeps (fun s h hcode hpre => ?_)
    (fun _ _ => by simp [Component.isMem])
  have hp := hpre
  subst hp
  have hlow : s.RIP.toNat + 5 ≤ memoryLimit σ := by
    have := hcode.below (by simp) (by simp)
    simp only [List.length_cons, immBytes_length] at this
    omega
  have hstep := btr_r_imm8_step s h [rex] (by simpa using hr.scanPrefix) (by simp) 32 (.inr rfl)
    (by rw [scanContext_rex _ _ hr]; exact hrex.operand_size s.DS)
    (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl) modrm hmod hreg imm
    hcode.bytesAt hlow
  simp only [scanContext_rex _ _ hr] at hstep
  exact ⟨_, hstep, rfl⟩

theorem btr_r32_imm8_rex_triple_of_bytes [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 6) (imm : BitVec 8) :
    Triple (fun s => s.RIP = p)
      (codeRange p (rex :: 0x0F :: 0xBA :: modrm :: immBytes 8 imm))
      (Effect.post (btrR32Imm8Effect p 5 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm)) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [btrR32Imm8Effect_components]; simp [Component.Covers]) _)
    (btr_r32_imm8_rex_effect_step p rex hrex modrm hmod hreg imm)

theorem btr_r16_imm8_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 6) (imm : BitVec 8) :
    StepEffect (σ := σ) (fun s => s.RIP = p)
      (codeRange p (0x66 :: 0x0F :: 0xBA :: modrm :: immBytes 8 imm))
      (btrR16Imm8Effect p 5 (gprNumber 0 0 (modrmRm modrm)) imm) := by
  rintro s h hcode hp
  subst hp
  have hlow : s.RIP.toNat + 5 ≤ memoryLimit σ := by
    have := hcode.below (by simp) (by simp)
    simp only [List.length_cons, immBytes_length] at this
    omega
  have hstep := btr_r16_imm8_step s h [0x66] (by simpa using scanPrefix_66) (by simp)
    (by exact rfl)
    (by rfl) (by rfl) modrm hmod hreg imm
    hcode.bytesAt hlow
  dsimp only at hstep
  have hdst : gprNumber (scanContext s.DS (PrefixSegments.ofState s) [0x66]).rex_b4
      (scanContext s.DS (PrefixSegments.ofState s) [0x66]).rex_b3 (modrmRm modrm) =
      (gprNumber 0 0 (modrmRm modrm)) := rfl
  rw [hdst] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_writeOutputs h _ _ _ _ _,
    ⟨afterStep_writeOutputs_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_writeOutputs s _ _ _ _ _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self_merge, btrSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]
  · simp only [afterFetches_RFLAGS,
      beforeFetch_RFLAGS]
    exact btFlags_allows _ _ _ _

theorem btr_r16_imm8_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 6) (imm : BitVec 8) :
    StepExact (σ := σ) (fun s => s.RIP = p)
      (codeRange p (0x66 :: 0x0F :: 0xBA :: modrm :: immBytes 8 imm))
      (btrR16Imm8Effect p 5 (gprNumber 0 0 (modrmRm modrm)) imm) := by
  refine StepExact.of_keeps (fun s h hcode hpre => ?_)
    (fun _ _ => by simp [Component.isMem])
  have hp := hpre
  subst hp
  have hlow : s.RIP.toNat + 5 ≤ memoryLimit σ := by
    have := hcode.below (by simp) (by simp)
    simp only [List.length_cons, immBytes_length] at this
    omega
  have hstep := btr_r16_imm8_step s h [0x66] (by simpa using scanPrefix_66) (by simp)
    (by exact rfl)
    (by rfl) (by rfl) modrm hmod hreg imm
    hcode.bytesAt hlow
  dsimp only at hstep
  exact ⟨_, hstep, rfl⟩

theorem btr_r16_imm8_triple_of_bytes [Bindings] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 6) (imm : BitVec 8) :
    Triple (fun s => s.RIP = p)
      (codeRange p (0x66 :: 0x0F :: 0xBA :: modrm :: immBytes 8 imm))
      (Effect.post (btrR16Imm8Effect p 5 (gprNumber 0 0 (modrmRm modrm)) imm)) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [btrR16Imm8Effect_components]; simp [Component.Covers]) _)
    (btr_r16_imm8_effect_step p modrm hmod hreg imm)

theorem btr_r16_imm8_rex_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 6) (imm : BitVec 8) :
    StepEffect (σ := σ) (fun s => s.RIP = p)
      (codeRange p (0x66 :: rex :: 0x0F :: 0xBA :: modrm :: immBytes 8 imm))
      (btrR16Imm8Effect p 6 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm) := by
  have hr := hrex.rexPrefix
  rintro s h hcode hp
  subst hp
  have hlow : s.RIP.toNat + 6 ≤ memoryLimit σ := by
    have := hcode.below (by simp) (by simp)
    simp only [List.length_cons, immBytes_length] at this
    omega
  have hstep := btr_r16_imm8_step s h [0x66, rex] (by simp [scanPrefix_66, hr.scanPrefix]) (by simp)
    (by rw [scanContext_66_rex _ _ hr]; exact hrex.operand_size_osz s.DS)
    (by rw [scanContext_66_rex _ _ hr]; rfl) (by rw [scanContext_66_rex _ _ hr]; rfl) modrm hmod hreg imm
    hcode.bytesAt hlow
  simp only [scanContext_66_rex _ _ hr] at hstep
  have hdst : gprNumber (oszRexContext s.DS rex.toBitVec).rex_b4
      (oszRexContext s.DS rex.toBitVec).rex_b3 (modrmRm modrm) =
      (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) := rfl
  rw [hdst] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_writeOutputs h _ _ _ _ _,
    ⟨afterStep_writeOutputs_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_writeOutputs s _ _ _ _ _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self_merge, btrSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]
  · simp only [afterFetches_RFLAGS,
      beforeFetch_RFLAGS]
    exact btFlags_allows _ _ _ _

theorem btr_r16_imm8_rex_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 6) (imm : BitVec 8) :
    StepExact (σ := σ) (fun s => s.RIP = p)
      (codeRange p (0x66 :: rex :: 0x0F :: 0xBA :: modrm :: immBytes 8 imm))
      (btrR16Imm8Effect p 6 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm) := by
  have hr := hrex.rexPrefix
  refine StepExact.of_keeps (fun s h hcode hpre => ?_)
    (fun _ _ => by simp [Component.isMem])
  have hp := hpre
  subst hp
  have hlow : s.RIP.toNat + 6 ≤ memoryLimit σ := by
    have := hcode.below (by simp) (by simp)
    simp only [List.length_cons, immBytes_length] at this
    omega
  have hstep := btr_r16_imm8_step s h [0x66, rex] (by simp [scanPrefix_66, hr.scanPrefix]) (by simp)
    (by rw [scanContext_66_rex _ _ hr]; exact hrex.operand_size_osz s.DS)
    (by rw [scanContext_66_rex _ _ hr]; rfl) (by rw [scanContext_66_rex _ _ hr]; rfl) modrm hmod hreg imm
    hcode.bytesAt hlow
  simp only [scanContext_66_rex _ _ hr] at hstep
  exact ⟨_, hstep, rfl⟩

theorem btr_r16_imm8_rex_triple_of_bytes [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 6) (imm : BitVec 8) :
    Triple (fun s => s.RIP = p)
      (codeRange p (0x66 :: rex :: 0x0F :: 0xBA :: modrm :: immBytes 8 imm))
      (Effect.post (btrR16Imm8Effect p 6 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm)) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [btrR16Imm8Effect_components]; simp [Component.Covers]) _)
    (btr_r16_imm8_rex_effect_step p rex hrex modrm hmod hreg imm)

theorem btr_r64_imm8_triple [Bindings] (p : BitVec 64) (dst : BitVec 4) (imm : BitVec 8) :
    Triple (fun s => s.RIP = p) (codeRange p (encodeBtrR64Imm8 dst imm))
      (Effect.post (btrR64Imm8Effect p (encodeBtrR64Imm8 dst imm).length (dst.setWidth 5)
        imm)) := by
  obtain ⟨rex, modrm, hbytes, hrex, hmod, hreg, hdst⟩ := encodeBtrR64Imm8_spec dst imm
  rw [hbytes, ← hdst]
  exact btr_r64_imm8_triple_of_bytes p rex hrex modrm hmod hreg imm

theorem btr_r32_imm8_triple [Bindings] (p : BitVec 64) (dst : BitVec 4) (imm : BitVec 8) :
    Triple (fun s => s.RIP = p) (codeRange p (encodeBtrR32Imm8 dst imm))
      (Effect.post (btrR32Imm8Effect p (encodeBtrR32Imm8 dst imm).length (dst.setWidth 5)
        imm)) := by
  rcases encodeBtrR32Imm8_spec dst imm with ⟨modrm, hbytes, hmod, hreg, hdst⟩ |
    ⟨rex, modrm, hbytes, hrex, hmod, hreg, hdst⟩
  · rw [hbytes, ← hdst]
    exact btr_r32_imm8_triple_of_bytes p modrm hmod hreg imm
  · rw [hbytes, ← hdst]
    exact btr_r32_imm8_rex_triple_of_bytes p rex hrex modrm hmod hreg imm

theorem btr_r16_imm8_triple [Bindings] (p : BitVec 64) (dst : BitVec 4) (imm : BitVec 8) :
    Triple (fun s => s.RIP = p) (codeRange p (encodeBtrR16Imm8 dst imm))
      (Effect.post (btrR16Imm8Effect p (encodeBtrR16Imm8 dst imm).length (dst.setWidth 5)
        imm)) := by
  rcases encodeBtrR16Imm8_spec dst imm with ⟨modrm, hbytes, hmod, hreg, hdst⟩ |
    ⟨rex, modrm, hbytes, hrex, hmod, hreg, hdst⟩
  · rw [hbytes, ← hdst]
    exact btr_r16_imm8_triple_of_bytes p modrm hmod hreg imm
  · rw [hbytes, ← hdst]
    exact btr_r16_imm8_rex_triple_of_bytes p rex hrex modrm hmod hreg imm

attribute [x86_compose] btrR64Imm8Effect btrR32Imm8Effect btrR16Imm8Effect

@[x86_local] theorem btrR64Imm8Effect_local {p : BitVec 64} {len : Nat}
    {dst : BitVec 5} {imm : BitVec 8} :
    Effect.Local (σ := τ) (btrR64Imm8Effect p len dst imm) := by
  effect_local [btrR64Imm8Effect, btFlags]

@[x86_local] theorem btrR32Imm8Effect_local {p : BitVec 64} {len : Nat}
    {dst : BitVec 5} {imm : BitVec 8} :
    Effect.Local (σ := τ) (btrR32Imm8Effect p len dst imm) := by
  effect_local [btrR32Imm8Effect, btFlags]

@[x86_local] theorem btrR16Imm8Effect_local {p : BitVec 64} {len : Nat}
    {dst : BitVec 5} {imm : BitVec 8} :
    Effect.Local (σ := τ) (btrR16Imm8Effect p len dst imm) := by
  effect_local [btrR16Imm8Effect, btFlags]

end X86Proofs
