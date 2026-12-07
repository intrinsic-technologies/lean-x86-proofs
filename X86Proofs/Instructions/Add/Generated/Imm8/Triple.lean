import X86Proofs.Instructions.Add.Generated.Imm8.Step
import X86Proofs.Instructions.Add.Generated.Imm8.Encode
import X86Proofs.Program.Compose

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {τ : Type} [PhysicalMemory τ] {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

def addR64Imm8Effect (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (s : X86.State τ) : Effect :=
  let a := (Operand.reg dst : Operand 64).read s
  let b := imm.signExtend 64
  { rip := p + 4
    writes := [⟨(Operand.reg dst : Operand 64), a + b⟩]
    flags := some (.ofStatusFlags (addSpec a b).2) }

@[simp] theorem addR64Imm8Effect_components (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8)
    (s : X86.State τ) :
    (addR64Imm8Effect p dst imm s).components = [.reg dst, .flags, .rip] := rfl

theorem addR64Imm8Effect_avoids (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (s : X86.State τ)
    (code : CodeMap) : (addR64Imm8Effect p dst imm s).Avoids code :=
  Effect.Avoids.of_noMem (by simp [Component.Covers]) code

theorem add_r64_imm8_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (rex modrm : UInt8)
    (imm : BitVec 8) (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) :
    StepEffect (σ := σ) (fun s => s.RIP = p) (codeRange p (rex :: 0x83 :: modrm :: immBytes 8 imm))
      (addR64Imm8Effect p (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm) := by
  rintro s h hcode rfl
  refine ⟨_, add_r64_imm8_step s h rex modrm imm hrex hmod hreg hcode.bytesAt
    (by simpa using hcode.below (by simp) (by simp)), add_r64_imm8_ready h rex modrm imm,
    ⟨afterStep_writeOutputs_rip h 4 _ _ 0 _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_writeOutputs s 4 _ _ 0 _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self, addSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem add_r64_imm8_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (rex modrm : UInt8)
    (imm : BitVec 8) (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) :
    StepExact (σ := σ) (fun s => s.RIP = p) (codeRange p (rex :: 0x83 :: modrm :: immBytes 8 imm))
      (addR64Imm8Effect p (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm) :=
  StepExact.of_keeps (fun s h hcode hpre => by
      obtain rfl := hpre
      exact ⟨_, add_r64_imm8_step s h rex modrm imm hrex hmod hreg hcode.bytesAt
        (by simpa using hcode.below (by simp) (by simp)), rfl⟩)
    (fun _ _ => by simp [Component.isMem])

theorem add_r64_imm8_triple_of_bytes [Bindings] (p : BitVec 64) (rex modrm : UInt8)
    (imm : BitVec 8) (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) :
    Triple (fun s => s.RIP = p) (codeRange p (rex :: 0x83 :: modrm :: immBytes 8 imm))
      (Effect.post (addR64Imm8Effect p (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm)) :=
  Triple.of_effect (fun s _ => addR64Imm8Effect_avoids p _ _ s _)
    (add_r64_imm8_effect_step p rex modrm imm hrex hmod hreg)

theorem add_r64_imm8_triple [Bindings] (p : BitVec 64) (dst : BitVec 4) (imm : BitVec 8) :
    Triple (fun s => s.RIP = p) (codeRange p (encodeAddR64Imm8 dst imm))
      (Effect.post (addR64Imm8Effect p (dst.setWidth 5) imm)) := by
  obtain ⟨rex, modrm, hbytes, hrex, hmod, hreg, hdst⟩ := encodeAddR64Imm8_spec dst imm
  rw [hbytes, ← hdst]
  exact add_r64_imm8_triple_of_bytes p rex modrm imm hrex hmod hreg

def addR32Imm8Effect (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (s : X86.State τ) : Effect :=
  let a := (Operand.reg dst : Operand 32).read s
  let b := imm.signExtend 32
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.reg dst : Operand 64), (a + b).setWidth 64⟩]
    flags := some (.ofStatusFlags (addSpec a b).2) }

@[simp] theorem addR32Imm8Effect_components (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8)
    (s : X86.State τ) :
    (addR32Imm8Effect p len dst imm s).components = [.reg dst, .flags, .rip] := rfl

theorem addR32Imm8Effect_avoids (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (s : X86.State τ)
    (code : CodeMap) : (addR32Imm8Effect p len dst imm s).Avoids code :=
  Effect.Avoids.of_noMem (by simp [Component.Covers]) code

theorem add_r32_imm8_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (imm : BitVec 8) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) :
    StepEffect (σ := σ) (fun s => s.RIP = p) (codeRange p (0x83 :: modrm :: immBytes 8 imm))
      (addR32Imm8Effect p 3 (gprNumber 0 0 (modrmRm modrm)) imm) := by
  rintro s h hcode rfl
  refine ⟨_, add_r32_imm8_step s h modrm imm hmod hreg hcode.bytesAt
    (by simpa using hcode.below (by simp) (by simp)), add_r32_imm8_ready h modrm imm,
    ⟨afterStep_writeOutputs_rip h 3 _ _ 0 _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_writeOutputs s 3 _ _ 0 _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self32, addSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem add_r32_imm8_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (imm : BitVec 8) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) :
    StepExact (σ := σ) (fun s => s.RIP = p) (codeRange p (0x83 :: modrm :: immBytes 8 imm))
      (addR32Imm8Effect p 3 (gprNumber 0 0 (modrmRm modrm)) imm) :=
  StepExact.of_keeps (fun s h hcode hpre => by
      obtain rfl := hpre
      exact ⟨_, add_r32_imm8_step s h modrm imm hmod hreg hcode.bytesAt
        (by simpa using hcode.below (by simp) (by simp)), rfl⟩)
    (fun _ _ => by simp [Component.isMem])

theorem add_r32_imm8_triple_of_bytes [Bindings] (p : BitVec 64) (modrm : UInt8)
    (imm : BitVec 8) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) :
    Triple (fun s => s.RIP = p) (codeRange p (0x83 :: modrm :: immBytes 8 imm))
      (Effect.post (addR32Imm8Effect p 3 (gprNumber 0 0 (modrmRm modrm)) imm)) :=
  Triple.of_effect (fun s _ => addR32Imm8Effect_avoids p _ _ _ s _)
    (add_r32_imm8_effect_step p modrm imm hmod hreg)

theorem add_r32_imm8_rex_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (rex modrm : UInt8)
    (imm : BitVec 8) (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) :
    StepEffect (σ := σ) (fun s => s.RIP = p) (codeRange p (rex :: 0x83 :: modrm :: immBytes 8 imm))
      (addR32Imm8Effect p 4 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm) := by
  rintro s h hcode rfl
  refine ⟨_, add_r32_imm8_rex_step s h rex modrm imm hrex hmod hreg hcode.bytesAt
    (by simpa using hcode.below (by simp) (by simp)), add_r32_imm8_rex_ready h rex modrm imm,
    ⟨afterStep_writeOutputs_rip h 4 _ _ 0 _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_writeOutputs s 4 _ _ 0 _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self32, addSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem add_r32_imm8_rex_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (rex modrm : UInt8)
    (imm : BitVec 8) (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) :
    StepExact (σ := σ) (fun s => s.RIP = p) (codeRange p (rex :: 0x83 :: modrm :: immBytes 8 imm))
      (addR32Imm8Effect p 4 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm) :=
  StepExact.of_keeps (fun s h hcode hpre => by
      obtain rfl := hpre
      exact ⟨_, add_r32_imm8_rex_step s h rex modrm imm hrex hmod hreg hcode.bytesAt
        (by simpa using hcode.below (by simp) (by simp)), rfl⟩)
    (fun _ _ => by simp [Component.isMem])

theorem add_r32_imm8_rex_triple_of_bytes [Bindings] (p : BitVec 64) (rex modrm : UInt8)
    (imm : BitVec 8) (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) :
    Triple (fun s => s.RIP = p) (codeRange p (rex :: 0x83 :: modrm :: immBytes 8 imm))
      (Effect.post (addR32Imm8Effect p 4 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm)) :=
  Triple.of_effect (fun s _ => addR32Imm8Effect_avoids p _ _ _ s _)
    (add_r32_imm8_rex_effect_step p rex modrm imm hrex hmod hreg)

theorem add_r32_imm8_triple [Bindings] (p : BitVec 64) (dst : BitVec 4) (imm : BitVec 8) :
    Triple (fun s => s.RIP = p) (codeRange p (encodeAddR32Imm8 dst imm))
      (Effect.post (addR32Imm8Effect p (encodeAddR32Imm8 dst imm).length (dst.setWidth 5) imm)) := by
  rcases encodeAddR32Imm8_spec dst imm with ⟨modrm, hbytes, hmod, hreg, hdst⟩ |
    ⟨rex, modrm, hbytes, hrex, hmod, hreg, hdst⟩
  · rw [hbytes, ← hdst]
    simpa using add_r32_imm8_triple_of_bytes p modrm imm hmod hreg
  · rw [hbytes, ← hdst]
    simpa using add_r32_imm8_rex_triple_of_bytes p rex modrm imm hrex hmod hreg

def addR16Imm8Effect (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (s : X86.State τ) : Effect :=
  let a := (Operand.reg dst : Operand 16).read s
  let b := imm.signExtend 16
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.reg dst : Operand 64),
      mergeGPR 16 (a + b) ((Operand.reg dst : Operand 64).read s)⟩]
    flags := some (.ofStatusFlags (addSpec a b).2) }

@[simp] theorem addR16Imm8Effect_components (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8)
    (s : X86.State τ) :
    (addR16Imm8Effect p len dst imm s).components = [.reg dst, .flags, .rip] := rfl

theorem addR16Imm8Effect_avoids (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (s : X86.State τ)
    (code : CodeMap) : (addR16Imm8Effect p len dst imm s).Avoids code :=
  Effect.Avoids.of_noMem (by simp [Component.Covers]) code

theorem add_r16_imm8_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (imm : BitVec 8) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) :
    StepEffect (σ := σ) (fun s => s.RIP = p) (codeRange p (0x66 :: 0x83 :: modrm :: immBytes 8 imm))
      (addR16Imm8Effect p 4 (gprNumber 0 0 (modrmRm modrm)) imm) := by
  rintro s h hcode rfl
  refine ⟨_, add_r16_imm8_step s h modrm imm hmod hreg hcode.bytesAt
    (by simpa using hcode.below (by simp) (by simp)), add_r16_imm8_ready h modrm imm,
    ⟨afterStep_writeOutputs_rip h 4 _ _ 0 _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_writeOutputs s 4 _ _ 0 _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self_merge, addSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem add_r16_imm8_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (imm : BitVec 8) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) :
    StepExact (σ := σ) (fun s => s.RIP = p) (codeRange p (0x66 :: 0x83 :: modrm :: immBytes 8 imm))
      (addR16Imm8Effect p 4 (gprNumber 0 0 (modrmRm modrm)) imm) :=
  StepExact.of_keeps (fun s h hcode hpre => by
      obtain rfl := hpre
      exact ⟨_, add_r16_imm8_step s h modrm imm hmod hreg hcode.bytesAt
        (by simpa using hcode.below (by simp) (by simp)), rfl⟩)
    (fun _ _ => by simp [Component.isMem])

theorem add_r16_imm8_triple_of_bytes [Bindings] (p : BitVec 64) (modrm : UInt8)
    (imm : BitVec 8) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) :
    Triple (fun s => s.RIP = p) (codeRange p (0x66 :: 0x83 :: modrm :: immBytes 8 imm))
      (Effect.post (addR16Imm8Effect p 4 (gprNumber 0 0 (modrmRm modrm)) imm)) :=
  Triple.of_effect (fun s _ => addR16Imm8Effect_avoids p _ _ _ s _)
    (add_r16_imm8_effect_step p modrm imm hmod hreg)

theorem add_r16_imm8_rex_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (rex modrm : UInt8)
    (imm : BitVec 8) (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) :
    StepEffect (σ := σ) (fun s => s.RIP = p) (codeRange p (0x66 :: rex :: 0x83 :: modrm :: immBytes 8 imm))
      (addR16Imm8Effect p 5 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm) := by
  rintro s h hcode rfl
  refine ⟨_, add_r16_imm8_rex_step s h rex modrm imm hrex hmod hreg hcode.bytesAt
    (by simpa using hcode.below (by simp) (by simp)), add_r16_imm8_rex_ready h rex modrm imm,
    ⟨afterStep_writeOutputs_rip h 5 _ _ 0 _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_writeOutputs s 5 _ _ 0 _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self_merge, addSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem add_r16_imm8_rex_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (rex modrm : UInt8)
    (imm : BitVec 8) (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) :
    StepExact (σ := σ) (fun s => s.RIP = p) (codeRange p (0x66 :: rex :: 0x83 :: modrm :: immBytes 8 imm))
      (addR16Imm8Effect p 5 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm) :=
  StepExact.of_keeps (fun s h hcode hpre => by
      obtain rfl := hpre
      exact ⟨_, add_r16_imm8_rex_step s h rex modrm imm hrex hmod hreg hcode.bytesAt
        (by simpa using hcode.below (by simp) (by simp)), rfl⟩)
    (fun _ _ => by simp [Component.isMem])

theorem add_r16_imm8_rex_triple_of_bytes [Bindings] (p : BitVec 64) (rex modrm : UInt8)
    (imm : BitVec 8) (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) :
    Triple (fun s => s.RIP = p) (codeRange p (0x66 :: rex :: 0x83 :: modrm :: immBytes 8 imm))
      (Effect.post (addR16Imm8Effect p 5 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm)) :=
  Triple.of_effect (fun s _ => addR16Imm8Effect_avoids p _ _ _ s _)
    (add_r16_imm8_rex_effect_step p rex modrm imm hrex hmod hreg)

theorem add_r16_imm8_triple [Bindings] (p : BitVec 64) (dst : BitVec 4) (imm : BitVec 8) :
    Triple (fun s => s.RIP = p) (codeRange p (encodeAddR16Imm8 dst imm))
      (Effect.post (addR16Imm8Effect p (encodeAddR16Imm8 dst imm).length (dst.setWidth 5) imm)) := by
  rcases encodeAddR16Imm8_spec dst imm with ⟨modrm, hbytes, hmod, hreg, hdst⟩ |
    ⟨rex, modrm, hbytes, hrex, hmod, hreg, hdst⟩
  · rw [hbytes, ← hdst]
    simpa using add_r16_imm8_triple_of_bytes p modrm imm hmod hreg
  · rw [hbytes, ← hdst]
    simpa using add_r16_imm8_rex_triple_of_bytes p rex modrm imm hrex hmod hreg

attribute [x86_compose] addR64Imm8Effect addR32Imm8Effect addR16Imm8Effect

@[x86_local] theorem addR64Imm8Effect_local {p : BitVec 64} {dst : BitVec 5} {imm8 : BitVec 8} :
    Effect.Local (σ := τ) (addR64Imm8Effect p dst imm8) := by
  effect_local [addR64Imm8Effect]

@[x86_local] theorem addR32Imm8Effect_local {p : BitVec 64} {len : Nat} {dst : BitVec 5}
    {imm8 : BitVec 8} :
    Effect.Local (σ := τ) (addR32Imm8Effect p len dst imm8) := by
  effect_local [addR32Imm8Effect]

@[x86_local] theorem addR16Imm8Effect_local {p : BitVec 64} {len : Nat} {dst : BitVec 5}
    {imm8 : BitVec 8} :
    Effect.Local (σ := τ) (addR16Imm8Effect p len dst imm8) := by
  effect_local [addR16Imm8Effect]

end X86Proofs
