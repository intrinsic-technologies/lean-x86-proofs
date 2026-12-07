import X86Proofs.Instructions.Test.Generated.Imm32.Step
import X86Proofs.Instructions.Test.Generated.Imm32.Encode
import X86Proofs.Program.Compose
import X86Proofs.Instructions.Test.Generated.RR.Triple

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {τ : Type} [PhysicalMemory τ] {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

def testR64Imm32Effect (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (s : X86.State τ) : Effect :=
  let a := (Operand.reg dst : Operand 64).read s
  let b := imm.signExtend 64
  { rip := p + 7
    writes := []
    flags := some (testFlags (a &&& b)) }

@[simp] theorem testR64Imm32Effect_components (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32)
    (s : X86.State τ) :
    (testR64Imm32Effect p dst imm s).components = [.flags, .rip] := rfl

theorem testR64Imm32Effect_avoids (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (s : X86.State τ)
    (code : CodeMap) : (testR64Imm32Effect p dst imm s).Avoids code :=
  Effect.Avoids.of_noMem (by simp [Component.Covers]) code

theorem test_r64_imm32_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (rex modrm : UInt8)
    (imm : BitVec 32) (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) :
    StepEffect (σ := σ) (fun s => s.RIP = p) (codeRange p (rex :: 0xF7 :: modrm :: immBytes 32 imm))
      (testR64Imm32Effect p (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm) := by
  rintro s h hcode rfl
  refine ⟨_, test_r64_imm32_step s h rex modrm imm hrex hmod hreg hcode.bytesAt
    (by simpa using hcode.below (by simp) (by simp)), test_r64_imm32_ready h rex modrm imm,
    ⟨afterStep_writeFlagsOutputs_rip h 7 _ 1 _, trivial, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_writeFlagsOutputs s 7 _ 1 _⟩⟩
  · exact ⟨rfl, rfl, trivial, rfl, rfl, rfl⟩

theorem test_r64_imm32_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (rex modrm : UInt8)
    (imm : BitVec 32) (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) :
    StepExact (σ := σ) (fun s => s.RIP = p) (codeRange p (rex :: 0xF7 :: modrm :: immBytes 32 imm))
      (testR64Imm32Effect p (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm) :=
  StepExact.of_keeps (fun s h hcode hpre => by
      obtain rfl := hpre
      exact ⟨_, test_r64_imm32_step s h rex modrm imm hrex hmod hreg hcode.bytesAt
        (by simpa using hcode.below (by simp) (by simp)), rfl⟩)
    (fun _ _ => by simp [Component.isMem])

theorem test_r64_imm32_triple_of_bytes [Bindings] (p : BitVec 64) (rex modrm : UInt8)
    (imm : BitVec 32) (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) :
    Triple (fun s => s.RIP = p) (codeRange p (rex :: 0xF7 :: modrm :: immBytes 32 imm))
      (Effect.post (testR64Imm32Effect p (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm)) :=
  Triple.of_effect (fun s _ => testR64Imm32Effect_avoids p _ _ s _)
    (test_r64_imm32_effect_step p rex modrm imm hrex hmod hreg)

theorem test_r64_imm32_triple [Bindings] (p : BitVec 64) (dst : BitVec 4) (imm : BitVec 32) :
    Triple (fun s => s.RIP = p) (codeRange p (encodeTestR64Imm32 dst imm))
      (Effect.post (testR64Imm32Effect p (dst.setWidth 5) imm)) := by
  obtain ⟨rex, modrm, hbytes, hrex, hmod, hreg, hdst⟩ := encodeTestR64Imm32_spec dst imm
  rw [hbytes, ← hdst]
  exact test_r64_imm32_triple_of_bytes p rex modrm imm hrex hmod hreg

def testR32Imm32Effect (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (s : X86.State τ) : Effect :=
  let a := (Operand.reg dst : Operand 32).read s
  let b := imm.signExtend 32
  { rip := p + BitVec.ofNat 64 len
    writes := []
    flags := some (testFlags (a &&& b)) }

@[simp] theorem testR32Imm32Effect_components (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32)
    (s : X86.State τ) :
    (testR32Imm32Effect p len dst imm s).components = [.flags, .rip] := rfl

theorem testR32Imm32Effect_avoids (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (s : X86.State τ)
    (code : CodeMap) : (testR32Imm32Effect p len dst imm s).Avoids code :=
  Effect.Avoids.of_noMem (by simp [Component.Covers]) code

theorem test_r32_imm32_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (imm : BitVec 32) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) :
    StepEffect (σ := σ) (fun s => s.RIP = p) (codeRange p (0xF7 :: modrm :: immBytes 32 imm))
      (testR32Imm32Effect p 6 (gprNumber 0 0 (modrmRm modrm)) imm) := by
  rintro s h hcode rfl
  refine ⟨_, test_r32_imm32_step s h modrm imm hmod hreg hcode.bytesAt
    (by simpa using hcode.below (by simp) (by simp)), test_r32_imm32_ready h modrm imm,
    ⟨afterStep_writeFlagsOutputs_rip h 6 _ 1 _, trivial, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_writeFlagsOutputs s 6 _ 1 _⟩⟩
  · exact ⟨rfl, rfl, trivial, rfl, rfl, rfl⟩

theorem test_r32_imm32_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (imm : BitVec 32) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) :
    StepExact (σ := σ) (fun s => s.RIP = p) (codeRange p (0xF7 :: modrm :: immBytes 32 imm))
      (testR32Imm32Effect p 6 (gprNumber 0 0 (modrmRm modrm)) imm) :=
  StepExact.of_keeps (fun s h hcode hpre => by
      obtain rfl := hpre
      exact ⟨_, test_r32_imm32_step s h modrm imm hmod hreg hcode.bytesAt
        (by simpa using hcode.below (by simp) (by simp)), rfl⟩)
    (fun _ _ => by simp [Component.isMem])

theorem test_r32_imm32_triple_of_bytes [Bindings] (p : BitVec 64) (modrm : UInt8)
    (imm : BitVec 32) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) :
    Triple (fun s => s.RIP = p) (codeRange p (0xF7 :: modrm :: immBytes 32 imm))
      (Effect.post (testR32Imm32Effect p 6 (gprNumber 0 0 (modrmRm modrm)) imm)) :=
  Triple.of_effect (fun s _ => testR32Imm32Effect_avoids p _ _ _ s _)
    (test_r32_imm32_effect_step p modrm imm hmod hreg)

theorem test_r32_imm32_rex_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (rex modrm : UInt8)
    (imm : BitVec 32) (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) :
    StepEffect (σ := σ) (fun s => s.RIP = p) (codeRange p (rex :: 0xF7 :: modrm :: immBytes 32 imm))
      (testR32Imm32Effect p 7 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm) := by
  rintro s h hcode rfl
  refine ⟨_, test_r32_imm32_rex_step s h rex modrm imm hrex hmod hreg hcode.bytesAt
    (by simpa using hcode.below (by simp) (by simp)), test_r32_imm32_rex_ready h rex modrm imm,
    ⟨afterStep_writeFlagsOutputs_rip h 7 _ 1 _, trivial, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_writeFlagsOutputs s 7 _ 1 _⟩⟩
  · exact ⟨rfl, rfl, trivial, rfl, rfl, rfl⟩

theorem test_r32_imm32_rex_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (rex modrm : UInt8)
    (imm : BitVec 32) (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) :
    StepExact (σ := σ) (fun s => s.RIP = p) (codeRange p (rex :: 0xF7 :: modrm :: immBytes 32 imm))
      (testR32Imm32Effect p 7 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm) :=
  StepExact.of_keeps (fun s h hcode hpre => by
      obtain rfl := hpre
      exact ⟨_, test_r32_imm32_rex_step s h rex modrm imm hrex hmod hreg hcode.bytesAt
        (by simpa using hcode.below (by simp) (by simp)), rfl⟩)
    (fun _ _ => by simp [Component.isMem])

theorem test_r32_imm32_rex_triple_of_bytes [Bindings] (p : BitVec 64) (rex modrm : UInt8)
    (imm : BitVec 32) (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) :
    Triple (fun s => s.RIP = p) (codeRange p (rex :: 0xF7 :: modrm :: immBytes 32 imm))
      (Effect.post (testR32Imm32Effect p 7 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm)) :=
  Triple.of_effect (fun s _ => testR32Imm32Effect_avoids p _ _ _ s _)
    (test_r32_imm32_rex_effect_step p rex modrm imm hrex hmod hreg)

theorem test_r32_imm32_triple [Bindings] (p : BitVec 64) (dst : BitVec 4) (imm : BitVec 32) :
    Triple (fun s => s.RIP = p) (codeRange p (encodeTestR32Imm32 dst imm))
      (Effect.post (testR32Imm32Effect p (encodeTestR32Imm32 dst imm).length (dst.setWidth 5) imm)) := by
  rcases encodeTestR32Imm32_spec dst imm with ⟨modrm, hbytes, hmod, hreg, hdst⟩ |
    ⟨rex, modrm, hbytes, hrex, hmod, hreg, hdst⟩
  · rw [hbytes, ← hdst]
    simpa using test_r32_imm32_triple_of_bytes p modrm imm hmod hreg
  · rw [hbytes, ← hdst]
    simpa using test_r32_imm32_rex_triple_of_bytes p rex modrm imm hrex hmod hreg

def testR16Imm16Effect (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (s : X86.State τ) : Effect :=
  let a := (Operand.reg dst : Operand 16).read s
  let b := imm.signExtend 16
  { rip := p + BitVec.ofNat 64 len
    writes := []
    flags := some (testFlags (a &&& b)) }

@[simp] theorem testR16Imm16Effect_components (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16)
    (s : X86.State τ) :
    (testR16Imm16Effect p len dst imm s).components = [.flags, .rip] := rfl

theorem testR16Imm16Effect_avoids (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (s : X86.State τ)
    (code : CodeMap) : (testR16Imm16Effect p len dst imm s).Avoids code :=
  Effect.Avoids.of_noMem (by simp [Component.Covers]) code

theorem test_r16_imm16_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (imm : BitVec 16) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) :
    StepEffect (σ := σ) (fun s => s.RIP = p) (codeRange p (0x66 :: 0xF7 :: modrm :: immBytes 16 imm))
      (testR16Imm16Effect p 5 (gprNumber 0 0 (modrmRm modrm)) imm) := by
  rintro s h hcode rfl
  refine ⟨_, test_r16_imm16_step s h modrm imm hmod hreg hcode.bytesAt
    (by simpa using hcode.below (by simp) (by simp)), test_r16_imm16_ready h modrm imm,
    ⟨afterStep_writeFlagsOutputs_rip h 5 _ 1 _, trivial, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_writeFlagsOutputs s 5 _ 1 _⟩⟩
  · exact ⟨rfl, rfl, trivial, rfl, rfl, rfl⟩

theorem test_r16_imm16_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (imm : BitVec 16) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) :
    StepExact (σ := σ) (fun s => s.RIP = p) (codeRange p (0x66 :: 0xF7 :: modrm :: immBytes 16 imm))
      (testR16Imm16Effect p 5 (gprNumber 0 0 (modrmRm modrm)) imm) :=
  StepExact.of_keeps (fun s h hcode hpre => by
      obtain rfl := hpre
      exact ⟨_, test_r16_imm16_step s h modrm imm hmod hreg hcode.bytesAt
        (by simpa using hcode.below (by simp) (by simp)), rfl⟩)
    (fun _ _ => by simp [Component.isMem])

theorem test_r16_imm16_triple_of_bytes [Bindings] (p : BitVec 64) (modrm : UInt8)
    (imm : BitVec 16) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) :
    Triple (fun s => s.RIP = p) (codeRange p (0x66 :: 0xF7 :: modrm :: immBytes 16 imm))
      (Effect.post (testR16Imm16Effect p 5 (gprNumber 0 0 (modrmRm modrm)) imm)) :=
  Triple.of_effect (fun s _ => testR16Imm16Effect_avoids p _ _ _ s _)
    (test_r16_imm16_effect_step p modrm imm hmod hreg)

theorem test_r16_imm16_rex_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (rex modrm : UInt8)
    (imm : BitVec 16) (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) :
    StepEffect (σ := σ) (fun s => s.RIP = p) (codeRange p (0x66 :: rex :: 0xF7 :: modrm :: immBytes 16 imm))
      (testR16Imm16Effect p 6 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm) := by
  rintro s h hcode rfl
  refine ⟨_, test_r16_imm16_rex_step s h rex modrm imm hrex hmod hreg hcode.bytesAt
    (by simpa using hcode.below (by simp) (by simp)), test_r16_imm16_rex_ready h rex modrm imm,
    ⟨afterStep_writeFlagsOutputs_rip h 6 _ 1 _, trivial, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_writeFlagsOutputs s 6 _ 1 _⟩⟩
  · exact ⟨rfl, rfl, trivial, rfl, rfl, rfl⟩

theorem test_r16_imm16_rex_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (rex modrm : UInt8)
    (imm : BitVec 16) (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) :
    StepExact (σ := σ) (fun s => s.RIP = p) (codeRange p (0x66 :: rex :: 0xF7 :: modrm :: immBytes 16 imm))
      (testR16Imm16Effect p 6 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm) :=
  StepExact.of_keeps (fun s h hcode hpre => by
      obtain rfl := hpre
      exact ⟨_, test_r16_imm16_rex_step s h rex modrm imm hrex hmod hreg hcode.bytesAt
        (by simpa using hcode.below (by simp) (by simp)), rfl⟩)
    (fun _ _ => by simp [Component.isMem])

theorem test_r16_imm16_rex_triple_of_bytes [Bindings] (p : BitVec 64) (rex modrm : UInt8)
    (imm : BitVec 16) (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 0) :
    Triple (fun s => s.RIP = p) (codeRange p (0x66 :: rex :: 0xF7 :: modrm :: immBytes 16 imm))
      (Effect.post (testR16Imm16Effect p 6 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm)) :=
  Triple.of_effect (fun s _ => testR16Imm16Effect_avoids p _ _ _ s _)
    (test_r16_imm16_rex_effect_step p rex modrm imm hrex hmod hreg)

theorem test_r16_imm16_triple [Bindings] (p : BitVec 64) (dst : BitVec 4) (imm : BitVec 16) :
    Triple (fun s => s.RIP = p) (codeRange p (encodeTestR16Imm16 dst imm))
      (Effect.post (testR16Imm16Effect p (encodeTestR16Imm16 dst imm).length (dst.setWidth 5) imm)) := by
  rcases encodeTestR16Imm16_spec dst imm with ⟨modrm, hbytes, hmod, hreg, hdst⟩ |
    ⟨rex, modrm, hbytes, hrex, hmod, hreg, hdst⟩
  · rw [hbytes, ← hdst]
    simpa using test_r16_imm16_triple_of_bytes p modrm imm hmod hreg
  · rw [hbytes, ← hdst]
    simpa using test_r16_imm16_rex_triple_of_bytes p rex modrm imm hrex hmod hreg

attribute [x86_compose] testR64Imm32Effect testR32Imm32Effect testR16Imm16Effect

@[x86_local] theorem testR64Imm32Effect_local {p : BitVec 64} {dst : BitVec 5} {imm32 : BitVec 32} :
    Effect.Local (σ := τ) (testR64Imm32Effect p dst imm32) := by
  effect_local [testR64Imm32Effect]

@[x86_local] theorem testR32Imm32Effect_local {p : BitVec 64} {len : Nat} {dst : BitVec 5}
    {imm32 : BitVec 32} :
    Effect.Local (σ := τ) (testR32Imm32Effect p len dst imm32) := by
  effect_local [testR32Imm32Effect]

@[x86_local] theorem testR16Imm16Effect_local {p : BitVec 64} {len : Nat} {dst : BitVec 5}
    {imm16 : BitVec 16} :
    Effect.Local (σ := τ) (testR16Imm16Effect p len dst imm16) := by
  effect_local [testR16Imm16Effect]

end X86Proofs
