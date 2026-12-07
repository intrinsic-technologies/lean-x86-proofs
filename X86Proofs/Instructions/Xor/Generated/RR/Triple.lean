import X86Proofs.Instructions.Xor.Generated.RR.Step
import X86Proofs.Instructions.Xor.Generated.RR.Encode
import X86Proofs.Program.Compose

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {τ : Type} [PhysicalMemory τ] {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

def xorFlags {n : Nat} (r : BitVec n) : StatusFlagsOutcome where
  CF := some false
  PF := some (evenParity (r.extractLsb' 0 8))
  AF := none
  ZF := some (r == 0)
  SF := some r.msb
  OF := some false

def xorR64R64Effect (p : BitVec 64) (dst src : BitVec 5) (s : X86.State τ) : Effect :=
  let r := (Operand.reg dst : Operand 64).read s ^^^ (Operand.reg src : Operand 64).read s
  { rip := p + 3
    writes := [⟨(Operand.reg dst : Operand 64), r⟩]
    flags := some (xorFlags r) }

@[simp] theorem xorR64R64Effect_components (p : BitVec 64) (dst src : BitVec 5) (s : X86.State τ) :
    (xorR64R64Effect p dst src s).components = [.reg dst, .flags, .rip] := rfl

theorem xorR64R64Effect_avoids (p : BitVec 64) (dst src : BitVec 5) (s : X86.State τ)
    (code : CodeMap) : (xorR64R64Effect p dst src s).Avoids code :=
  Effect.Avoids.of_noMem (by simp [Component.Covers]) code

def xorR32R32Effect (p : BitVec 64) (len : Nat) (dst src : BitVec 5) (s : X86.State τ) : Effect :=
  let r := (Operand.reg dst : Operand 32).read s ^^^ (Operand.reg src : Operand 32).read s
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.reg dst : Operand 64), r.setWidth 64⟩]
    flags := some (xorFlags r) }

@[simp] theorem xorR32R32Effect_components (p : BitVec 64) (len : Nat) (dst src : BitVec 5)
    (s : X86.State τ) : (xorR32R32Effect p len dst src s).components = [.reg dst, .flags, .rip] := rfl

theorem xorR32R32Effect_avoids (p : BitVec 64) (len : Nat) (dst src : BitVec 5) (s : X86.State τ)
    (code : CodeMap) : (xorR32R32Effect p len dst src s).Avoids code :=
  Effect.Avoids.of_noMem (by simp [Component.Covers]) code

def xorR16R16Effect (p : BitVec 64) (len : Nat) (dst src : BitVec 5) (s : X86.State τ) : Effect :=
  let a := (Operand.reg dst : Operand 16).read s
  let b := (Operand.reg src : Operand 16).read s
  let r := a ^^^ b
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.reg dst : Operand 64),
      mergeGPR 16 (r) ((Operand.reg dst : Operand 64).read s)⟩]
    flags := some (xorFlags r) }

@[simp] theorem xorR16R16Effect_components (p : BitVec 64) (len : Nat)
    (dst src : BitVec 5) (s : X86.State τ) :
    (xorR16R16Effect p len dst src s).components = [.reg dst, .flags, .rip] := rfl

theorem xorR16R16Effect_avoids (p : BitVec 64) (len : Nat) (dst src : BitVec 5)
    (s : X86.State τ) (code : CodeMap) : (xorR16R16Effect p len dst src s).Avoids code :=
  Effect.Avoids.of_noMem (by simp [Component.Covers]) code

theorem xor_r64_r64_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (rex modrm : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) :
    StepEffect (σ := σ) (fun s => s.RIP = p) (codeRange p [rex, 0x31, modrm])
      (xorR64R64Effect p (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
        (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))) := by
  rintro s h hcode rfl
  refine ⟨_, xor_r64_r64_step s h rex modrm hrex hmod hcode.bytesAt
    (hcode.below (by simp) (by simp)), xor_r64_r64_ready h rex modrm,
    ⟨afterStep_writeOutputs_rip h 3 _ _ 1 _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_writeOutputs s 3 _ _ 1 _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self, xorSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]
  · exact ⟨rfl, rfl, trivial, rfl, rfl, rfl⟩

theorem xor_r64_r64_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (rex modrm : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) :
    StepExact (σ := σ) (fun s => s.RIP = p) (codeRange p [rex, 0x31, modrm])
      (xorR64R64Effect p (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
        (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))) :=
  StepExact.of_keeps (fun s h hcode hpre => by
      obtain rfl := hpre
      exact ⟨_, xor_r64_r64_step s h rex modrm hrex hmod hcode.bytesAt
        (hcode.below (by simp) (by simp)), rfl⟩)
    (fun _ _ => by simp [Component.isMem])

theorem xor_r64_r64_triple_of_bytes [Bindings] (p : BitVec 64) (rex modrm : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) :
    Triple (fun s => s.RIP = p) (codeRange p [rex, 0x31, modrm])
      (Effect.post (xorR64R64Effect p (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
        (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)))) :=
  Triple.of_effect (fun s _ => xorR64R64Effect_avoids p _ _ s _)
    (xor_r64_r64_effect_step p rex modrm hrex hmod)

theorem xor_r32_r32_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    StepEffect (σ := σ) (fun s => s.RIP = p) (codeRange p [0x31, modrm])
      (xorR32R32Effect p 2 (gprNumber 0 0 (modrmRm modrm))
        (gprNumber 0 0 (modrmReg modrm))) := by
  rintro s h hcode rfl
  refine ⟨_, xor_r32_r32_step s h modrm hmod hcode.bytesAt
    (hcode.below (by simp) (by simp)), xor_r32_r32_ready h modrm,
    ⟨afterStep_writeOutputs_rip h 2 _ _ 1 _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_writeOutputs s 2 _ _ 1 _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self32, xorSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]
  · exact ⟨rfl, rfl, trivial, rfl, rfl, rfl⟩

theorem xor_r32_r32_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    StepExact (σ := σ) (fun s => s.RIP = p) (codeRange p [0x31, modrm])
      (xorR32R32Effect p 2 (gprNumber 0 0 (modrmRm modrm))
        (gprNumber 0 0 (modrmReg modrm))) :=
  StepExact.of_keeps (fun s h hcode hpre => by
      obtain rfl := hpre
      exact ⟨_, xor_r32_r32_step s h modrm hmod hcode.bytesAt
        (hcode.below (by simp) (by simp)), rfl⟩)
    (fun _ _ => by simp [Component.isMem])

theorem xor_r32_r32_triple_of_bytes [Bindings] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    Triple (fun s => s.RIP = p) (codeRange p [0x31, modrm])
      (Effect.post (xorR32R32Effect p 2 (gprNumber 0 0 (modrmRm modrm))
        (gprNumber 0 0 (modrmReg modrm)))) :=
  Triple.of_effect (fun s _ => xorR32R32Effect_avoids p _ _ _ s _)
    (xor_r32_r32_effect_step p modrm hmod)

theorem xor_r32_r32_rex_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (rex modrm : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) :
    StepEffect (σ := σ) (fun s => s.RIP = p) (codeRange p [rex, 0x31, modrm])
      (xorR32R32Effect p 3 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
        (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))) := by
  rintro s h hcode rfl
  refine ⟨_, xor_r32_r32_rex_step s h rex modrm hrex hmod hcode.bytesAt
    (hcode.below (by simp) (by simp)), xor_r32_r32_rex_ready h rex modrm,
    ⟨afterStep_writeOutputs_rip h 3 _ _ 1 _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_writeOutputs s 3 _ _ 1 _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self32, xorSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]
  · exact ⟨rfl, rfl, trivial, rfl, rfl, rfl⟩

theorem xor_r32_r32_rex_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (rex modrm : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) :
    StepExact (σ := σ) (fun s => s.RIP = p) (codeRange p [rex, 0x31, modrm])
      (xorR32R32Effect p 3 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
        (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))) :=
  StepExact.of_keeps (fun s h hcode hpre => by
      obtain rfl := hpre
      exact ⟨_, xor_r32_r32_rex_step s h rex modrm hrex hmod hcode.bytesAt
        (hcode.below (by simp) (by simp)), rfl⟩)
    (fun _ _ => by simp [Component.isMem])

theorem xor_r32_r32_rex_triple_of_bytes [Bindings] (p : BitVec 64) (rex modrm : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) :
    Triple (fun s => s.RIP = p) (codeRange p [rex, 0x31, modrm])
      (Effect.post (xorR32R32Effect p 3 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
        (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)))) :=
  Triple.of_effect (fun s _ => xorR32R32Effect_avoids p _ _ _ s _)
    (xor_r32_r32_rex_effect_step p rex modrm hrex hmod)

theorem xor_r16_r16_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    StepEffect (σ := σ) (fun s => s.RIP = p) (codeRange p [0x66, 0x31, modrm])
      (xorR16R16Effect p 3 (gprNumber 0 0 (modrmRm modrm))
        (gprNumber 0 0 (modrmReg modrm))) := by
  rintro s h hcode rfl
  refine ⟨_, xor_r16_r16_step s h modrm hmod hcode.bytesAt
    (hcode.below (by simp) (by simp)), xor_r16_r16_ready h modrm,
    ⟨afterStep_writeOutputs_rip h 3 _ _ 1 _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_writeOutputs s 3 _ _ 1 _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self_merge, xorSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]
  · exact ⟨rfl, rfl, trivial, rfl, rfl, rfl⟩

theorem xor_r16_r16_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    StepExact (σ := σ) (fun s => s.RIP = p) (codeRange p [0x66, 0x31, modrm])
      (xorR16R16Effect p 3 (gprNumber 0 0 (modrmRm modrm))
        (gprNumber 0 0 (modrmReg modrm))) :=
  StepExact.of_keeps (fun s h hcode hpre => by
      obtain rfl := hpre
      exact ⟨_, xor_r16_r16_step s h modrm hmod hcode.bytesAt
        (hcode.below (by simp) (by simp)), rfl⟩)
    (fun _ _ => by simp [Component.isMem])

theorem xor_r16_r16_triple_of_bytes [Bindings] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) :
    Triple (fun s => s.RIP = p) (codeRange p [0x66, 0x31, modrm])
      (Effect.post (xorR16R16Effect p 3 (gprNumber 0 0 (modrmRm modrm))
        (gprNumber 0 0 (modrmReg modrm)))) :=
  Triple.of_effect (fun s _ => xorR16R16Effect_avoids p _ _ _ s _)
    (xor_r16_r16_effect_step p modrm hmod)

theorem xor_r16_r16_rex_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (rex modrm : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) :
    StepEffect (σ := σ) (fun s => s.RIP = p) (codeRange p [0x66, rex, 0x31, modrm])
      (xorR16R16Effect p 4 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
        (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))) := by
  rintro s h hcode rfl
  refine ⟨_, xor_r16_r16_rex_step s h rex modrm hrex hmod hcode.bytesAt
    (hcode.below (by simp) (by simp)), xor_r16_r16_rex_ready h rex modrm,
    ⟨afterStep_writeOutputs_rip h 4 _ _ 1 _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_writeOutputs s 4 _ _ 1 _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self_merge, xorSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]
  · exact ⟨rfl, rfl, trivial, rfl, rfl, rfl⟩

theorem xor_r16_r16_rex_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (rex modrm : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) :
    StepExact (σ := σ) (fun s => s.RIP = p) (codeRange p [0x66, rex, 0x31, modrm])
      (xorR16R16Effect p 4 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
        (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))) :=
  StepExact.of_keeps (fun s h hcode hpre => by
      obtain rfl := hpre
      exact ⟨_, xor_r16_r16_rex_step s h rex modrm hrex hmod hcode.bytesAt
        (hcode.below (by simp) (by simp)), rfl⟩)
    (fun _ _ => by simp [Component.isMem])

theorem xor_r16_r16_rex_triple_of_bytes [Bindings] (p : BitVec 64) (rex modrm : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) :
    Triple (fun s => s.RIP = p) (codeRange p [0x66, rex, 0x31, modrm])
      (Effect.post (xorR16R16Effect p 4 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
        (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)))) :=
  Triple.of_effect (fun s _ => xorR16R16Effect_avoids p _ _ _ s _)
    (xor_r16_r16_rex_effect_step p rex modrm hrex hmod)

theorem xor_r64_r64_triple [Bindings] (p : BitVec 64) (dst src : BitVec 4) :
    Triple (fun s => s.RIP = p) (codeRange p (encodeXorR64R64 dst src))
      (Effect.post (xorR64R64Effect p (dst.setWidth 5) (src.setWidth 5))) := by
  obtain ⟨rex, modrm, hbytes, hrex, hmod, hdst, hsrc⟩ := encodeXorR64R64_spec dst src
  rw [hbytes, ← hdst, ← hsrc]
  exact xor_r64_r64_triple_of_bytes p rex modrm hrex hmod

theorem xor_r32_r32_triple [Bindings] (p : BitVec 64) (dst src : BitVec 4) :
    Triple (fun s => s.RIP = p) (codeRange p (encodeXorR32R32 dst src))
      (Effect.post (xorR32R32Effect p (encodeXorR32R32 dst src).length (dst.setWidth 5)
        (src.setWidth 5))) := by
  rcases encodeXorR32R32_spec dst src with ⟨modrm, hbytes, hmod, hdst, hsrc⟩ |
    ⟨rex, modrm, hbytes, hrex, hmod, hdst, hsrc⟩
  · rw [hbytes, ← hdst, ← hsrc]
    exact xor_r32_r32_triple_of_bytes p modrm hmod
  · rw [hbytes, ← hdst, ← hsrc]
    exact xor_r32_r32_rex_triple_of_bytes p rex modrm hrex hmod

theorem xor_r16_r16_triple [Bindings] (p : BitVec 64) (dst src : BitVec 4) :
    Triple (fun s => s.RIP = p) (codeRange p (encodeXorR16R16 dst src))
      (Effect.post (xorR16R16Effect p (encodeXorR16R16 dst src).length (dst.setWidth 5)
        (src.setWidth 5))) := by
  rcases encodeXorR16R16_spec dst src with ⟨modrm, hbytes, hmod, hdst, hsrc⟩ |
    ⟨rex, modrm, hbytes, hrex, hmod, hdst, hsrc⟩
  · rw [hbytes, ← hdst, ← hsrc]
    exact xor_r16_r16_triple_of_bytes p modrm hmod
  · rw [hbytes, ← hdst, ← hsrc]
    exact xor_r16_r16_rex_triple_of_bytes p rex modrm hrex hmod

attribute [x86_compose] xorR64R64Effect xorR32R32Effect xorR16R16Effect xorFlags

@[x86_local] theorem xorR64R64Effect_local {p : BitVec 64} {dst src : BitVec 5} :
    Effect.Local (σ := τ) (xorR64R64Effect p dst src) := by
  effect_local [xorR64R64Effect]

@[x86_local] theorem xorR32R32Effect_local {p : BitVec 64} {len : Nat} {dst src : BitVec 5} :
    Effect.Local (σ := τ) (xorR32R32Effect p len dst src) := by
  effect_local [xorR32R32Effect]

@[x86_local] theorem xorR16R16Effect_local {p : BitVec 64} {len : Nat} {dst src : BitVec 5} :
    Effect.Local (σ := τ) (xorR16R16Effect p len dst src) := by
  effect_local [xorR16R16Effect]

end X86Proofs
