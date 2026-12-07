import X86Proofs.Instructions.Not.Generated.R.Step
import X86Proofs.Instructions.Not.Generated.R.Encode
import X86Proofs.Program.Compose

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {τ : Type} [PhysicalMemory τ] {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

def notR64Effect (p : BitVec 64) (dst : BitVec 5) (s : X86.State τ) : Effect :=
  let a := (Operand.reg dst : Operand 64).read s
  { rip := p + 3
    writes := [⟨(Operand.reg dst : Operand 64), ~~~a⟩]
    flags := none }

@[simp] theorem notR64Effect_components (p : BitVec 64) (dst : BitVec 5) (s : X86.State τ) :
    (notR64Effect p dst s).components = [.reg dst, .rip] := rfl

theorem notR64Effect_avoids (p : BitVec 64) (dst : BitVec 5) (s : X86.State τ) (code : CodeMap) :
    (notR64Effect p dst s).Avoids code :=
  Effect.Avoids.of_noMem (by simp [Component.Covers]) code

def notR32Effect (p : BitVec 64) (len : Nat) (dst : BitVec 5) (s : X86.State τ) : Effect :=
  let a := (Operand.reg dst : Operand 32).read s
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.reg dst : Operand 64), (~~~a).setWidth 64⟩]
    flags := none }

@[simp] theorem notR32Effect_components (p : BitVec 64) (len : Nat) (dst : BitVec 5)
    (s : X86.State τ) : (notR32Effect p len dst s).components = [.reg dst, .rip] := rfl

theorem notR32Effect_avoids (p : BitVec 64) (len : Nat) (dst : BitVec 5) (s : X86.State τ)
    (code : CodeMap) : (notR32Effect p len dst s).Avoids code :=
  Effect.Avoids.of_noMem (by simp [Component.Covers]) code

def notR16Effect (p : BitVec 64) (len : Nat) (dst : BitVec 5) (s : X86.State τ) : Effect :=
  let a := (Operand.reg dst : Operand 16).read s
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.reg dst : Operand 64),
      mergeGPR 16 (~~~a) ((Operand.reg dst : Operand 64).read s)⟩]
    flags := none }

@[simp] theorem notR16Effect_components (p : BitVec 64) (len : Nat) (dst : BitVec 5)
    (s : X86.State τ) : (notR16Effect p len dst s).components = [.reg dst, .rip] := rfl

theorem notR16Effect_avoids (p : BitVec 64) (len : Nat) (dst : BitVec 5) (s : X86.State τ)
    (code : CodeMap) : (notR16Effect p len dst s).Avoids code :=
  Effect.Avoids.of_noMem (by simp [Component.Covers]) code

theorem not_r64_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (rex modrm : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 2) :
    StepEffect (σ := σ) (fun s => s.RIP = p) (codeRange p [rex, 0xF7, modrm])
      (notR64Effect p (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))) := by
  rintro s h hcode rfl
  refine ⟨_, not_r64_step s h rex modrm hrex hmod hreg hcode.bytesAt
    (hcode.below (by simp) (by simp)), not_r64_ready h rex modrm,
    ⟨afterStep_writeResult_rip h 3 _ _ _, ?_, trivial,
      AgreesExcept.afterStep_writeResult s 3 _ _ _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeResult_self, notSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]

theorem not_r64_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (rex modrm : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 2) :
    StepExact (σ := σ) (fun s => s.RIP = p) (codeRange p [rex, 0xF7, modrm])
      (notR64Effect p (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))) :=
  StepExact.of_keeps (fun s h hcode hpre => by
      obtain rfl := hpre
      exact ⟨_, not_r64_step s h rex modrm hrex hmod hreg hcode.bytesAt
        (hcode.below (by simp) (by simp)), rfl⟩)
    (fun _ _ => by simp [Component.isMem])

theorem not_r64_triple_of_bytes [Bindings] (p : BitVec 64) (rex modrm : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 2) :
    Triple (fun s => s.RIP = p) (codeRange p [rex, 0xF7, modrm])
      (Effect.post (notR64Effect p (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)))) :=
  Triple.of_effect (fun s _ => notR64Effect_avoids p _ s _)
    (not_r64_effect_step p rex modrm hrex hmod hreg)

theorem not_r32_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 2) :
    StepEffect (σ := σ) (fun s => s.RIP = p) (codeRange p [0xF7, modrm])
      (notR32Effect p 2 (gprNumber 0 0 (modrmRm modrm))) := by
  rintro s h hcode rfl
  refine ⟨_, not_r32_step s h modrm hmod hreg hcode.bytesAt
    (hcode.below (by simp) (by simp)), not_r32_ready h modrm,
    ⟨afterStep_writeResult_rip h 2 _ _ _, ?_, trivial,
      AgreesExcept.afterStep_writeResult s 2 _ _ _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeResult_self32, notSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]

theorem not_r32_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 2) :
    StepExact (σ := σ) (fun s => s.RIP = p) (codeRange p [0xF7, modrm])
      (notR32Effect p 2 (gprNumber 0 0 (modrmRm modrm))) :=
  StepExact.of_keeps (fun s h hcode hpre => by
      obtain rfl := hpre
      exact ⟨_, not_r32_step s h modrm hmod hreg hcode.bytesAt
        (hcode.below (by simp) (by simp)), rfl⟩)
    (fun _ _ => by simp [Component.isMem])

theorem not_r32_triple_of_bytes [Bindings] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 2) :
    Triple (fun s => s.RIP = p) (codeRange p [0xF7, modrm])
      (Effect.post (notR32Effect p 2 (gprNumber 0 0 (modrmRm modrm)))) :=
  Triple.of_effect (fun s _ => notR32Effect_avoids p _ _ s _)
    (not_r32_effect_step p modrm hmod hreg)

theorem not_r32_rex_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (rex modrm : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 2) :
    StepEffect (σ := σ) (fun s => s.RIP = p) (codeRange p [rex, 0xF7, modrm])
      (notR32Effect p 3 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))) := by
  rintro s h hcode rfl
  refine ⟨_, not_r32_rex_step s h rex modrm hrex hmod hreg hcode.bytesAt
    (hcode.below (by simp) (by simp)), not_r32_rex_ready h rex modrm,
    ⟨afterStep_writeResult_rip h 3 _ _ _, ?_, trivial,
      AgreesExcept.afterStep_writeResult s 3 _ _ _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeResult_self32, notSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]

theorem not_r32_rex_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (rex modrm : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 2) :
    StepExact (σ := σ) (fun s => s.RIP = p) (codeRange p [rex, 0xF7, modrm])
      (notR32Effect p 3 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))) :=
  StepExact.of_keeps (fun s h hcode hpre => by
      obtain rfl := hpre
      exact ⟨_, not_r32_rex_step s h rex modrm hrex hmod hreg hcode.bytesAt
        (hcode.below (by simp) (by simp)), rfl⟩)
    (fun _ _ => by simp [Component.isMem])

theorem not_r32_rex_triple_of_bytes [Bindings] (p : BitVec 64) (rex modrm : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 2) :
    Triple (fun s => s.RIP = p) (codeRange p [rex, 0xF7, modrm])
      (Effect.post (notR32Effect p 3 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)))) :=
  Triple.of_effect (fun s _ => notR32Effect_avoids p _ _ s _)
    (not_r32_rex_effect_step p rex modrm hrex hmod hreg)

theorem not_r16_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 2) :
    StepEffect (σ := σ) (fun s => s.RIP = p) (codeRange p [0x66, 0xF7, modrm])
      (notR16Effect p 3 (gprNumber 0 0 (modrmRm modrm))) := by
  rintro s h hcode rfl
  refine ⟨_, not_r16_step s h modrm hmod hreg hcode.bytesAt
    (hcode.below (by simp) (by simp)), not_r16_ready h modrm,
    ⟨afterStep_writeResult_rip h 3 _ _ _, ?_, trivial,
      AgreesExcept.afterStep_writeResult s 3 _ _ _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeResult_self_merge, notSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]

theorem not_r16_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 2) :
    StepExact (σ := σ) (fun s => s.RIP = p) (codeRange p [0x66, 0xF7, modrm])
      (notR16Effect p 3 (gprNumber 0 0 (modrmRm modrm))) :=
  StepExact.of_keeps (fun s h hcode hpre => by
      obtain rfl := hpre
      exact ⟨_, not_r16_step s h modrm hmod hreg hcode.bytesAt
        (hcode.below (by simp) (by simp)), rfl⟩)
    (fun _ _ => by simp [Component.isMem])

theorem not_r16_triple_of_bytes [Bindings] (p : BitVec 64) (modrm : UInt8)
    (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 2) :
    Triple (fun s => s.RIP = p) (codeRange p [0x66, 0xF7, modrm])
      (Effect.post (notR16Effect p 3 (gprNumber 0 0 (modrmRm modrm)))) :=
  Triple.of_effect (fun s _ => notR16Effect_avoids p _ _ s _)
    (not_r16_effect_step p modrm hmod hreg)

theorem not_r16_rex_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (rex modrm : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 2) :
    StepEffect (σ := σ) (fun s => s.RIP = p) (codeRange p [0x66, rex, 0xF7, modrm])
      (notR16Effect p 4 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))) := by
  rintro s h hcode rfl
  refine ⟨_, not_r16_rex_step s h rex modrm hrex hmod hreg hcode.bytesAt
    (hcode.below (by simp) (by simp)), not_r16_rex_ready h rex modrm,
    ⟨afterStep_writeResult_rip h 4 _ _ _, ?_, trivial,
      AgreesExcept.afterStep_writeResult s 4 _ _ _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeResult_self_merge, notSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]

theorem not_r16_rex_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (rex modrm : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 2) :
    StepExact (σ := σ) (fun s => s.RIP = p) (codeRange p [0x66, rex, 0xF7, modrm])
      (notR16Effect p 4 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))) :=
  StepExact.of_keeps (fun s h hcode hpre => by
      obtain rfl := hpre
      exact ⟨_, not_r16_rex_step s h rex modrm hrex hmod hreg hcode.bytesAt
        (hcode.below (by simp) (by simp)), rfl⟩)
    (fun _ _ => by simp [Component.isMem])

theorem not_r16_rex_triple_of_bytes [Bindings] (p : BitVec 64) (rex modrm : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 2) :
    Triple (fun s => s.RIP = p) (codeRange p [0x66, rex, 0xF7, modrm])
      (Effect.post (notR16Effect p 4 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)))) :=
  Triple.of_effect (fun s _ => notR16Effect_avoids p _ _ s _)
    (not_r16_rex_effect_step p rex modrm hrex hmod hreg)

theorem not_r64_triple [Bindings] (p : BitVec 64) (dst : BitVec 4) :
    Triple (fun s => s.RIP = p) (codeRange p (encodeNotR64 dst))
      (Effect.post (notR64Effect p (dst.setWidth 5))) := by
  obtain ⟨rex, modrm, hbytes, hrex, hmod, hreg, hdst⟩ := encodeNotR64_spec dst
  rw [hbytes, ← hdst]
  exact not_r64_triple_of_bytes p rex modrm hrex hmod hreg

theorem not_r32_triple [Bindings] (p : BitVec 64) (dst : BitVec 4) :
    Triple (fun s => s.RIP = p) (codeRange p (encodeNotR32 dst))
      (Effect.post (notR32Effect p (encodeNotR32 dst).length (dst.setWidth 5))) := by
  rcases encodeNotR32_spec dst with ⟨modrm, hbytes, hmod, hreg, hdst⟩ |
    ⟨rex, modrm, hbytes, hrex, hmod, hreg, hdst⟩
  · rw [hbytes, ← hdst]
    exact not_r32_triple_of_bytes p modrm hmod hreg
  · rw [hbytes, ← hdst]
    exact not_r32_rex_triple_of_bytes p rex modrm hrex hmod hreg

theorem not_r16_triple [Bindings] (p : BitVec 64) (dst : BitVec 4) :
    Triple (fun s => s.RIP = p) (codeRange p (encodeNotR16 dst))
      (Effect.post (notR16Effect p (encodeNotR16 dst).length (dst.setWidth 5))) := by
  rcases encodeNotR16_spec dst with ⟨modrm, hbytes, hmod, hreg, hdst⟩ |
    ⟨rex, modrm, hbytes, hrex, hmod, hreg, hdst⟩
  · rw [hbytes, ← hdst]
    exact not_r16_triple_of_bytes p modrm hmod hreg
  · rw [hbytes, ← hdst]
    exact not_r16_rex_triple_of_bytes p rex modrm hrex hmod hreg

attribute [x86_compose] notR64Effect notR32Effect notR16Effect

@[x86_local] theorem notR64Effect_local {p : BitVec 64} {dst : BitVec 5} :
    Effect.Local (σ := τ) (notR64Effect p dst) := by
  effect_local [notR64Effect]

@[x86_local] theorem notR32Effect_local {p : BitVec 64} {len : Nat} {dst : BitVec 5} :
    Effect.Local (σ := τ) (notR32Effect p len dst) := by
  effect_local [notR32Effect]

@[x86_local] theorem notR16Effect_local {p : BitVec 64} {len : Nat} {dst : BitVec 5} :
    Effect.Local (σ := τ) (notR16Effect p len dst) := by
  effect_local [notR16Effect]

end X86Proofs
