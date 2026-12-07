import X86Proofs.Instructions.Imul.Generated.RMImm32.Step
import X86Proofs.Instructions.Imul.Generated.RMImm32.Encode
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Program.Compose

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {τ : Type} [PhysicalMemory τ] {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

def imulR64M64Imm32Effect (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode)
    (imm : BitVec 32) (s : X86.State τ) : Effect :=
  let a := (Operand.mem (am.addr s (p + BitVec.ofNat 64 len)) : Operand 64).read s
  let b := imm.signExtend 64
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.reg dst : Operand 64),
      BitVec.ofInt 64 (a.toInt * b.toInt)⟩]
    flags := some (imulFlags a b) }

@[simp] theorem imulR64M64Imm32Effect_components (p : BitVec 64) (len : Nat)
    (dst : BitVec 5) (am : AddrMode) (imm : BitVec 32) (s : X86.State τ) :
    (imulR64M64Imm32Effect p len dst am imm s).components = [.reg dst, .flags, .rip] := rfl

def imulR64M64Imm32SegEffect (p : BitVec 64) (len : Nat) (base : BitVec 64) (dst : BitVec 5) (am : AddrMode)
    (imm : BitVec 32) (s : RamState) : Effect :=
  let a := (Operand.mem (base + am.addr s (p + BitVec.ofNat 64 len)) : Operand 64).read s
  let b := imm.signExtend 64
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.reg dst : Operand 64),
      BitVec.ofInt 64 (a.toInt * b.toInt)⟩]
    flags := some (imulFlags a b) }

@[simp] theorem imulR64M64Imm32SegEffect_components (p : BitVec 64) (len : Nat) (base : BitVec 64)
    (dst : BitVec 5) (am : AddrMode) (imm : BitVec 32) (s : RamState) :
    (imulR64M64Imm32SegEffect p len base dst am imm s).components = [.reg dst, .flags, .rip] := rfl

def imulR64M64Imm32A32Effect (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode)
    (imm : BitVec 32) (s : X86.State τ) : Effect :=
  let a := (Operand.mem (am.addr32 s (p + BitVec.ofNat 64 len)) : Operand 64).read s
  let b := imm.signExtend 64
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.reg dst : Operand 64),
      BitVec.ofInt 64 (a.toInt * b.toInt)⟩]
    flags := some (imulFlags a b) }

@[simp] theorem imulR64M64Imm32A32Effect_components (p : BitVec 64) (len : Nat)
    (dst : BitVec 5) (am : AddrMode) (imm : BitVec 32) (s : X86.State τ) :
    (imulR64M64Imm32A32Effect p len dst am imm s).components = [.reg dst, .flags, .rip] := rfl

def imulR32M32Imm32Effect (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode)
    (imm : BitVec 32) (s : X86.State τ) : Effect :=
  let a := (Operand.mem (am.addr s (p + BitVec.ofNat 64 len)) : Operand 32).read s
  let b := imm.signExtend 32
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.reg dst : Operand 64),
      (BitVec.ofInt 32 (a.toInt * b.toInt)).setWidth 64⟩]
    flags := some (imulFlags a b) }

@[simp] theorem imulR32M32Imm32Effect_components (p : BitVec 64) (len : Nat)
    (dst : BitVec 5) (am : AddrMode) (imm : BitVec 32) (s : X86.State τ) :
    (imulR32M32Imm32Effect p len dst am imm s).components = [.reg dst, .flags, .rip] := rfl

def imulR32M32Imm32SegEffect (p : BitVec 64) (len : Nat) (base : BitVec 64) (dst : BitVec 5) (am : AddrMode)
    (imm : BitVec 32) (s : RamState) : Effect :=
  let a := (Operand.mem (base + am.addr s (p + BitVec.ofNat 64 len)) : Operand 32).read s
  let b := imm.signExtend 32
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.reg dst : Operand 64),
      (BitVec.ofInt 32 (a.toInt * b.toInt)).setWidth 64⟩]
    flags := some (imulFlags a b) }

@[simp] theorem imulR32M32Imm32SegEffect_components (p : BitVec 64) (len : Nat) (base : BitVec 64)
    (dst : BitVec 5) (am : AddrMode) (imm : BitVec 32) (s : RamState) :
    (imulR32M32Imm32SegEffect p len base dst am imm s).components = [.reg dst, .flags, .rip] := rfl

def imulR32M32Imm32A32Effect (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode)
    (imm : BitVec 32) (s : X86.State τ) : Effect :=
  let a := (Operand.mem (am.addr32 s (p + BitVec.ofNat 64 len)) : Operand 32).read s
  let b := imm.signExtend 32
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.reg dst : Operand 64),
      (BitVec.ofInt 32 (a.toInt * b.toInt)).setWidth 64⟩]
    flags := some (imulFlags a b) }

@[simp] theorem imulR32M32Imm32A32Effect_components (p : BitVec 64) (len : Nat)
    (dst : BitVec 5) (am : AddrMode) (imm : BitVec 32) (s : X86.State τ) :
    (imulR32M32Imm32A32Effect p len dst am imm s).components = [.reg dst, .flags, .rip] := rfl

def imulR16M16Imm16Effect (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode)
    (imm : BitVec 16) (s : X86.State τ) : Effect :=
  let a := (Operand.mem (am.addr s (p + BitVec.ofNat 64 len)) : Operand 16).read s
  let b := imm.signExtend 16
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.reg dst : Operand 64),
      mergeGPR 16 (BitVec.ofInt 16 (a.toInt * b.toInt)) ((Operand.reg dst : Operand 64).read s)⟩]
    flags := some (imulFlags a b) }

@[simp] theorem imulR16M16Imm16Effect_components (p : BitVec 64) (len : Nat)
    (dst : BitVec 5) (am : AddrMode) (imm : BitVec 16) (s : X86.State τ) :
    (imulR16M16Imm16Effect p len dst am imm s).components = [.reg dst, .flags, .rip] := rfl

def imulR16M16Imm16SegEffect (p : BitVec 64) (len : Nat) (base : BitVec 64) (dst : BitVec 5) (am : AddrMode)
    (imm : BitVec 16) (s : RamState) : Effect :=
  let a := (Operand.mem (base + am.addr s (p + BitVec.ofNat 64 len)) : Operand 16).read s
  let b := imm.signExtend 16
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.reg dst : Operand 64),
      mergeGPR 16 (BitVec.ofInt 16 (a.toInt * b.toInt)) ((Operand.reg dst : Operand 64).read s)⟩]
    flags := some (imulFlags a b) }

@[simp] theorem imulR16M16Imm16SegEffect_components (p : BitVec 64) (len : Nat) (base : BitVec 64)
    (dst : BitVec 5) (am : AddrMode) (imm : BitVec 16) (s : RamState) :
    (imulR16M16Imm16SegEffect p len base dst am imm s).components = [.reg dst, .flags, .rip] := rfl

def imulR16M16Imm16A32Effect (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode)
    (imm : BitVec 16) (s : X86.State τ) : Effect :=
  let a := (Operand.mem (am.addr32 s (p + BitVec.ofNat 64 len)) : Operand 16).read s
  let b := imm.signExtend 16
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.reg dst : Operand 64),
      mergeGPR 16 (BitVec.ofInt 16 (a.toInt * b.toInt)) ((Operand.reg dst : Operand 64).read s)⟩]
    flags := some (imulFlags a b) }

@[simp] theorem imulR16M16Imm16A32Effect_components (p : BitVec 64) (len : Nat)
    (dst : BitVec 5) (am : AddrMode) (imm : BitVec 16) (s : X86.State τ) :
    (imulR16M16Imm16A32Effect p len dst am imm s).components = [.reg dst, .flags, .rip] := rfl

theorem imul_r64_m64_imm32_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32) :
    StepEffect (σ := σ) (DataLoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (7 + am.tail.length))) 8)
      (codeRange p (rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)))
      (imulR64M64Imm32Effect p (7 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am imm) := by
  have hr := hrex.rexPrefix
  rintro s h hcode ⟨hp, hread⟩
  subst hp
  have hlow : s.RIP.toNat + (7 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append, immBytes_length] at this
    omega
  have hstep := imul_r_m_imm32_step_data s h [rex] (by simpa using hr.scanPrefix) (by simp) 64 (.inl rfl)
    (by rw [scanContext_rex _ _ hr]; exact hrex.operand_size s.DS)
    (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl)
    (by rw [scanContext_rex _ _ hr]; rfl) reg am hv
    (by rw [scanContext_rex _ _ hr]; exact (AddrContext.rex _ _ am hx hb).toSeg) imm
    hcode.bytesAt hlow (by rw [scanContext_rex _ _ hr]; exact hread)
  simp only [scanContext_rex _ _ hr] at hstep
  have hdst : gprNumber (rexContext s.DS rex.toBitVec).rex_r4 (rexContext s.DS rex.toBitVec).rex_r3 reg =
      (gprNumber 0 (rexR rex.toBitVec) reg) := rfl
  rw [hdst] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_loadWriteOutputs h _ _ _ _ _,
    ⟨afterStep_loadWriteOutputs_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_loadWriteOutputs s _ _ _ _ _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self, imulSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]
    rfl
  · simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    exact imulFlags_allows _ _ _

theorem imul_r64_m64_imm32_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32) :
    StepExact (σ := σ) (DataLoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (7 + am.tail.length))) 8)
      (codeRange p (rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)))
      (imulR64M64Imm32Effect p (7 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am imm) := by
  refine StepExact.of_keeps ?_ (fun _ _ => by simp [imulR64M64Imm32Effect_components, Component.isMem])
  have hr := hrex.rexPrefix
  rintro s h hcode ⟨hp, hread⟩
  subst hp
  have hlow : s.RIP.toNat + (7 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append, immBytes_length] at this
    omega
  have hstep := imul_r_m_imm32_step_data s h [rex] (by simpa using hr.scanPrefix) (by simp) 64 (.inl rfl)
    (by rw [scanContext_rex _ _ hr]; exact hrex.operand_size s.DS)
    (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl)
    (by rw [scanContext_rex _ _ hr]; rfl) reg am hv
    (by rw [scanContext_rex _ _ hr]; exact (AddrContext.rex _ _ am hx hb).toSeg) imm
    hcode.bytesAt hlow (by rw [scanContext_rex _ _ hr]; exact hread)
  simp only [scanContext_rex _ _ hr] at hstep
  exact ⟨_, hstep, rfl⟩

theorem imul_r64_m64_imm32_effect_step [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32) :
    StepEffect (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (7 + am.tail.length))) 8)
      (codeRange p (rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)))
      (imulR64M64Imm32Effect p (7 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am imm) :=
  (imul_r64_m64_imm32_effect_step_data p rex hrex reg am hv hx hb imm).mono_pre fun _ h => h.data

theorem imul_r64_m64_imm32_triple_of_bytes [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32) :
    Triple (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (7 + am.tail.length))) 8)
      (codeRange p (rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)))
      (Effect.post (imulR64M64Imm32Effect p (7 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am imm)) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [imulR64M64Imm32Effect_components]; simp [Component.Covers]) _)
    (imul_r64_m64_imm32_effect_step p rex hrex reg am hv hx hb imm)

theorem imul_r32_m32_imm32_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 32) :
    StepEffect (σ := σ) (DataLoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (6 + am.tail.length))) 4)
      (codeRange p (0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)))
      (imulR32M32Imm32Effect p (6 + am.tail.length)
        (gprNumber 0 0 reg) am imm) := by
  rintro s h hcode ⟨hp, hread⟩
  subst hp
  have hlow : s.RIP.toNat + (6 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append, immBytes_length] at this
    omega
  have hstep := imul_r_m_imm32_step_data s h [] (by simp) (by simp) 32 (.inr rfl)
    (by exact rfl)
    (by rfl) (by rfl)
    (by rfl) reg am hv
    (by exact (AddrContext.legacy _ am hx hb).toSeg) imm
    hcode.bytesAt hlow (by exact hread)
  dsimp only at hstep
  have hdst : gprNumber (scanContext s.DS (PrefixSegments.ofState s) []).rex_r4 (scanContext s.DS (PrefixSegments.ofState s) []).rex_r3 reg =
      (gprNumber 0 0 reg) := rfl
  rw [hdst] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_loadWriteOutputs h _ _ _ _ _,
    ⟨afterStep_loadWriteOutputs_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_loadWriteOutputs s _ _ _ _ _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self32, imulSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]
    rfl
  · simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    exact imulFlags_allows _ _ _

theorem imul_r32_m32_imm32_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 32) :
    StepExact (σ := σ) (DataLoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (6 + am.tail.length))) 4)
      (codeRange p (0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)))
      (imulR32M32Imm32Effect p (6 + am.tail.length)
        (gprNumber 0 0 reg) am imm) := by
  refine StepExact.of_keeps ?_ (fun _ _ => by simp [imulR32M32Imm32Effect_components, Component.isMem])
  rintro s h hcode ⟨hp, hread⟩
  subst hp
  have hlow : s.RIP.toNat + (6 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append, immBytes_length] at this
    omega
  have hstep := imul_r_m_imm32_step_data s h [] (by simp) (by simp) 32 (.inr rfl)
    (by exact rfl)
    (by rfl) (by rfl)
    (by rfl) reg am hv
    (by exact (AddrContext.legacy _ am hx hb).toSeg) imm
    hcode.bytesAt hlow (by exact hread)
  dsimp only at hstep
  exact ⟨_, hstep, rfl⟩

theorem imul_r32_m32_imm32_effect_step [Bindings] (p : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 32) :
    StepEffect (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (6 + am.tail.length))) 4)
      (codeRange p (0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)))
      (imulR32M32Imm32Effect p (6 + am.tail.length)
        (gprNumber 0 0 reg) am imm) :=
  (imul_r32_m32_imm32_effect_step_data p reg am hv hx hb imm).mono_pre fun _ h => h.data

theorem imul_r32_m32_imm32_triple_of_bytes [Bindings] (p : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 32) :
    Triple (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (6 + am.tail.length))) 4)
      (codeRange p (0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)))
      (Effect.post (imulR32M32Imm32Effect p (6 + am.tail.length)
        (gprNumber 0 0 reg) am imm)) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [imulR32M32Imm32Effect_components]; simp [Component.Covers]) _)
    (imul_r32_m32_imm32_effect_step p reg am hv hx hb imm)

theorem imul_r32_m32_imm32_rex_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32) :
    StepEffect (σ := σ) (DataLoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (7 + am.tail.length))) 4)
      (codeRange p (rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)))
      (imulR32M32Imm32Effect p (7 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am imm) := by
  have hr := hrex.rexPrefix
  rintro s h hcode ⟨hp, hread⟩
  subst hp
  have hlow : s.RIP.toNat + (7 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append, immBytes_length] at this
    omega
  have hstep := imul_r_m_imm32_step_data s h [rex] (by simpa using hr.scanPrefix) (by simp) 32 (.inr rfl)
    (by rw [scanContext_rex _ _ hr]; exact hrex.operand_size s.DS)
    (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl)
    (by rw [scanContext_rex _ _ hr]; rfl) reg am hv
    (by rw [scanContext_rex _ _ hr]; exact (AddrContext.rex _ _ am hx hb).toSeg) imm
    hcode.bytesAt hlow (by rw [scanContext_rex _ _ hr]; exact hread)
  simp only [scanContext_rex _ _ hr] at hstep
  have hdst : gprNumber (rexContext s.DS rex.toBitVec).rex_r4 (rexContext s.DS rex.toBitVec).rex_r3 reg =
      (gprNumber 0 (rexR rex.toBitVec) reg) := rfl
  rw [hdst] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_loadWriteOutputs h _ _ _ _ _,
    ⟨afterStep_loadWriteOutputs_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_loadWriteOutputs s _ _ _ _ _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self32, imulSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]
    rfl
  · simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    exact imulFlags_allows _ _ _

theorem imul_r32_m32_imm32_rex_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32) :
    StepExact (σ := σ) (DataLoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (7 + am.tail.length))) 4)
      (codeRange p (rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)))
      (imulR32M32Imm32Effect p (7 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am imm) := by
  refine StepExact.of_keeps ?_ (fun _ _ => by simp [imulR32M32Imm32Effect_components, Component.isMem])
  have hr := hrex.rexPrefix
  rintro s h hcode ⟨hp, hread⟩
  subst hp
  have hlow : s.RIP.toNat + (7 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append, immBytes_length] at this
    omega
  have hstep := imul_r_m_imm32_step_data s h [rex] (by simpa using hr.scanPrefix) (by simp) 32 (.inr rfl)
    (by rw [scanContext_rex _ _ hr]; exact hrex.operand_size s.DS)
    (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl)
    (by rw [scanContext_rex _ _ hr]; rfl) reg am hv
    (by rw [scanContext_rex _ _ hr]; exact (AddrContext.rex _ _ am hx hb).toSeg) imm
    hcode.bytesAt hlow (by rw [scanContext_rex _ _ hr]; exact hread)
  simp only [scanContext_rex _ _ hr] at hstep
  exact ⟨_, hstep, rfl⟩

theorem imul_r32_m32_imm32_rex_effect_step [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32) :
    StepEffect (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (7 + am.tail.length))) 4)
      (codeRange p (rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)))
      (imulR32M32Imm32Effect p (7 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am imm) :=
  (imul_r32_m32_imm32_rex_effect_step_data p rex hrex reg am hv hx hb imm).mono_pre fun _ h => h.data

theorem imul_r32_m32_imm32_rex_triple_of_bytes [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32) :
    Triple (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (7 + am.tail.length))) 4)
      (codeRange p (rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)))
      (Effect.post (imulR32M32Imm32Effect p (7 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am imm)) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [imulR32M32Imm32Effect_components]; simp [Component.Covers]) _)
    (imul_r32_m32_imm32_rex_effect_step p rex hrex reg am hv hx hb imm)

theorem imul_r16_m16_imm16_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 16) :
    StepEffect (σ := σ) (DataLoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (5 + am.tail.length))) 2)
      (codeRange p (0x66 :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 16 imm)))
      (imulR16M16Imm16Effect p (5 + am.tail.length)
        (gprNumber 0 0 reg) am imm) := by
  rintro s h hcode ⟨hp, hread⟩
  subst hp
  have hlow : s.RIP.toNat + (5 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append, immBytes_length] at this
    omega
  have hstep := imul_r16_m16_imm16_step_data s h [0x66] (by simpa using scanPrefix_66) (by simp)
    (by exact rfl)
    (by rfl) (by rfl)
    (by rfl) reg am hv
    (by exact (AddrContext.osz _ am hx hb).toSeg) imm
    hcode.bytesAt hlow (by exact hread)
  dsimp only at hstep
  have hdst : gprNumber (scanContext s.DS (PrefixSegments.ofState s) [0x66]).rex_r4 (scanContext s.DS (PrefixSegments.ofState s) [0x66]).rex_r3 reg =
      (gprNumber 0 0 reg) := rfl
  rw [hdst] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_loadWriteOutputs h _ _ _ _ _,
    ⟨afterStep_loadWriteOutputs_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_loadWriteOutputs s _ _ _ _ _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self_merge, imulSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]
    rfl
  · simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    exact imulFlags_allows _ _ _

theorem imul_r16_m16_imm16_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 16) :
    StepExact (σ := σ) (DataLoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (5 + am.tail.length))) 2)
      (codeRange p (0x66 :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 16 imm)))
      (imulR16M16Imm16Effect p (5 + am.tail.length)
        (gprNumber 0 0 reg) am imm) := by
  refine StepExact.of_keeps ?_ (fun _ _ => by simp [imulR16M16Imm16Effect_components, Component.isMem])
  rintro s h hcode ⟨hp, hread⟩
  subst hp
  have hlow : s.RIP.toNat + (5 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append, immBytes_length] at this
    omega
  have hstep := imul_r16_m16_imm16_step_data s h [0x66] (by simpa using scanPrefix_66) (by simp)
    (by exact rfl)
    (by rfl) (by rfl)
    (by rfl) reg am hv
    (by exact (AddrContext.osz _ am hx hb).toSeg) imm
    hcode.bytesAt hlow (by exact hread)
  dsimp only at hstep
  exact ⟨_, hstep, rfl⟩

theorem imul_r16_m16_imm16_effect_step [Bindings] (p : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 16) :
    StepEffect (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (5 + am.tail.length))) 2)
      (codeRange p (0x66 :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 16 imm)))
      (imulR16M16Imm16Effect p (5 + am.tail.length)
        (gprNumber 0 0 reg) am imm) :=
  (imul_r16_m16_imm16_effect_step_data p reg am hv hx hb imm).mono_pre fun _ h => h.data

theorem imul_r16_m16_imm16_triple_of_bytes [Bindings] (p : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 16) :
    Triple (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (5 + am.tail.length))) 2)
      (codeRange p (0x66 :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 16 imm)))
      (Effect.post (imulR16M16Imm16Effect p (5 + am.tail.length)
        (gprNumber 0 0 reg) am imm)) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [imulR16M16Imm16Effect_components]; simp [Component.Covers]) _)
    (imul_r16_m16_imm16_effect_step p reg am hv hx hb imm)

theorem imul_r16_m16_imm16_rex_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 16) :
    StepEffect (σ := σ) (DataLoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (6 + am.tail.length))) 2)
      (codeRange p (0x66 :: rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 16 imm)))
      (imulR16M16Imm16Effect p (6 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am imm) := by
  have hr := hrex.rexPrefix
  rintro s h hcode ⟨hp, hread⟩
  subst hp
  have hlow : s.RIP.toNat + (6 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append, immBytes_length] at this
    omega
  have hstep := imul_r16_m16_imm16_step_data s h [0x66, rex] (by simp [scanPrefix_66, hr.scanPrefix]) (by simp)
    (by rw [scanContext_66_rex _ _ hr]; exact hrex.operand_size_osz s.DS)
    (by rw [scanContext_66_rex _ _ hr]; rfl) (by rw [scanContext_66_rex _ _ hr]; rfl)
    (by rw [scanContext_66_rex _ _ hr]; rfl) reg am hv
    (by rw [scanContext_66_rex _ _ hr]; exact (AddrContext.oszRex _ _ am hx hb).toSeg) imm
    hcode.bytesAt hlow (by rw [scanContext_66_rex _ _ hr]; exact hread)
  simp only [scanContext_66_rex _ _ hr] at hstep
  have hdst : gprNumber (oszRexContext s.DS rex.toBitVec).rex_r4 (oszRexContext s.DS rex.toBitVec).rex_r3 reg =
      (gprNumber 0 (rexR rex.toBitVec) reg) := rfl
  rw [hdst] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_loadWriteOutputs h _ _ _ _ _,
    ⟨afterStep_loadWriteOutputs_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_loadWriteOutputs s _ _ _ _ _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self_merge, imulSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]
    rfl
  · simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    exact imulFlags_allows _ _ _

theorem imul_r16_m16_imm16_rex_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 16) :
    StepExact (σ := σ) (DataLoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (6 + am.tail.length))) 2)
      (codeRange p (0x66 :: rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 16 imm)))
      (imulR16M16Imm16Effect p (6 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am imm) := by
  refine StepExact.of_keeps ?_ (fun _ _ => by simp [imulR16M16Imm16Effect_components, Component.isMem])
  have hr := hrex.rexPrefix
  rintro s h hcode ⟨hp, hread⟩
  subst hp
  have hlow : s.RIP.toNat + (6 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append, immBytes_length] at this
    omega
  have hstep := imul_r16_m16_imm16_step_data s h [0x66, rex] (by simp [scanPrefix_66, hr.scanPrefix]) (by simp)
    (by rw [scanContext_66_rex _ _ hr]; exact hrex.operand_size_osz s.DS)
    (by rw [scanContext_66_rex _ _ hr]; rfl) (by rw [scanContext_66_rex _ _ hr]; rfl)
    (by rw [scanContext_66_rex _ _ hr]; rfl) reg am hv
    (by rw [scanContext_66_rex _ _ hr]; exact (AddrContext.oszRex _ _ am hx hb).toSeg) imm
    hcode.bytesAt hlow (by rw [scanContext_66_rex _ _ hr]; exact hread)
  simp only [scanContext_66_rex _ _ hr] at hstep
  exact ⟨_, hstep, rfl⟩

theorem imul_r16_m16_imm16_rex_effect_step [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 16) :
    StepEffect (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (6 + am.tail.length))) 2)
      (codeRange p (0x66 :: rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 16 imm)))
      (imulR16M16Imm16Effect p (6 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am imm) :=
  (imul_r16_m16_imm16_rex_effect_step_data p rex hrex reg am hv hx hb imm).mono_pre fun _ h => h.data

theorem imul_r16_m16_imm16_rex_triple_of_bytes [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 16) :
    Triple (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (6 + am.tail.length))) 2)
      (codeRange p (0x66 :: rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 16 imm)))
      (Effect.post (imulR16M16Imm16Effect p (6 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am imm)) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [imulR16M16Imm16Effect_components]; simp [Component.Covers]) _)
    (imul_r16_m16_imm16_rex_effect_step p rex hrex reg am hv hx hb imm)

theorem imul_r64_m64_imm32_seg_effect_step [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32) :
    StepEffect (SegLoadPre p r base (fun s => am.addr s (p + BitVec.ofNat 64 (8 + am.tail.length))) 8)
      (codeRange p (r.prefixByte :: rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)))
      (imulR64M64Imm32SegEffect p (8 + am.tail.length) base (gprNumber 0 (rexR rex.toBitVec) reg) am imm) := by
  have hr := hrex.rexPrefix
  rintro s h hcode ⟨hp, ⟨hseg, hbase⟩, hread⟩
  subst hp hbase
  have hlow : s.RIP.toNat + (8 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append, immBytes_length] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [r.prefixByte, rex] =
      withSeg (rexContext s.DS rex.toBitVec) (r.select (PrefixSegments.ofState s)) := by
    rw [scanContext_seg_cons _ _ r [rex]
      (noSegPrefix_cons hr.noSegPrefix noSegPrefix_nil), scanContext_rex _ _ hr]
  have hstep := imul_r_m_imm32_step s h [r.prefixByte, rex] (scanPrefix_seg_cons r (by simpa using hr.scanPrefix)) (by simp) 64 (.inl rfl)
    (by rw [hsc]; exact hrex.operand_size s.DS)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg am hv
    (by rw [hsc]; exact (AddrContext.rex _ _ am hx hb).withSeg hseg) imm
    hcode.bytesAt hlow (by rw [hsc, segAddr_withSeg]; exact hread)
  simp only [hsc, segAddr_withSeg] at hstep
  have hdst : gprNumber (withSeg (rexContext s.DS rex.toBitVec) (r.select (PrefixSegments.ofState s))).rex_r4 (withSeg (rexContext s.DS rex.toBitVec) (r.select (PrefixSegments.ofState s))).rex_r3 reg =
      (gprNumber 0 (rexR rex.toBitVec) reg) := rfl
  rw [hdst] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_loadWriteOutputs h _ _ _ _ _,
    ⟨afterStep_loadWriteOutputs_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_loadWriteOutputs s _ _ _ _ _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self, imulSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]
    rfl
  · simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    exact imulFlags_allows _ _ _

theorem imul_r64_m64_imm32_seg_triple_of_bytes [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32) :
    Triple (SegLoadPre p r base (fun s => am.addr s (p + BitVec.ofNat 64 (8 + am.tail.length))) 8)
      (codeRange p (r.prefixByte :: rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)))
      (Effect.post (imulR64M64Imm32SegEffect p (8 + am.tail.length) base (gprNumber 0 (rexR rex.toBitVec) reg) am imm)) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [imulR64M64Imm32SegEffect_components]; simp [Component.Covers]) _)
    (imul_r64_m64_imm32_seg_effect_step p r base rex hrex reg am hv hx hb imm)

theorem imul_r32_m32_imm32_seg_effect_step [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 32) :
    StepEffect (SegLoadPre p r base (fun s => am.addr s (p + BitVec.ofNat 64 (7 + am.tail.length))) 4)
      (codeRange p (r.prefixByte :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)))
      (imulR32M32Imm32SegEffect p (7 + am.tail.length) base (gprNumber 0 0 reg) am imm) := by
  rintro s h hcode ⟨hp, ⟨hseg, hbase⟩, hread⟩
  subst hp hbase
  have hlow : s.RIP.toNat + (7 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append, immBytes_length] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [r.prefixByte] =
      withSeg (scanContext s.DS (PrefixSegments.ofState s) []) (r.select (PrefixSegments.ofState s)) := by
    rw [scanContext_seg_cons _ _ r []
      noSegPrefix_nil]
  have hstep := imul_r_m_imm32_step s h [r.prefixByte] (scanPrefix_seg_cons r (by simp)) (by simp) 32 (.inr rfl)
    (by rw [hsc]; exact rfl)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg am hv
    (by rw [hsc]; exact (AddrContext.legacy _ am hx hb).withSeg hseg) imm
    hcode.bytesAt hlow (by rw [hsc, segAddr_withSeg]; exact hread)
  simp only [hsc, segAddr_withSeg] at hstep
  have hdst : gprNumber (withSeg (scanContext s.DS (PrefixSegments.ofState s) []) (r.select (PrefixSegments.ofState s))).rex_r4 (withSeg (scanContext s.DS (PrefixSegments.ofState s) []) (r.select (PrefixSegments.ofState s))).rex_r3 reg =
      (gprNumber 0 0 reg) := rfl
  rw [hdst] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_loadWriteOutputs h _ _ _ _ _,
    ⟨afterStep_loadWriteOutputs_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_loadWriteOutputs s _ _ _ _ _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self32, imulSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]
    rfl
  · simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    exact imulFlags_allows _ _ _

theorem imul_r32_m32_imm32_seg_triple_of_bytes [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 32) :
    Triple (SegLoadPre p r base (fun s => am.addr s (p + BitVec.ofNat 64 (7 + am.tail.length))) 4)
      (codeRange p (r.prefixByte :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)))
      (Effect.post (imulR32M32Imm32SegEffect p (7 + am.tail.length) base (gprNumber 0 0 reg) am imm)) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [imulR32M32Imm32SegEffect_components]; simp [Component.Covers]) _)
    (imul_r32_m32_imm32_seg_effect_step p r base reg am hv hx hb imm)

theorem imul_r32_m32_imm32_rex_seg_effect_step [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32) :
    StepEffect (SegLoadPre p r base (fun s => am.addr s (p + BitVec.ofNat 64 (8 + am.tail.length))) 4)
      (codeRange p (r.prefixByte :: rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)))
      (imulR32M32Imm32SegEffect p (8 + am.tail.length) base (gprNumber 0 (rexR rex.toBitVec) reg) am imm) := by
  have hr := hrex.rexPrefix
  rintro s h hcode ⟨hp, ⟨hseg, hbase⟩, hread⟩
  subst hp hbase
  have hlow : s.RIP.toNat + (8 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append, immBytes_length] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [r.prefixByte, rex] =
      withSeg (rexContext s.DS rex.toBitVec) (r.select (PrefixSegments.ofState s)) := by
    rw [scanContext_seg_cons _ _ r [rex]
      (noSegPrefix_cons hr.noSegPrefix noSegPrefix_nil), scanContext_rex _ _ hr]
  have hstep := imul_r_m_imm32_step s h [r.prefixByte, rex] (scanPrefix_seg_cons r (by simpa using hr.scanPrefix)) (by simp) 32 (.inr rfl)
    (by rw [hsc]; exact hrex.operand_size s.DS)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg am hv
    (by rw [hsc]; exact (AddrContext.rex _ _ am hx hb).withSeg hseg) imm
    hcode.bytesAt hlow (by rw [hsc, segAddr_withSeg]; exact hread)
  simp only [hsc, segAddr_withSeg] at hstep
  have hdst : gprNumber (withSeg (rexContext s.DS rex.toBitVec) (r.select (PrefixSegments.ofState s))).rex_r4 (withSeg (rexContext s.DS rex.toBitVec) (r.select (PrefixSegments.ofState s))).rex_r3 reg =
      (gprNumber 0 (rexR rex.toBitVec) reg) := rfl
  rw [hdst] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_loadWriteOutputs h _ _ _ _ _,
    ⟨afterStep_loadWriteOutputs_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_loadWriteOutputs s _ _ _ _ _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self32, imulSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]
    rfl
  · simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    exact imulFlags_allows _ _ _

theorem imul_r32_m32_imm32_rex_seg_triple_of_bytes [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32) :
    Triple (SegLoadPre p r base (fun s => am.addr s (p + BitVec.ofNat 64 (8 + am.tail.length))) 4)
      (codeRange p (r.prefixByte :: rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)))
      (Effect.post (imulR32M32Imm32SegEffect p (8 + am.tail.length) base (gprNumber 0 (rexR rex.toBitVec) reg) am imm)) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [imulR32M32Imm32SegEffect_components]; simp [Component.Covers]) _)
    (imul_r32_m32_imm32_rex_seg_effect_step p r base rex hrex reg am hv hx hb imm)

theorem imul_r16_m16_imm16_seg_effect_step [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 16) :
    StepEffect (SegLoadPre p r base (fun s => am.addr s (p + BitVec.ofNat 64 (6 + am.tail.length))) 2)
      (codeRange p (r.prefixByte :: 0x66 :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 16 imm)))
      (imulR16M16Imm16SegEffect p (6 + am.tail.length) base (gprNumber 0 0 reg) am imm) := by
  rintro s h hcode ⟨hp, ⟨hseg, hbase⟩, hread⟩
  subst hp hbase
  have hlow : s.RIP.toNat + (6 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append, immBytes_length] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [r.prefixByte, 0x66] =
      withSeg (scanContext s.DS (PrefixSegments.ofState s) [0x66]) (r.select (PrefixSegments.ofState s)) := by
    rw [scanContext_seg_cons _ _ r [0x66]
      (noSegPrefix_cons noSegPrefix_66 noSegPrefix_nil)]
  have hstep := imul_r16_m16_imm16_step s h [r.prefixByte, 0x66] (scanPrefix_seg_cons r (by simpa using scanPrefix_66)) (by simp)
    (by rw [hsc]; exact rfl)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg am hv
    (by rw [hsc]; exact (AddrContext.osz _ am hx hb).withSeg hseg) imm
    hcode.bytesAt hlow (by rw [hsc, segAddr_withSeg]; exact hread)
  simp only [hsc, segAddr_withSeg] at hstep
  have hdst : gprNumber (withSeg (scanContext s.DS (PrefixSegments.ofState s) [0x66]) (r.select (PrefixSegments.ofState s))).rex_r4 (withSeg (scanContext s.DS (PrefixSegments.ofState s) [0x66]) (r.select (PrefixSegments.ofState s))).rex_r3 reg =
      (gprNumber 0 0 reg) := rfl
  rw [hdst] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_loadWriteOutputs h _ _ _ _ _,
    ⟨afterStep_loadWriteOutputs_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_loadWriteOutputs s _ _ _ _ _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self_merge, imulSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]
    rfl
  · simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    exact imulFlags_allows _ _ _

theorem imul_r16_m16_imm16_seg_triple_of_bytes [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 16) :
    Triple (SegLoadPre p r base (fun s => am.addr s (p + BitVec.ofNat 64 (6 + am.tail.length))) 2)
      (codeRange p (r.prefixByte :: 0x66 :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 16 imm)))
      (Effect.post (imulR16M16Imm16SegEffect p (6 + am.tail.length) base (gprNumber 0 0 reg) am imm)) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [imulR16M16Imm16SegEffect_components]; simp [Component.Covers]) _)
    (imul_r16_m16_imm16_seg_effect_step p r base reg am hv hx hb imm)

theorem imul_r16_m16_imm16_rex_seg_effect_step [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 16) :
    StepEffect (SegLoadPre p r base (fun s => am.addr s (p + BitVec.ofNat 64 (7 + am.tail.length))) 2)
      (codeRange p (r.prefixByte :: 0x66 :: rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 16 imm)))
      (imulR16M16Imm16SegEffect p (7 + am.tail.length) base (gprNumber 0 (rexR rex.toBitVec) reg) am imm) := by
  have hr := hrex.rexPrefix
  rintro s h hcode ⟨hp, ⟨hseg, hbase⟩, hread⟩
  subst hp hbase
  have hlow : s.RIP.toNat + (7 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append, immBytes_length] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [r.prefixByte, 0x66, rex] =
      withSeg (oszRexContext s.DS rex.toBitVec) (r.select (PrefixSegments.ofState s)) := by
    rw [scanContext_seg_cons _ _ r [0x66, rex]
      (noSegPrefix_cons noSegPrefix_66 (noSegPrefix_cons hr.noSegPrefix noSegPrefix_nil)), scanContext_66_rex _ _ hr]
  have hstep := imul_r16_m16_imm16_step s h [r.prefixByte, 0x66, rex] (scanPrefix_seg_cons r (by simp [scanPrefix_66, hr.scanPrefix])) (by simp)
    (by rw [hsc]; exact hrex.operand_size_osz s.DS)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg am hv
    (by rw [hsc]; exact (AddrContext.oszRex _ _ am hx hb).withSeg hseg) imm
    hcode.bytesAt hlow (by rw [hsc, segAddr_withSeg]; exact hread)
  simp only [hsc, segAddr_withSeg] at hstep
  have hdst : gprNumber (withSeg (oszRexContext s.DS rex.toBitVec) (r.select (PrefixSegments.ofState s))).rex_r4 (withSeg (oszRexContext s.DS rex.toBitVec) (r.select (PrefixSegments.ofState s))).rex_r3 reg =
      (gprNumber 0 (rexR rex.toBitVec) reg) := rfl
  rw [hdst] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_loadWriteOutputs h _ _ _ _ _,
    ⟨afterStep_loadWriteOutputs_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_loadWriteOutputs s _ _ _ _ _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self_merge, imulSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]
    rfl
  · simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    exact imulFlags_allows _ _ _

theorem imul_r16_m16_imm16_rex_seg_triple_of_bytes [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 16) :
    Triple (SegLoadPre p r base (fun s => am.addr s (p + BitVec.ofNat 64 (7 + am.tail.length))) 2)
      (codeRange p (r.prefixByte :: 0x66 :: rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 16 imm)))
      (Effect.post (imulR16M16Imm16SegEffect p (7 + am.tail.length) base (gprNumber 0 (rexR rex.toBitVec) reg) am imm)) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [imulR16M16Imm16SegEffect_components]; simp [Component.Covers]) _)
    (imul_r16_m16_imm16_rex_seg_effect_step p r base rex hrex reg am hv hx hb imm)

theorem imul_r64_m64_imm32_a32_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32) :
    StepEffect (σ := σ) (DataLoadPre p (fun s => am.addr32 s (p + BitVec.ofNat 64 (8 + am.tail.length))) 8)
      (codeRange p (0x67 :: rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)))
      (imulR64M64Imm32A32Effect p (8 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am imm) := by
  have hr := hrex.rexPrefix
  rintro s h hcode ⟨hp, hread⟩
  subst hp
  have hlow : s.RIP.toNat + (8 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append, immBytes_length] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [0x67, rex] =
      withAsz (rexContext s.DS rex.toBitVec) := by
    rw [scanContext_asz_cons, scanContext_rex _ _ hr]
  have hstep := imul_r_m_imm32_a32_step_data s h [0x67, rex] (scanPrefix_asz_cons (by simpa using hr.scanPrefix)) (by simp) 64 (.inl rfl)
    (by rw [hsc]; exact hrex.operand_size s.DS)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg am hv
    (by rw [hsc]; exact (AddrContext.rex _ _ am hx hb).toSeg.withAsz) imm
    hcode.bytesAt hlow (by rw [hsc]; exact hread)
  simp only [hsc] at hstep
  have hdst : gprNumber (withAsz (rexContext s.DS rex.toBitVec)).rex_r4 (withAsz (rexContext s.DS rex.toBitVec)).rex_r3 reg =
      (gprNumber 0 (rexR rex.toBitVec) reg) := rfl
  rw [hdst] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_loadWriteOutputs h _ _ _ _ _,
    ⟨afterStep_loadWriteOutputs_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_loadWriteOutputs s _ _ _ _ _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self, imulSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]
    rfl
  · simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    exact imulFlags_allows _ _ _

theorem imul_r64_m64_imm32_a32_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32) :
    StepExact (σ := σ) (DataLoadPre p (fun s => am.addr32 s (p + BitVec.ofNat 64 (8 + am.tail.length))) 8)
      (codeRange p (0x67 :: rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)))
      (imulR64M64Imm32A32Effect p (8 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am imm) := by
  refine StepExact.of_keeps ?_ (fun _ _ => by simp [imulR64M64Imm32A32Effect_components, Component.isMem])
  have hr := hrex.rexPrefix
  rintro s h hcode ⟨hp, hread⟩
  subst hp
  have hlow : s.RIP.toNat + (8 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append, immBytes_length] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [0x67, rex] =
      withAsz (rexContext s.DS rex.toBitVec) := by
    rw [scanContext_asz_cons, scanContext_rex _ _ hr]
  have hstep := imul_r_m_imm32_a32_step_data s h [0x67, rex] (scanPrefix_asz_cons (by simpa using hr.scanPrefix)) (by simp) 64 (.inl rfl)
    (by rw [hsc]; exact hrex.operand_size s.DS)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg am hv
    (by rw [hsc]; exact (AddrContext.rex _ _ am hx hb).toSeg.withAsz) imm
    hcode.bytesAt hlow (by rw [hsc]; exact hread)
  simp only [hsc] at hstep
  exact ⟨_, hstep, rfl⟩

theorem imul_r64_m64_imm32_a32_effect_step [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32) :
    StepEffect (LoadPre p (fun s => am.addr32 s (p + BitVec.ofNat 64 (8 + am.tail.length))) 8)
      (codeRange p (0x67 :: rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)))
      (imulR64M64Imm32A32Effect p (8 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am imm) :=
  (imul_r64_m64_imm32_a32_effect_step_data p rex hrex reg am hv hx hb imm).mono_pre fun _ h => h.data

theorem imul_r64_m64_imm32_a32_triple_of_bytes [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32) :
    Triple (LoadPre p (fun s => am.addr32 s (p + BitVec.ofNat 64 (8 + am.tail.length))) 8)
      (codeRange p (0x67 :: rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)))
      (Effect.post (imulR64M64Imm32A32Effect p (8 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am imm)) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [imulR64M64Imm32A32Effect_components]; simp [Component.Covers]) _)
    (imul_r64_m64_imm32_a32_effect_step p rex hrex reg am hv hx hb imm)

theorem imul_r32_m32_imm32_a32_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 32) :
    StepEffect (σ := σ) (DataLoadPre p (fun s => am.addr32 s (p + BitVec.ofNat 64 (7 + am.tail.length))) 4)
      (codeRange p (0x67 :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)))
      (imulR32M32Imm32A32Effect p (7 + am.tail.length)
        (gprNumber 0 0 reg) am imm) := by
  rintro s h hcode ⟨hp, hread⟩
  subst hp
  have hlow : s.RIP.toNat + (7 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append, immBytes_length] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [0x67] =
      withAsz (scanContext s.DS (PrefixSegments.ofState s) []) := by
    rw [scanContext_asz_cons]
  have hstep := imul_r_m_imm32_a32_step_data s h [0x67] (scanPrefix_asz_cons (by simp)) (by simp) 32 (.inr rfl)
    (by rw [hsc]; exact rfl)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg am hv
    (by rw [hsc]; exact (AddrContext.legacy _ am hx hb).toSeg.withAsz) imm
    hcode.bytesAt hlow (by rw [hsc]; exact hread)
  simp only [hsc] at hstep
  have hdst : gprNumber (withAsz (scanContext s.DS (PrefixSegments.ofState s) [])).rex_r4 (withAsz (scanContext s.DS (PrefixSegments.ofState s) [])).rex_r3 reg =
      (gprNumber 0 0 reg) := rfl
  rw [hdst] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_loadWriteOutputs h _ _ _ _ _,
    ⟨afterStep_loadWriteOutputs_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_loadWriteOutputs s _ _ _ _ _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self32, imulSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]
    rfl
  · simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    exact imulFlags_allows _ _ _

theorem imul_r32_m32_imm32_a32_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 32) :
    StepExact (σ := σ) (DataLoadPre p (fun s => am.addr32 s (p + BitVec.ofNat 64 (7 + am.tail.length))) 4)
      (codeRange p (0x67 :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)))
      (imulR32M32Imm32A32Effect p (7 + am.tail.length)
        (gprNumber 0 0 reg) am imm) := by
  refine StepExact.of_keeps ?_ (fun _ _ => by simp [imulR32M32Imm32A32Effect_components, Component.isMem])
  rintro s h hcode ⟨hp, hread⟩
  subst hp
  have hlow : s.RIP.toNat + (7 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append, immBytes_length] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [0x67] =
      withAsz (scanContext s.DS (PrefixSegments.ofState s) []) := by
    rw [scanContext_asz_cons]
  have hstep := imul_r_m_imm32_a32_step_data s h [0x67] (scanPrefix_asz_cons (by simp)) (by simp) 32 (.inr rfl)
    (by rw [hsc]; exact rfl)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg am hv
    (by rw [hsc]; exact (AddrContext.legacy _ am hx hb).toSeg.withAsz) imm
    hcode.bytesAt hlow (by rw [hsc]; exact hread)
  simp only [hsc] at hstep
  exact ⟨_, hstep, rfl⟩

theorem imul_r32_m32_imm32_a32_effect_step [Bindings] (p : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 32) :
    StepEffect (LoadPre p (fun s => am.addr32 s (p + BitVec.ofNat 64 (7 + am.tail.length))) 4)
      (codeRange p (0x67 :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)))
      (imulR32M32Imm32A32Effect p (7 + am.tail.length)
        (gprNumber 0 0 reg) am imm) :=
  (imul_r32_m32_imm32_a32_effect_step_data p reg am hv hx hb imm).mono_pre fun _ h => h.data

theorem imul_r32_m32_imm32_a32_triple_of_bytes [Bindings] (p : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 32) :
    Triple (LoadPre p (fun s => am.addr32 s (p + BitVec.ofNat 64 (7 + am.tail.length))) 4)
      (codeRange p (0x67 :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)))
      (Effect.post (imulR32M32Imm32A32Effect p (7 + am.tail.length)
        (gprNumber 0 0 reg) am imm)) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [imulR32M32Imm32A32Effect_components]; simp [Component.Covers]) _)
    (imul_r32_m32_imm32_a32_effect_step p reg am hv hx hb imm)

theorem imul_r32_m32_imm32_rex_a32_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32) :
    StepEffect (σ := σ) (DataLoadPre p (fun s => am.addr32 s (p + BitVec.ofNat 64 (8 + am.tail.length))) 4)
      (codeRange p (0x67 :: rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)))
      (imulR32M32Imm32A32Effect p (8 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am imm) := by
  have hr := hrex.rexPrefix
  rintro s h hcode ⟨hp, hread⟩
  subst hp
  have hlow : s.RIP.toNat + (8 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append, immBytes_length] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [0x67, rex] =
      withAsz (rexContext s.DS rex.toBitVec) := by
    rw [scanContext_asz_cons, scanContext_rex _ _ hr]
  have hstep := imul_r_m_imm32_a32_step_data s h [0x67, rex] (scanPrefix_asz_cons (by simpa using hr.scanPrefix)) (by simp) 32 (.inr rfl)
    (by rw [hsc]; exact hrex.operand_size s.DS)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg am hv
    (by rw [hsc]; exact (AddrContext.rex _ _ am hx hb).toSeg.withAsz) imm
    hcode.bytesAt hlow (by rw [hsc]; exact hread)
  simp only [hsc] at hstep
  have hdst : gprNumber (withAsz (rexContext s.DS rex.toBitVec)).rex_r4 (withAsz (rexContext s.DS rex.toBitVec)).rex_r3 reg =
      (gprNumber 0 (rexR rex.toBitVec) reg) := rfl
  rw [hdst] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_loadWriteOutputs h _ _ _ _ _,
    ⟨afterStep_loadWriteOutputs_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_loadWriteOutputs s _ _ _ _ _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self32, imulSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]
    rfl
  · simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    exact imulFlags_allows _ _ _

theorem imul_r32_m32_imm32_rex_a32_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32) :
    StepExact (σ := σ) (DataLoadPre p (fun s => am.addr32 s (p + BitVec.ofNat 64 (8 + am.tail.length))) 4)
      (codeRange p (0x67 :: rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)))
      (imulR32M32Imm32A32Effect p (8 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am imm) := by
  refine StepExact.of_keeps ?_ (fun _ _ => by simp [imulR32M32Imm32A32Effect_components, Component.isMem])
  have hr := hrex.rexPrefix
  rintro s h hcode ⟨hp, hread⟩
  subst hp
  have hlow : s.RIP.toNat + (8 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append, immBytes_length] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [0x67, rex] =
      withAsz (rexContext s.DS rex.toBitVec) := by
    rw [scanContext_asz_cons, scanContext_rex _ _ hr]
  have hstep := imul_r_m_imm32_a32_step_data s h [0x67, rex] (scanPrefix_asz_cons (by simpa using hr.scanPrefix)) (by simp) 32 (.inr rfl)
    (by rw [hsc]; exact hrex.operand_size s.DS)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg am hv
    (by rw [hsc]; exact (AddrContext.rex _ _ am hx hb).toSeg.withAsz) imm
    hcode.bytesAt hlow (by rw [hsc]; exact hread)
  simp only [hsc] at hstep
  exact ⟨_, hstep, rfl⟩

theorem imul_r32_m32_imm32_rex_a32_effect_step [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32) :
    StepEffect (LoadPre p (fun s => am.addr32 s (p + BitVec.ofNat 64 (8 + am.tail.length))) 4)
      (codeRange p (0x67 :: rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)))
      (imulR32M32Imm32A32Effect p (8 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am imm) :=
  (imul_r32_m32_imm32_rex_a32_effect_step_data p rex hrex reg am hv hx hb imm).mono_pre fun _ h => h.data

theorem imul_r32_m32_imm32_rex_a32_triple_of_bytes [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32) :
    Triple (LoadPre p (fun s => am.addr32 s (p + BitVec.ofNat 64 (8 + am.tail.length))) 4)
      (codeRange p (0x67 :: rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)))
      (Effect.post (imulR32M32Imm32A32Effect p (8 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am imm)) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [imulR32M32Imm32A32Effect_components]; simp [Component.Covers]) _)
    (imul_r32_m32_imm32_rex_a32_effect_step p rex hrex reg am hv hx hb imm)

theorem imul_r16_m16_imm16_a32_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 16) :
    StepEffect (σ := σ) (DataLoadPre p (fun s => am.addr32 s (p + BitVec.ofNat 64 (6 + am.tail.length))) 2)
      (codeRange p (0x67 :: 0x66 :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 16 imm)))
      (imulR16M16Imm16A32Effect p (6 + am.tail.length)
        (gprNumber 0 0 reg) am imm) := by
  rintro s h hcode ⟨hp, hread⟩
  subst hp
  have hlow : s.RIP.toNat + (6 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append, immBytes_length] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [0x67, 0x66] =
      withAsz (scanContext s.DS (PrefixSegments.ofState s) [0x66]) := by
    rw [scanContext_asz_cons]
  have hstep := imul_r16_m16_imm16_a32_step_data s h [0x67, 0x66] (scanPrefix_asz_cons (by simpa using scanPrefix_66)) (by simp)
    (by rw [hsc]; exact rfl)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg am hv
    (by rw [hsc]; exact (AddrContext.osz _ am hx hb).toSeg.withAsz) imm
    hcode.bytesAt hlow (by rw [hsc]; exact hread)
  simp only [hsc] at hstep
  have hdst : gprNumber (withAsz (scanContext s.DS (PrefixSegments.ofState s) [0x66])).rex_r4 (withAsz (scanContext s.DS (PrefixSegments.ofState s) [0x66])).rex_r3 reg =
      (gprNumber 0 0 reg) := rfl
  rw [hdst] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_loadWriteOutputs h _ _ _ _ _,
    ⟨afterStep_loadWriteOutputs_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_loadWriteOutputs s _ _ _ _ _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self_merge, imulSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]
    rfl
  · simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    exact imulFlags_allows _ _ _

theorem imul_r16_m16_imm16_a32_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 16) :
    StepExact (σ := σ) (DataLoadPre p (fun s => am.addr32 s (p + BitVec.ofNat 64 (6 + am.tail.length))) 2)
      (codeRange p (0x67 :: 0x66 :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 16 imm)))
      (imulR16M16Imm16A32Effect p (6 + am.tail.length)
        (gprNumber 0 0 reg) am imm) := by
  refine StepExact.of_keeps ?_ (fun _ _ => by simp [imulR16M16Imm16A32Effect_components, Component.isMem])
  rintro s h hcode ⟨hp, hread⟩
  subst hp
  have hlow : s.RIP.toNat + (6 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append, immBytes_length] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [0x67, 0x66] =
      withAsz (scanContext s.DS (PrefixSegments.ofState s) [0x66]) := by
    rw [scanContext_asz_cons]
  have hstep := imul_r16_m16_imm16_a32_step_data s h [0x67, 0x66] (scanPrefix_asz_cons (by simpa using scanPrefix_66)) (by simp)
    (by rw [hsc]; exact rfl)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg am hv
    (by rw [hsc]; exact (AddrContext.osz _ am hx hb).toSeg.withAsz) imm
    hcode.bytesAt hlow (by rw [hsc]; exact hread)
  simp only [hsc] at hstep
  exact ⟨_, hstep, rfl⟩

theorem imul_r16_m16_imm16_a32_effect_step [Bindings] (p : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 16) :
    StepEffect (LoadPre p (fun s => am.addr32 s (p + BitVec.ofNat 64 (6 + am.tail.length))) 2)
      (codeRange p (0x67 :: 0x66 :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 16 imm)))
      (imulR16M16Imm16A32Effect p (6 + am.tail.length)
        (gprNumber 0 0 reg) am imm) :=
  (imul_r16_m16_imm16_a32_effect_step_data p reg am hv hx hb imm).mono_pre fun _ h => h.data

theorem imul_r16_m16_imm16_a32_triple_of_bytes [Bindings] (p : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 16) :
    Triple (LoadPre p (fun s => am.addr32 s (p + BitVec.ofNat 64 (6 + am.tail.length))) 2)
      (codeRange p (0x67 :: 0x66 :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 16 imm)))
      (Effect.post (imulR16M16Imm16A32Effect p (6 + am.tail.length)
        (gprNumber 0 0 reg) am imm)) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [imulR16M16Imm16A32Effect_components]; simp [Component.Covers]) _)
    (imul_r16_m16_imm16_a32_effect_step p reg am hv hx hb imm)

theorem imul_r16_m16_imm16_rex_a32_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 16) :
    StepEffect (σ := σ) (DataLoadPre p (fun s => am.addr32 s (p + BitVec.ofNat 64 (7 + am.tail.length))) 2)
      (codeRange p (0x67 :: 0x66 :: rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 16 imm)))
      (imulR16M16Imm16A32Effect p (7 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am imm) := by
  have hr := hrex.rexPrefix
  rintro s h hcode ⟨hp, hread⟩
  subst hp
  have hlow : s.RIP.toNat + (7 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append, immBytes_length] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [0x67, 0x66, rex] =
      withAsz (oszRexContext s.DS rex.toBitVec) := by
    rw [scanContext_asz_cons, scanContext_66_rex _ _ hr]
  have hstep := imul_r16_m16_imm16_a32_step_data s h [0x67, 0x66, rex] (scanPrefix_asz_cons (by simp [scanPrefix_66, hr.scanPrefix])) (by simp)
    (by rw [hsc]; exact hrex.operand_size_osz s.DS)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg am hv
    (by rw [hsc]; exact (AddrContext.oszRex _ _ am hx hb).toSeg.withAsz) imm
    hcode.bytesAt hlow (by rw [hsc]; exact hread)
  simp only [hsc] at hstep
  have hdst : gprNumber (withAsz (oszRexContext s.DS rex.toBitVec)).rex_r4 (withAsz (oszRexContext s.DS rex.toBitVec)).rex_r3 reg =
      (gprNumber 0 (rexR rex.toBitVec) reg) := rfl
  rw [hdst] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_loadWriteOutputs h _ _ _ _ _,
    ⟨afterStep_loadWriteOutputs_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_loadWriteOutputs s _ _ _ _ _⟩⟩
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self_merge, imulSpec, Operand.read_afterFetches,
      Operand.read_beforeFetch]
    rfl
  · simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    exact imulFlags_allows _ _ _

theorem imul_r16_m16_imm16_rex_a32_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 16) :
    StepExact (σ := σ) (DataLoadPre p (fun s => am.addr32 s (p + BitVec.ofNat 64 (7 + am.tail.length))) 2)
      (codeRange p (0x67 :: 0x66 :: rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 16 imm)))
      (imulR16M16Imm16A32Effect p (7 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am imm) := by
  refine StepExact.of_keeps ?_ (fun _ _ => by simp [imulR16M16Imm16A32Effect_components, Component.isMem])
  have hr := hrex.rexPrefix
  rintro s h hcode ⟨hp, hread⟩
  subst hp
  have hlow : s.RIP.toNat + (7 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append, immBytes_length] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [0x67, 0x66, rex] =
      withAsz (oszRexContext s.DS rex.toBitVec) := by
    rw [scanContext_asz_cons, scanContext_66_rex _ _ hr]
  have hstep := imul_r16_m16_imm16_a32_step_data s h [0x67, 0x66, rex] (scanPrefix_asz_cons (by simp [scanPrefix_66, hr.scanPrefix])) (by simp)
    (by rw [hsc]; exact hrex.operand_size_osz s.DS)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg am hv
    (by rw [hsc]; exact (AddrContext.oszRex _ _ am hx hb).toSeg.withAsz) imm
    hcode.bytesAt hlow (by rw [hsc]; exact hread)
  simp only [hsc] at hstep
  exact ⟨_, hstep, rfl⟩

theorem imul_r16_m16_imm16_rex_a32_effect_step [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 16) :
    StepEffect (LoadPre p (fun s => am.addr32 s (p + BitVec.ofNat 64 (7 + am.tail.length))) 2)
      (codeRange p (0x67 :: 0x66 :: rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 16 imm)))
      (imulR16M16Imm16A32Effect p (7 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am imm) :=
  (imul_r16_m16_imm16_rex_a32_effect_step_data p rex hrex reg am hv hx hb imm).mono_pre fun _ h => h.data

theorem imul_r16_m16_imm16_rex_a32_triple_of_bytes [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 16) :
    Triple (LoadPre p (fun s => am.addr32 s (p + BitVec.ofNat 64 (7 + am.tail.length))) 2)
      (codeRange p (0x67 :: 0x66 :: rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 16 imm)))
      (Effect.post (imulR16M16Imm16A32Effect p (7 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am imm)) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [imulR16M16Imm16A32Effect_components]; simp [Component.Covers]) _)
    (imul_r16_m16_imm16_rex_a32_effect_step p rex hrex reg am hv hx hb imm)

theorem imul_r64_m64_imm32_triple [Bindings] (p : BitVec 64) (dst : BitVec 4) (am : AddrMode)
    (hv : am.Valid) (imm : BitVec 32) :
    Triple (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (encodeImulR64M64Imm32 dst am imm).length)) 8)
      (codeRange p (encodeImulR64M64Imm32 dst am imm))
      (Effect.post (imulR64M64Imm32Effect p (encodeImulR64M64Imm32 dst am imm).length (dst.setWidth 5) am imm)) := by
  obtain ⟨hrex, hr, hx, hb⟩ := am.rexByte_true_spec dst
  have := imul_r64_m64_imm32_triple_of_bytes p _ hrex (regLow dst) am hv hx hb imm
  rw [hr, gprNumber_reg] at this
  unfold encodeImulR64M64Imm32
  rw [show (am.rexByte true dst :: 0x69 :: am.modrm (regLow dst) :: (am.tail ++ immBytes 32 imm)).length =
    7 + am.tail.length by simp; omega]
  exact this

theorem imul_r32_m32_imm32_triple [Bindings] (p : BitVec 64) (dst : BitVec 4) (am : AddrMode)
    (hv : am.Valid) (imm : BitVec 32) :
    Triple (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (encodeImulR32M32Imm32 dst am imm).length)) 4)
      (codeRange p (encodeImulR32M32Imm32 dst am imm))
      (Effect.post (imulR32M32Imm32Effect p (encodeImulR32M32Imm32 dst am imm).length (dst.setWidth 5) am imm)) := by
  unfold encodeImulR32M32Imm32
  split
  · rename_i hc
    obtain ⟨hr, hx, hb⟩ := hc
    have := imul_r32_m32_imm32_triple_of_bytes p (regLow dst) am hv hx hb imm
    rw [show gprNumber 0 0 (regLow dst) = dst.setWidth 5 by rw [← gprNumber_reg dst, hr]] at this
    rw [show (0x69 :: am.modrm (regLow dst) :: (am.tail ++ immBytes 32 imm)).length =
      6 + am.tail.length by simp; omega]
    exact this
  · obtain ⟨hrex, hr, hx, hb⟩ := am.rexByte_false_spec dst
    have := imul_r32_m32_imm32_rex_triple_of_bytes p _ hrex (regLow dst) am hv hx hb imm
    rw [hr, gprNumber_reg] at this
    rw [show (am.rexByte false dst :: 0x69 :: am.modrm (regLow dst) :: (am.tail ++ immBytes 32 imm)).length =
      7 + am.tail.length by simp; omega]
    exact this

theorem imul_r16_m16_imm16_triple [Bindings] (p : BitVec 64) (dst : BitVec 4) (am : AddrMode)
    (hv : am.Valid) (imm : BitVec 16) :
    Triple (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (encodeImulR16M16Imm16 dst am imm).length)) 2)
      (codeRange p (encodeImulR16M16Imm16 dst am imm))
      (Effect.post (imulR16M16Imm16Effect p (encodeImulR16M16Imm16 dst am imm).length (dst.setWidth 5) am imm)) := by
  unfold encodeImulR16M16Imm16
  split
  · rename_i hc
    obtain ⟨hr, hx, hb⟩ := hc
    have := imul_r16_m16_imm16_triple_of_bytes p (regLow dst) am hv hx hb imm
    rw [show gprNumber 0 0 (regLow dst) = dst.setWidth 5 by rw [← gprNumber_reg dst, hr]] at this
    rw [show (0x66 :: 0x69 :: am.modrm (regLow dst) :: (am.tail ++ immBytes 16 imm)).length =
      5 + am.tail.length by simp; omega]
    exact this
  · obtain ⟨hrex, hr, hx, hb⟩ := am.rexByte_false_spec dst
    have := imul_r16_m16_imm16_rex_triple_of_bytes p _ hrex (regLow dst) am hv hx hb imm
    rw [hr, gprNumber_reg] at this
    rw [show (0x66 :: am.rexByte false dst :: 0x69 :: am.modrm (regLow dst) :: (am.tail ++ immBytes 16 imm)).length =
      6 + am.tail.length by simp; omega]
    exact this

theorem imul_r64_m64_imm32_seg_triple [Bindings] (p : BitVec 64) (r : SegReg) (base : BitVec 64)
    (dst : BitVec 4) (am : AddrMode) (hv : am.Valid) (imm : BitVec 32) :
    Triple (SegLoadPre p r base (fun s => am.addr s (p + BitVec.ofNat 64 (r.prefixByte :: encodeImulR64M64Imm32 dst am imm).length)) 8)
      (codeRange p (r.prefixByte :: encodeImulR64M64Imm32 dst am imm))
      (Effect.post (imulR64M64Imm32SegEffect p (r.prefixByte :: encodeImulR64M64Imm32 dst am imm).length base
        (dst.setWidth 5) am imm)) := by
  obtain ⟨hrex, hr, hx, hb⟩ := am.rexByte_true_spec dst
  have := imul_r64_m64_imm32_seg_triple_of_bytes p r base _ hrex (regLow dst) am hv hx hb imm
  rw [hr, gprNumber_reg] at this
  unfold encodeImulR64M64Imm32
  rw [show (r.prefixByte :: am.rexByte true dst :: 0x69 :: am.modrm (regLow dst) ::
    (am.tail ++ immBytes 32 imm)).length = 8 + am.tail.length by simp; omega]
  exact this

theorem imul_r32_m32_imm32_seg_triple [Bindings] (p : BitVec 64) (r : SegReg) (base : BitVec 64)
    (dst : BitVec 4) (am : AddrMode) (hv : am.Valid) (imm : BitVec 32) :
    Triple (SegLoadPre p r base (fun s => am.addr s (p + BitVec.ofNat 64 (r.prefixByte :: encodeImulR32M32Imm32 dst am imm).length)) 4)
      (codeRange p (r.prefixByte :: encodeImulR32M32Imm32 dst am imm))
      (Effect.post (imulR32M32Imm32SegEffect p (r.prefixByte :: encodeImulR32M32Imm32 dst am imm).length base
        (dst.setWidth 5) am imm)) := by
  unfold encodeImulR32M32Imm32
  split
  · rename_i hc
    obtain ⟨hr, hx, hb⟩ := hc
    have := imul_r32_m32_imm32_seg_triple_of_bytes p r base (regLow dst) am hv hx hb imm
    rw [show gprNumber 0 0 (regLow dst) = dst.setWidth 5 by rw [← gprNumber_reg dst, hr]] at this
    rw [show (r.prefixByte :: 0x69 :: am.modrm (regLow dst) :: (am.tail ++ immBytes 32 imm)).length =
      7 + am.tail.length by simp; omega]
    exact this
  · obtain ⟨hrex, hr, hx, hb⟩ := am.rexByte_false_spec dst
    have := imul_r32_m32_imm32_rex_seg_triple_of_bytes p r base _ hrex (regLow dst) am hv hx hb imm
    rw [hr, gprNumber_reg] at this
    rw [show (r.prefixByte :: am.rexByte false dst :: 0x69 :: am.modrm (regLow dst) ::
      (am.tail ++ immBytes 32 imm)).length = 8 + am.tail.length by simp; omega]
    exact this

theorem imul_r16_m16_imm16_seg_triple [Bindings] (p : BitVec 64) (r : SegReg) (base : BitVec 64)
    (dst : BitVec 4) (am : AddrMode) (hv : am.Valid) (imm : BitVec 16) :
    Triple (SegLoadPre p r base (fun s => am.addr s (p + BitVec.ofNat 64 (r.prefixByte :: encodeImulR16M16Imm16 dst am imm).length)) 2)
      (codeRange p (r.prefixByte :: encodeImulR16M16Imm16 dst am imm))
      (Effect.post (imulR16M16Imm16SegEffect p (r.prefixByte :: encodeImulR16M16Imm16 dst am imm).length base
        (dst.setWidth 5) am imm)) := by
  unfold encodeImulR16M16Imm16
  split
  · rename_i hc
    obtain ⟨hr, hx, hb⟩ := hc
    have := imul_r16_m16_imm16_seg_triple_of_bytes p r base (regLow dst) am hv hx hb imm
    rw [show gprNumber 0 0 (regLow dst) = dst.setWidth 5 by rw [← gprNumber_reg dst, hr]] at this
    rw [show (r.prefixByte :: 0x66 :: 0x69 :: am.modrm (regLow dst) :: (am.tail ++ immBytes 16 imm)).length =
      6 + am.tail.length by simp; omega]
    exact this
  · obtain ⟨hrex, hr, hx, hb⟩ := am.rexByte_false_spec dst
    have := imul_r16_m16_imm16_rex_seg_triple_of_bytes p r base _ hrex (regLow dst) am hv hx hb imm
    rw [hr, gprNumber_reg] at this
    rw [show (r.prefixByte :: 0x66 :: am.rexByte false dst :: 0x69 :: am.modrm (regLow dst) ::
      (am.tail ++ immBytes 16 imm)).length = 7 + am.tail.length by simp; omega]
    exact this

theorem imul_r64_m64_imm32_a32_triple [Bindings] (p : BitVec 64)
    (dst : BitVec 4) (am : AddrMode) (hv : am.Valid) (imm : BitVec 32) :
    Triple (LoadPre p (fun s => am.addr32 s (p + BitVec.ofNat 64 (0x67 :: encodeImulR64M64Imm32 dst am imm).length)) 8)
      (codeRange p (0x67 :: encodeImulR64M64Imm32 dst am imm))
      (Effect.post (imulR64M64Imm32A32Effect p (0x67 :: encodeImulR64M64Imm32 dst am imm).length
        (dst.setWidth 5) am imm)) := by
  obtain ⟨hrex, hr, hx, hb⟩ := am.rexByte_true_spec dst
  have := imul_r64_m64_imm32_a32_triple_of_bytes p _ hrex (regLow dst) am hv hx hb imm
  rw [hr, gprNumber_reg] at this
  unfold encodeImulR64M64Imm32
  rw [show (0x67 :: am.rexByte true dst :: 0x69 :: am.modrm (regLow dst) ::
    (am.tail ++ immBytes 32 imm)).length = 8 + am.tail.length by simp; omega]
  exact this

theorem imul_r32_m32_imm32_a32_triple [Bindings] (p : BitVec 64)
    (dst : BitVec 4) (am : AddrMode) (hv : am.Valid) (imm : BitVec 32) :
    Triple (LoadPre p (fun s => am.addr32 s (p + BitVec.ofNat 64 (0x67 :: encodeImulR32M32Imm32 dst am imm).length)) 4)
      (codeRange p (0x67 :: encodeImulR32M32Imm32 dst am imm))
      (Effect.post (imulR32M32Imm32A32Effect p (0x67 :: encodeImulR32M32Imm32 dst am imm).length
        (dst.setWidth 5) am imm)) := by
  unfold encodeImulR32M32Imm32
  split
  · rename_i hc
    obtain ⟨hr, hx, hb⟩ := hc
    have := imul_r32_m32_imm32_a32_triple_of_bytes p (regLow dst) am hv hx hb imm
    rw [show gprNumber 0 0 (regLow dst) = dst.setWidth 5 by rw [← gprNumber_reg dst, hr]] at this
    rw [show (0x67 :: 0x69 :: am.modrm (regLow dst) :: (am.tail ++ immBytes 32 imm)).length =
      7 + am.tail.length by simp; omega]
    exact this
  · obtain ⟨hrex, hr, hx, hb⟩ := am.rexByte_false_spec dst
    have := imul_r32_m32_imm32_rex_a32_triple_of_bytes p _ hrex (regLow dst) am hv hx hb imm
    rw [hr, gprNumber_reg] at this
    rw [show (0x67 :: am.rexByte false dst :: 0x69 :: am.modrm (regLow dst) ::
      (am.tail ++ immBytes 32 imm)).length = 8 + am.tail.length by simp; omega]
    exact this

theorem imul_r16_m16_imm16_a32_triple [Bindings] (p : BitVec 64)
    (dst : BitVec 4) (am : AddrMode) (hv : am.Valid) (imm : BitVec 16) :
    Triple (LoadPre p (fun s => am.addr32 s (p + BitVec.ofNat 64 (0x67 :: encodeImulR16M16Imm16 dst am imm).length)) 2)
      (codeRange p (0x67 :: encodeImulR16M16Imm16 dst am imm))
      (Effect.post (imulR16M16Imm16A32Effect p (0x67 :: encodeImulR16M16Imm16 dst am imm).length
        (dst.setWidth 5) am imm)) := by
  unfold encodeImulR16M16Imm16
  split
  · rename_i hc
    obtain ⟨hr, hx, hb⟩ := hc
    have := imul_r16_m16_imm16_a32_triple_of_bytes p (regLow dst) am hv hx hb imm
    rw [show gprNumber 0 0 (regLow dst) = dst.setWidth 5 by rw [← gprNumber_reg dst, hr]] at this
    rw [show (0x67 :: 0x66 :: 0x69 :: am.modrm (regLow dst) :: (am.tail ++ immBytes 16 imm)).length =
      6 + am.tail.length by simp; omega]
    exact this
  · obtain ⟨hrex, hr, hx, hb⟩ := am.rexByte_false_spec dst
    have := imul_r16_m16_imm16_rex_a32_triple_of_bytes p _ hrex (regLow dst) am hv hx hb imm
    rw [hr, gprNumber_reg] at this
    rw [show (0x67 :: 0x66 :: am.rexByte false dst :: 0x69 :: am.modrm (regLow dst) ::
      (am.tail ++ immBytes 16 imm)).length = 7 + am.tail.length by simp; omega]
    exact this

attribute [x86_compose] imulR64M64Imm32Effect imulR32M32Imm32Effect imulR16M16Imm16Effect imulR64M64Imm32SegEffect imulR32M32Imm32SegEffect imulR16M16Imm16SegEffect imulR64M64Imm32A32Effect imulR32M32Imm32A32Effect imulR16M16Imm16A32Effect

@[x86_local] theorem imulR64M64Imm32Effect_local {p : BitVec 64} {len : Nat} {dst : BitVec 5}
    {am : AddrMode} {imm : BitVec 32} :
    Effect.Local (σ := τ) (imulR64M64Imm32Effect p len dst am imm) := by
  effect_local [imulR64M64Imm32Effect, imulFlags]

@[x86_local] theorem imulR64M64Imm32SegEffect_local {p : BitVec 64} {len : Nat} {base : BitVec 64}
    {dst : BitVec 5} {am : AddrMode} {imm : BitVec 32} :
    Effect.Local (imulR64M64Imm32SegEffect p len base dst am imm) := by
  effect_local [imulR64M64Imm32SegEffect, imulFlags]

@[x86_local] theorem imulR64M64Imm32A32Effect_local {p : BitVec 64} {len : Nat}
    {dst : BitVec 5} {am : AddrMode} {imm : BitVec 32} :
    Effect.Local (σ := τ) (imulR64M64Imm32A32Effect p len dst am imm) := by
  effect_local [imulR64M64Imm32A32Effect, imulFlags]

@[x86_local] theorem imulR32M32Imm32Effect_local {p : BitVec 64} {len : Nat} {dst : BitVec 5}
    {am : AddrMode} {imm : BitVec 32} :
    Effect.Local (σ := τ) (imulR32M32Imm32Effect p len dst am imm) := by
  effect_local [imulR32M32Imm32Effect, imulFlags]

@[x86_local] theorem imulR32M32Imm32SegEffect_local {p : BitVec 64} {len : Nat} {base : BitVec 64}
    {dst : BitVec 5} {am : AddrMode} {imm : BitVec 32} :
    Effect.Local (imulR32M32Imm32SegEffect p len base dst am imm) := by
  effect_local [imulR32M32Imm32SegEffect, imulFlags]

@[x86_local] theorem imulR32M32Imm32A32Effect_local {p : BitVec 64} {len : Nat}
    {dst : BitVec 5} {am : AddrMode} {imm : BitVec 32} :
    Effect.Local (σ := τ) (imulR32M32Imm32A32Effect p len dst am imm) := by
  effect_local [imulR32M32Imm32A32Effect, imulFlags]

@[x86_local] theorem imulR16M16Imm16Effect_local {p : BitVec 64} {len : Nat} {dst : BitVec 5}
    {am : AddrMode} {imm : BitVec 16} :
    Effect.Local (σ := τ) (imulR16M16Imm16Effect p len dst am imm) := by
  effect_local [imulR16M16Imm16Effect, imulFlags]

@[x86_local] theorem imulR16M16Imm16SegEffect_local {p : BitVec 64} {len : Nat} {base : BitVec 64}
    {dst : BitVec 5} {am : AddrMode} {imm : BitVec 16} :
    Effect.Local (imulR16M16Imm16SegEffect p len base dst am imm) := by
  effect_local [imulR16M16Imm16SegEffect, imulFlags]

@[x86_local] theorem imulR16M16Imm16A32Effect_local {p : BitVec 64} {len : Nat}
    {dst : BitVec 5} {am : AddrMode} {imm : BitVec 16} :
    Effect.Local (σ := τ) (imulR16M16Imm16A32Effect p len dst am imm) := by
  effect_local [imulR16M16Imm16A32Effect, imulFlags]

end X86Proofs
