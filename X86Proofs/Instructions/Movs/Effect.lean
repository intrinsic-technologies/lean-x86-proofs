import X86Proofs.Instructions.Movs.Operation
import X86Proofs.Program.ReadWrite.RepString
import X86Proofs.Step.StringModel

/-!
# One `movs`, with or without `rep`, on any machine

The effects of one string move of `n` bits (DF = 0, address size 64, no segment override), for any
memory, and the step and exact theorems of any of its encodings from the encoding's step theorem:

- `movsEffect n p len`: `movs` without a prefix at `p` (`len` bytes): the `n` bits at RSI copied
  to RDI, RSI and RDI advanced by `n / 8`, RIP past the instruction. `StepEffect.of_movs`,
  `StepExact.of_movs`: a step that runs `movsSpec n` has this effect, and writes memory exactly
  so.
- `repMovsIterEffect n p len`: one iteration of `rep movs` with RCX ≠ 0: the same move, RCX
  decremented, and RIP past the instruction if RCX reaches 0, else on it (the next iteration).
  `StepEffectRep.of_repMovs`, `StepExactRep.of_repMovs`: a step that runs one iteration
  (`repCount (movsSpec n …)`) from a state ready mid-REP has this effect up to the repeat flag,
  leaves a state ready mid-REP whose flag is `repIterFlag` (RCX still non-zero), and writes memory
  exactly so.

The encodings' theorems are `movsb_effect_step_data` (`Movs/Triple.lean`),
`rep_movsq_iter_effect_step_data` (`Movs/RepTriple.lean`) and the generated ones
(`movsq_effect_step_data`, `rep_movsb_iter_effect_step_data`, …).
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

section Effects

variable {τ : Type} [PhysicalMemory τ]

/-- The effect of `movs` of `n` bits at `p`, an instruction of `len` bytes: RIP = `p + len`, RSI
and RDI advanced by `n / 8`, and the `n` bits at the old RDI set to the `n` bits at the old RSI. -/
def movsEffect (n : Nat) (p : BitVec 64) (len : Nat) (s : X86.State τ) : Effect where
  rip := p + BitVec.ofNat 64 len
  writes := [⟨rsi, rsi.read s + BitVec.ofNat 64 (n / 8)⟩, ⟨rdi, rdi.read s + BitVec.ofNat 64 (n / 8)⟩,
    ⟨(Operand.mem (rdi.read s) : Operand n), (Operand.mem (rsi.read s) : Operand n).read s⟩]

@[simp] theorem movsEffect_components (n : Nat) (p : BitVec 64) (len : Nat) (s : X86.State τ) :
    (movsEffect n p len s).components = [.reg 6, .reg 7, .mem (rdi.read s) (n / 8), .rip] := rfl

/-- The effect of one iteration of `rep movs` of `n` bits at `p` (an instruction of `len` bytes)
with RCX ≠ 0: the move of `movsEffect`, RCX decremented, and RIP past the instruction if RCX
reaches 0, else on it. -/
def repMovsIterEffect (n : Nat) (p : BitVec 64) (len : Nat) (s : X86.State τ) : Effect where
  rip := if rcx.read s - 1 = 0 then p + BitVec.ofNat 64 len else p
  writes := [⟨rsi, rsi.read s + BitVec.ofNat 64 (n / 8)⟩, ⟨rdi, rdi.read s + BitVec.ofNat 64 (n / 8)⟩,
    ⟨rcx, rcx.read s - 1⟩,
    ⟨(Operand.mem (rdi.read s) : Operand n), (Operand.mem (rsi.read s) : Operand n).read s⟩]

@[simp] theorem repMovsIterEffect_components (n : Nat) (p : BitVec 64) (len : Nat)
    (s : X86.State τ) :
    (repMovsIterEffect n p len s).components =
      [.reg 6, .reg 7, .reg 1, .mem (rdi.read s) (n / 8), .rip] :=
  rfl

end Effects

section Facts

variable {σ : Type} [PhysicalMemory σ]

/-- A string move keeps RCX. -/
theorem movsSpec_rcx (n : Nat) (t : X86.State σ) : rcx.read (movsSpec n t) = rcx.read t := by
  simp only [movsSpec]
  rw [Operand.read_write_reg_of_ne _ (by decide), Operand.read_write_reg_of_ne _ (by decide),
    Operand.read_reg_write_mem, Operand.read_reg_dataAccess, Operand.read_reg_dataAccess]

/-- Memory after a step that runs `movsSpec n`: the move. -/
theorem movsStep_external (s : X86.State σ) (len n : Nat) (ip : BitVec 64) :
    (afterStep s len fun t => movsSpec n { t with Next_IP := ip }).external =
      memStore s.external (rdi.read s) ((Operand.mem (rsi.read s) : Operand n).read s) := rfl

/-- Memory after a step that runs one `rep movs` iteration: the move. -/
theorem repMovsStep_external (s : X86.State σ) (len n : Nat) (ip : BitVec 64) :
    (afterStep s len fun t => repCount (movsSpec n { t with Next_IP := ip })).external =
      memStore s.external (rdi.read s) ((Operand.mem (rsi.read s) : Operand n).read s) := rfl

/-- The general-purpose registers after one `movs`: RSI and RDI advanced. -/
theorem movsStep_gpr (s : X86.State σ) (len n : Nat) (ip : BitVec 64) :
    (afterStep s len fun t => movsSpec n { t with Next_IP := ip }).GPR =
      Vector.set (Vector.set s.GPR 6 (s.GPR[6] + BitVec.ofNat _ (n / 8))) 7
        (s.GPR[7] + BitVec.ofNat _ (n / 8)) := by
  simp [afterStep, finishStep, movsSpec, Operand.write, Operand.read,
    dataAccess, afterFetches, beforeFetch, resetStepFields, gprIndex, mergeGPR_64,
    Vector.getElem_set]
  rfl

/-- The general-purpose registers after one `rep movs` iteration: RSI and RDI advanced, RCX
decremented. -/
theorem repMovsStep_gpr (s : X86.State σ) (len n : Nat) (ip : BitVec 64) :
    (afterStep s len fun t => repCount (movsSpec n { t with Next_IP := ip })).GPR =
      Vector.set (Vector.set (Vector.set s.GPR 6 (s.GPR[6] + BitVec.ofNat _ (n / 8))) 7
        (s.GPR[7] + BitVec.ofNat _ (n / 8))) 1 (s.GPR[1] - 1) := by
  simp [repCount, afterStep, finishStep, movsSpec, Operand.write, Operand.read,
    dataAccess, afterFetches, beforeFetch, resetStepFields, gprIndex, mergeGPR_64,
    Vector.getElem_set]
  rfl

/-- The repeat flag after one `rep movs` iteration: RCX still non-zero. -/
theorem repMovsStep_repeat (s : X86.State σ) (len n : Nat) (ip : BitVec 64) :
    (afterStep s len fun t => repCount (movsSpec n { t with Next_IP := ip })).Repeat_String_Operation =
      repIterFlag s := by
  simp only [afterStep, finishStep, repCount, movsSpec_rcx]
  rfl

/-- RIP after one `rep movs` iteration: past the instruction if RCX reaches 0, else on it. -/
theorem repMovsStep_rip (s : X86.State σ) (len n : Nat) (ip : BitVec 64)
    (hmsr : s.«MSRLIST::In_Process» = false) :
    (afterStep s len fun t => repCount (movsSpec n { t with Next_IP := ip })).RIP =
      if rcx.read s - 1 = 0 then ip else s.RIP := by
  simp only [afterStep, finishStep, repCount, movsSpec_rcx]
  simp [movsSpec, Operand.write, dataAccess, afterFetches, beforeFetch, resetStepFields, hmsr]

variable [MemoryLayout σ]

/-- One `movs` changes only RSI, RDI, the bytes stored and RIP (besides the bookkeeping). -/
theorem AgreesExcept.movsStep (s : X86.State σ) (len n : Nat) (ip : BitVec 64) :
    AgreesExcept [.reg 6, .reg 7, .mem (rdi.read s) (n / 8), .rip] s
      (afterStep s len fun t => movsSpec n { t with Next_IP := ip }) := by
  refine ⟨fun c hc hm => ?_, fun cell hcell => ?_, ?_, ?_⟩
  · cases c with
    | reg r =>
      have h6' : r ≠ 6 := fun h => hc (by simp [h])
      have h6 : r.toNat ≠ 6 := fun e => h6' (BitVec.eq_of_toNat_eq e)
      have h7' : r ≠ 7 := fun h => hc (by simp [h])
      have h7 : r.toNat ≠ 7 := fun e => h7' (BitVec.eq_of_toNat_eq e)
      simp [Component.Agrees, movsStep_gpr, gprIndex, Ne.symm h6, Ne.symm h7]
    | flags => rfl
    | rip => exact absurd (by simp) hc
    | mem a len => exact absurd hm (by simp [Component.isMem])
    | xmm x => exact Component.agrees_xmm_of_zmm rfl x
    | mxcsr => rfl
    | fpr x => exact Component.agrees_fpr_of_fp87 rfl x
    | fsw => rfl
    | fcc => rfl
    | ftw => rfl
    | fcw => rfl
    | fsBase => rfl
    | gsBase => rfl
    | fpuPtr => rfl
    | df => rfl
  · rw [movsStep_external]
    exact memStore_cellByte _ _ _ cell (hcell _ (by simp))
  · simp only [fixedPart, afterStep, finishStep, movsSpec, Operand.write, dataAccess, afterFetches,
      beforeFetch, resetStepFields]
  · rw [movsStep_external]
    exact memStore_grows _ _ _

/-- One `rep movs` iteration changes only RSI, RDI, RCX, the bytes stored and RIP (besides the
bookkeeping and the repeat flag). -/
theorem AgreesExcept.repMovsStep (s : X86.State σ) (len n : Nat) (ip : BitVec 64) :
    AgreesExcept [.reg 6, .reg 7, .reg 1, .mem (rdi.read s) (n / 8), .rip] (clearRep s)
      (clearRep (afterStep s len fun t => repCount (movsSpec n { t with Next_IP := ip }))) := by
  refine ⟨fun c hc hm => ?_, fun cell hcell => ?_, ?_, ?_⟩
  · cases c with
    | reg r =>
      have h1' : r ≠ 1 := fun h => hc (by simp [h])
      have h1 : r.toNat ≠ 1 := fun e => h1' (BitVec.eq_of_toNat_eq e)
      have h6' : r ≠ 6 := fun h => hc (by simp [h])
      have h6 : r.toNat ≠ 6 := fun e => h6' (BitVec.eq_of_toNat_eq e)
      have h7' : r ≠ 7 := fun h => hc (by simp [h])
      have h7 : r.toNat ≠ 7 := fun e => h7' (BitVec.eq_of_toNat_eq e)
      simp [Component.Agrees, clearRep, repMovsStep_gpr, gprIndex, Ne.symm h1, Ne.symm h6,
        Ne.symm h7]
    | flags => rfl
    | rip => exact absurd (by simp) hc
    | mem a len => exact absurd hm (by simp [Component.isMem])
    | xmm x => exact Component.agrees_xmm_of_zmm rfl x
    | mxcsr => rfl
    | fpr x => exact Component.agrees_fpr_of_fp87 rfl x
    | fsw => rfl
    | fcc => rfl
    | ftw => rfl
    | fcw => rfl
    | fsBase => rfl
    | gsBase => rfl
    | fpuPtr => rfl
    | df => rfl
  · rw [clearRep_external, clearRep_external, repMovsStep_external]
    exact memStore_cellByte _ _ _ cell (hcell _ (by simp))
  · simp only [fixedPart, clearRep, repCount, afterStep, finishStep, movsSpec,
      Operand.write, dataAccess, afterFetches, beforeFetch, resetStepFields]
  · rw [clearRep_external, clearRep_external, repMovsStep_external]
    exact memStore_grows _ _ _

end Facts

section Steps

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {pre : X86.State σ → Prop} {code : CodeMap} {n : Nat} {p : BitVec 64} {len : Nat}

/--
A step of `movs` of `n` bits at `p` (`len` bytes) with its effect, on any machine with a data
model: if from every ready state with the code and `pre` (which gives `DataMovsPre`) one `step`
runs `movsSpec n` with `Next_IP` = `p + len`, the step reaches a ready state with the effect
`movsEffect n p len`: the bytes at the old RDI read back those at the old RSI, RSI and RDI
advanced, and every other register and storage cell unchanged.
-/
theorem StepEffect.of_movs (hn : n % 8 = 0) (h128 : n ≤ 128)
    (hpre : ∀ s, pre s → DataMovsPre p (n / 8) s)
    (hstep : ∀ s, ReadyToStep s → CodeIn code s → pre s →
      X86.Machine.step s translation events = some (.next (afterStep s len fun t =>
        movsSpec n { t with Next_IP := BitVec.add p (BitVec.ofNat 64 len) }))) :
    StepEffect pre code (movsEffect n p len) := by
  intro s h hcode hs
  have hp := hpre s hs
  have hfixed : fixedPart (afterStep s len fun t =>
      movsSpec n { t with Next_IP := BitVec.add p (BitVec.ofNat 64 len) }) = fixedPart s := by
    simp only [fixedPart, afterStep, finishStep, movsSpec, Operand.write, dataAccess, afterFetches,
      beforeFetch, resetStepFields]
  refine ⟨_, hstep s h hcode hs, h.of_fixedPart_model hfixed
    (DataModel.modelReady_memStore (rdi.read s) ((Operand.mem (rsi.read s) : Operand n).read s)
      h.model hp.write.low hp.write.safe hfixed rfl), ?_, ⟨?_, ?_, ?_⟩, trivial, ?_⟩
  · simp [afterStep, finishStep, movsSpec, Operand.write, dataAccess, afterFetches,
      beforeFetch, resetStepFields, h.ready.repeatClear, h.ready.msr, movsEffect]
  · simp [Operand.read, movsStep_gpr, gprIndex, Vector.getElem_set]
    rfl
  · simp [Operand.read, movsStep_gpr, gprIndex, Vector.getElem_set]
    rfl
  · show Operand.read _ _ = _
    simp only [Operand.read, movsStep_external]
    exact memLoad_memStore_of_accessible _ _ hn h128 _ hp.write.mem hp.write.low
  · rw [movsEffect_components]
    exact AgreesExcept.movsStep s len n _

omit [DataModel σ] in
/-- A step of `movs` writes memory exactly as `movsEffect` says: the memory after it is the start
state's with the `n` bits at RSI stored at RDI. -/
theorem StepExact.of_movs
    (hstep : ∀ s, ReadyToStep s → CodeIn code s → pre s →
      X86.Machine.step s translation events = some (.next (afterStep s len fun t =>
        movsSpec n { t with Next_IP := BitVec.add p (BitVec.ofNat 64 len) }))) :
    StepExact pre code (movsEffect n p len) :=
  StepExact.of_step fun s h hcode hs => ⟨_, hstep s h hcode hs, by
    simp only [movsEffect, applyWrites, List.foldl, Write.apply, Operand.write]
    rfl⟩

/--
One iteration of `rep movs` of `n` bits at `p` (`len` bytes) with its effect, on any machine
with a data model: if from every state ready mid-REP with the code and `pre` (which gives
`DataRepMovsPre`: RCX ≠ 0 among it) one `step` runs one iteration (`repCount (movsSpec n …)`)
with `Next_IP` = `p + len`, the step reaches a state ready mid-REP with the repeat flag
`repIterFlag` (RCX still non-zero) and the effect `repMovsIterEffect n p len` up to the flag.
-/
theorem StepEffectRep.of_repMovs (hn : n % 8 = 0) (h128 : n ≤ 128)
    (hpre : ∀ s, pre s → DataRepMovsPre p (n / 8) s)
    (hstep : ∀ s, ReadyMidRep s → CodeIn code s → pre s →
      X86.Machine.step s translation events = some (.next (afterStep s len fun t =>
        repCount (movsSpec n { t with Next_IP := BitVec.add p (BitVec.ofNat 64 len) })))) :
    StepEffectRep pre code (repMovsIterEffect n p len) repIterFlag := by
  intro s h hcode hs
  have hp := hpre s hs
  have hfixed : fixedPart (clearRep (afterStep s len fun t =>
      repCount (movsSpec n { t with Next_IP := BitVec.add p (BitVec.ofNat 64 len) }))) =
      fixedPart (clearRep s) := by
    simp only [fixedPart, clearRep, repCount, afterStep, finishStep, movsSpec, Operand.write,
      dataAccess, afterFetches, beforeFetch, resetStepFields]
  refine ⟨_, hstep s h hcode hs, ReadyToStep.of_fixedPart_model (s := clearRep s) h hfixed
    (DataModel.modelReady_memStore (rdi.read s) ((Operand.mem (rsi.read s) : Operand n).read s)
      (ReadyToStep.model h) hp.write.low hp.write.safe hfixed rfl),
    repMovsStep_repeat s len n _, ?_, ⟨?_, ?_, ?_, ?_⟩, trivial, ?_⟩
  · rw [clearRep_RIP, repMovsStep_rip s len n _ h.msr, hp.rip]
    rfl
  · rw [Operand.read_clearRep]
    simp [Operand.read, repMovsStep_gpr, gprIndex, Vector.getElem_set]
    rfl
  · rw [Operand.read_clearRep]
    simp [Operand.read, repMovsStep_gpr, gprIndex, Vector.getElem_set]
    rfl
  · rw [Operand.read_clearRep]
    simp [Operand.read, repMovsStep_gpr, gprIndex]
  · show Operand.read _ _ = _
    rw [Operand.read_clearRep]
    simp only [Operand.read, repMovsStep_external]
    exact memLoad_memStore_of_accessible _ _ hn h128 _ hp.write.mem hp.write.low
  · rw [repMovsIterEffect_components]
    exact AgreesExcept.repMovsStep s len n _

omit [DataModel σ] in
/-- One iteration of `rep movs` writes memory exactly as `repMovsIterEffect` says: the memory
after it is the start state's with the `n` bits at RSI stored at RDI. -/
theorem StepExactRep.of_repMovs
    (hstep : ∀ s, ReadyMidRep s → CodeIn code s → pre s →
      X86.Machine.step s translation events = some (.next (afterStep s len fun t =>
        repCount (movsSpec n { t with Next_IP := BitVec.add p (BitVec.ofNat 64 len) })))) :
    StepExactRep pre code (repMovsIterEffect n p len) := by
  intro s h hcode hs s' hs'
  rw [hstep s h hcode hs] at hs'
  cases hs'
  simp only [repMovsIterEffect, applyWrites, List.foldl, Write.apply, Operand.write]
  rfl

end Steps

attribute [x86_compose] movsEffect repMovsIterEffect

/-- `movsEffect` reads only the observable state, at a width of whole bytes. -/
theorem movsEffect_local_of {τ : Type} [PhysicalMemory τ] {n : Nat} (hn : n % 8 = 0)
    {p : BitVec 64} {len : Nat} : Effect.Local (σ := τ) (movsEffect n p len) := by
  effect_local [movsEffect, hn]

/-- `repMovsIterEffect` reads only the observable state, at a width of whole bytes. -/
theorem repMovsIterEffect_local_of {τ : Type} [PhysicalMemory τ] {n : Nat} (hn : n % 8 = 0)
    {p : BitVec 64} {len : Nat} : Effect.Local (σ := τ) (repMovsIterEffect n p len) := by
  effect_local [repMovsIterEffect, hn]

@[x86_local] theorem movsEffect_local8 {τ : Type} [PhysicalMemory τ] {p : BitVec 64} {len : Nat} :
    Effect.Local (σ := τ) (movsEffect 8 p len) :=
  movsEffect_local_of (by decide)

@[x86_local] theorem movsEffect_local16 {τ : Type} [PhysicalMemory τ] {p : BitVec 64} {len : Nat} :
    Effect.Local (σ := τ) (movsEffect 16 p len) :=
  movsEffect_local_of (by decide)

@[x86_local] theorem movsEffect_local32 {τ : Type} [PhysicalMemory τ] {p : BitVec 64} {len : Nat} :
    Effect.Local (σ := τ) (movsEffect 32 p len) :=
  movsEffect_local_of (by decide)

@[x86_local] theorem movsEffect_local64 {τ : Type} [PhysicalMemory τ] {p : BitVec 64} {len : Nat} :
    Effect.Local (σ := τ) (movsEffect 64 p len) :=
  movsEffect_local_of (by decide)

@[x86_local] theorem repMovsIterEffect_local8 {τ : Type} [PhysicalMemory τ] {p : BitVec 64}
    {len : Nat} : Effect.Local (σ := τ) (repMovsIterEffect 8 p len) :=
  repMovsIterEffect_local_of (by decide)

@[x86_local] theorem repMovsIterEffect_local16 {τ : Type} [PhysicalMemory τ] {p : BitVec 64}
    {len : Nat} : Effect.Local (σ := τ) (repMovsIterEffect 16 p len) :=
  repMovsIterEffect_local_of (by decide)

@[x86_local] theorem repMovsIterEffect_local32 {τ : Type} [PhysicalMemory τ] {p : BitVec 64}
    {len : Nat} : Effect.Local (σ := τ) (repMovsIterEffect 32 p len) :=
  repMovsIterEffect_local_of (by decide)

@[x86_local] theorem repMovsIterEffect_local64 {τ : Type} [PhysicalMemory τ] {p : BitVec 64}
    {len : Nat} : Effect.Local (σ := τ) (repMovsIterEffect 64 p len) :=
  repMovsIterEffect_local_of (by decide)

end X86Proofs
