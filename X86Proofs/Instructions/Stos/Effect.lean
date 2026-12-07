import X86Proofs.Instructions.Stos.Operation
import X86Proofs.Program.ReadWrite.RepString
import X86Proofs.Step.StringModel

/-!
# One `stos`, with or without `rep`, on any machine

The effects of one string store of `n` bits (DF = 0, address size 64), for any memory, and the
step and exact theorems of any of its encodings from the encoding's step theorem:

- `stosEffect n p len`: `stos` without a prefix at `p` (`len` bytes): the low `n` bits of RAX
  stored at RDI, RDI advanced by `n / 8`, RIP past the instruction.
  `StepEffect.of_stos`, `StepExact.of_stos`: a step that runs `stosSpec n` has this effect, and
  writes memory exactly so.
- `repStosIterEffect n p len`: one iteration of `rep stos` with RCX ≠ 0: the same store, RCX
  decremented, and RIP past the instruction if RCX reaches 0, else on it (the next iteration).
  `StepEffectRep.of_repStos`, `StepExactRep.of_repStos`: a step that runs one iteration
  (`repCount (stosSpec n …)`) from a state ready mid-REP has this effect up to the repeat flag,
  leaves a state ready mid-REP whose flag is `repIterFlag` (RCX still non-zero), and writes memory
  exactly so.

The encodings' theorems (`stosq_effect_step_data`, `rep_stosq_iter_effect_step_data`, …) are in
the generated `Generated/Str` and `Generated/Rep` files.
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

section Effects

variable {τ : Type} [PhysicalMemory τ]

/-- The effect of `stos` of `n` bits at `p`, an instruction of `len` bytes: RIP = `p + len`, RDI
advanced by `n / 8`, and the `n` bits at the old RDI set to the low `n` bits of RAX. -/
def stosEffect (n : Nat) (p : BitVec 64) (len : Nat) (s : X86.State τ) : Effect where
  rip := p + BitVec.ofNat 64 len
  writes := [⟨rdi, rdi.read s + BitVec.ofNat 64 (n / 8)⟩,
    ⟨(Operand.mem (rdi.read s) : Operand n), (Operand.reg 0 : Operand n).read s⟩]

@[simp] theorem stosEffect_components (n : Nat) (p : BitVec 64) (len : Nat) (s : X86.State τ) :
    (stosEffect n p len s).components = [.reg 7, .mem (rdi.read s) (n / 8), .rip] := rfl

/-- The effect of one iteration of `rep stos` of `n` bits at `p` (an instruction of `len` bytes)
with RCX ≠ 0: the store of `stosEffect`, RCX decremented, and RIP past the instruction if RCX
reaches 0, else on it. -/
def repStosIterEffect (n : Nat) (p : BitVec 64) (len : Nat) (s : X86.State τ) : Effect where
  rip := if rcx.read s - 1 = 0 then p + BitVec.ofNat 64 len else p
  writes := [⟨rdi, rdi.read s + BitVec.ofNat 64 (n / 8)⟩, ⟨rcx, rcx.read s - 1⟩,
    ⟨(Operand.mem (rdi.read s) : Operand n), (Operand.reg 0 : Operand n).read s⟩]

@[simp] theorem repStosIterEffect_components (n : Nat) (p : BitVec 64) (len : Nat)
    (s : X86.State τ) :
    (repStosIterEffect n p len s).components = [.reg 7, .reg 1, .mem (rdi.read s) (n / 8), .rip] :=
  rfl

end Effects

section Facts

variable {σ : Type} [PhysicalMemory σ]

/-- A string store keeps RCX. -/
theorem stosSpec_rcx (n : Nat) (t : X86.State σ) : rcx.read (stosSpec n t) = rcx.read t := by
  simp only [stosSpec]
  rw [Operand.read_write_reg_of_ne _ (by decide), Operand.read_reg_write_mem,
    Operand.read_reg_dataAccess]

/-- Memory after a step that runs `stosSpec n`: the store. -/
theorem stosStep_external (s : X86.State σ) (len n : Nat) (ip : BitVec 64) :
    (afterStep s len fun t => stosSpec n { t with Next_IP := ip }).external =
      memStore s.external (rdi.read s) ((Operand.reg 0 : Operand n).read s) := rfl

/-- Memory after a step that runs one `rep stos` iteration: the store. -/
theorem repStosStep_external (s : X86.State σ) (len n : Nat) (ip : BitVec 64) :
    (afterStep s len fun t => repCount (stosSpec n { t with Next_IP := ip })).external =
      memStore s.external (rdi.read s) ((Operand.reg 0 : Operand n).read s) := rfl

/-- The general-purpose registers after one `rep stos` iteration: RDI advanced, RCX decremented. -/
theorem repStosStep_gpr (s : X86.State σ) (len n : Nat) (ip : BitVec 64) :
    (afterStep s len fun t => repCount (stosSpec n { t with Next_IP := ip })).GPR =
      Vector.set (Vector.set s.GPR 7 (s.GPR[7] + BitVec.ofNat _ (n / 8))) 1 (s.GPR[1] - 1) := by
  simp [repCount, afterStep, finishStep, stosSpec, Operand.write, Operand.read,
    dataAccess, afterFetches, beforeFetch, resetStepFields, gprIndex, mergeGPR_64,
    Vector.getElem_set]
  rfl

/-- The repeat flag after one `rep stos` iteration: RCX still non-zero. -/
theorem repStosStep_repeat (s : X86.State σ) (len n : Nat) (ip : BitVec 64) :
    (afterStep s len fun t => repCount (stosSpec n { t with Next_IP := ip })).Repeat_String_Operation =
      repIterFlag s := by
  simp only [afterStep, finishStep, repCount, stosSpec_rcx]
  rfl

/-- RIP after one `rep stos` iteration: past the instruction if RCX reaches 0, else on it. -/
theorem repStosStep_rip (s : X86.State σ) (len n : Nat) (ip : BitVec 64)
    (hmsr : s.«MSRLIST::In_Process» = false) :
    (afterStep s len fun t => repCount (stosSpec n { t with Next_IP := ip })).RIP =
      if rcx.read s - 1 = 0 then ip else s.RIP := by
  simp only [afterStep, finishStep, repCount, stosSpec_rcx]
  simp [stosSpec, Operand.write, dataAccess, afterFetches, beforeFetch, resetStepFields, hmsr]

variable [MemoryLayout σ]

/-- One `stos` changes only RDI, the bytes stored and RIP (besides the bookkeeping). -/
theorem AgreesExcept.stosStep (s : X86.State σ) (len n : Nat) (ip : BitVec 64) :
    AgreesExcept [.reg 7, .mem (rdi.read s) (n / 8), .rip] s
      (afterStep s len fun t => stosSpec n { t with Next_IP := ip }) := by
  refine (AgreesExcept.of_afterStep s len _ (((((AgreesExcept.of_nextIP _ ip).trans
    (AgreesExcept.of_dataAccess _ "store")).trans
    (AgreesExcept.write_mem _ _ _)).trans
    (AgreesExcept.write_reg _ 7 _)))).mono ?_
  intro c hc
  simp only [List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> simp [afterFetches, beforeFetch, resetStepFields]

/-- One `rep stos` iteration changes only RDI, RCX, the bytes stored and RIP (besides the
bookkeeping and the repeat flag). -/
theorem AgreesExcept.repStosStep (s : X86.State σ) (len n : Nat) (ip : BitVec 64) :
    AgreesExcept [.reg 7, .reg 1, .mem (rdi.read s) (n / 8), .rip] (clearRep s)
      (clearRep (afterStep s len fun t => repCount (stosSpec n { t with Next_IP := ip }))) := by
  refine ⟨fun c hc hm => ?_, fun cell hcell => ?_, ?_, ?_⟩
  · cases c with
    | reg r =>
      have h1' : r ≠ 1 := fun h => hc (by simp [h])
      have h1 : r.toNat ≠ 1 := fun e => h1' (BitVec.eq_of_toNat_eq e)
      have h7' : r ≠ 7 := fun h => hc (by simp [h])
      have h7 : r.toNat ≠ 7 := fun e => h7' (BitVec.eq_of_toNat_eq e)
      simp [Component.Agrees, clearRep, repStosStep_gpr, gprIndex, Ne.symm h1, Ne.symm h7]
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
  · rw [clearRep_external, clearRep_external, repStosStep_external]
    exact memStore_cellByte _ _ _ cell (hcell _ (by simp))
  · simp only [fixedPart, clearRep, repCount, afterStep, finishStep, stosSpec,
      Operand.write, dataAccess, afterFetches, beforeFetch, resetStepFields]
  · rw [clearRep_external, clearRep_external, repStosStep_external]
    exact memStore_grows _ _ _

end Facts

section Steps

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {pre : X86.State σ → Prop} {code : CodeMap} {n : Nat} {p : BitVec 64} {len : Nat}

/--
A step of `stos` of `n` bits at `p` (`len` bytes) with its effect, on any machine with a data
model: if from every ready state with the code and `pre` (which gives `DataStosPre`) one `step`
runs `stosSpec n` with `Next_IP` = `p + len`, the step reaches a ready state with the effect
`stosEffect n p len`: the stored bytes read back RAX, RDI advanced, and every other register and
storage cell unchanged.
-/
theorem StepEffect.of_stos (hn : n % 8 = 0) (h128 : n ≤ 128)
    (hpre : ∀ s, pre s → DataStosPre p (n / 8) s)
    (hstep : ∀ s, ReadyToStep s → CodeIn code s → pre s →
      X86.Machine.step s translation events = some (.next (afterStep s len fun t =>
        stosSpec n { t with Next_IP := BitVec.add p (BitVec.ofNat 64 len) }))) :
    StepEffect pre code (stosEffect n p len) := by
  intro s h hcode hs
  have hp := hpre s hs
  have hfixed : fixedPart (afterStep s len fun t =>
      stosSpec n { t with Next_IP := BitVec.add p (BitVec.ofNat 64 len) }) = fixedPart s := by
    simp only [fixedPart, afterStep, finishStep, stosSpec, Operand.write, dataAccess, afterFetches,
      beforeFetch, resetStepFields]
  refine ⟨_, hstep s h hcode hs, h.of_fixedPart_model hfixed
    (DataModel.modelReady_memStore (rdi.read s) ((Operand.reg 0 : Operand n).read s) h.model
      hp.write.low hp.write.safe hfixed rfl), ?_, ⟨?_, ?_⟩, trivial, ?_⟩
  · simp [afterStep, finishStep, stosSpec, Operand.write, dataAccess, afterFetches,
      beforeFetch, resetStepFields, h.ready.repeatClear, h.ready.msr, stosEffect]
  · rw [Operand.read_afterStep]
    simp [stosSpec, afterFetches, beforeFetch, resetStepFields]
  · show Operand.read _ _ = _
    simp only [Operand.read, stosStep_external]
    exact memLoad_memStore_of_accessible _ _ hn h128 _ hp.write.mem hp.write.low
  · rw [stosEffect_components]
    exact AgreesExcept.stosStep s len n _

omit [DataModel σ] in
/-- A step of `stos` writes memory exactly as `stosEffect` says: the memory after it is the start
state's with RAX's low `n` bits stored at RDI. -/
theorem StepExact.of_stos
    (hstep : ∀ s, ReadyToStep s → CodeIn code s → pre s →
      X86.Machine.step s translation events = some (.next (afterStep s len fun t =>
        stosSpec n { t with Next_IP := BitVec.add p (BitVec.ofNat 64 len) }))) :
    StepExact pre code (stosEffect n p len) :=
  StepExact.of_step fun s h hcode hs => ⟨_, hstep s h hcode hs, by
    simp only [stosEffect, applyWrites, List.foldl, Write.apply, Operand.write]
    rfl⟩

/--
One iteration of `rep stos` of `n` bits at `p` (`len` bytes) with its effect, on any machine
with a data model: if from every state ready mid-REP with the code and `pre` (which gives
`DataRepStosPre`: RCX ≠ 0 among it) one `step` runs one iteration (`repCount (stosSpec n …)`)
with `Next_IP` = `p + len`, the step reaches a state ready mid-REP with the repeat flag
`repIterFlag` (RCX still non-zero) and the effect `repStosIterEffect n p len` up to the flag.
-/
theorem StepEffectRep.of_repStos (hn : n % 8 = 0) (h128 : n ≤ 128)
    (hpre : ∀ s, pre s → DataRepStosPre p (n / 8) s)
    (hstep : ∀ s, ReadyMidRep s → CodeIn code s → pre s →
      X86.Machine.step s translation events = some (.next (afterStep s len fun t =>
        repCount (stosSpec n { t with Next_IP := BitVec.add p (BitVec.ofNat 64 len) })))) :
    StepEffectRep pre code (repStosIterEffect n p len) repIterFlag := by
  intro s h hcode hs
  have hp := hpre s hs
  have hfixed : fixedPart (clearRep (afterStep s len fun t =>
      repCount (stosSpec n { t with Next_IP := BitVec.add p (BitVec.ofNat 64 len) }))) =
      fixedPart (clearRep s) := by
    simp only [fixedPart, clearRep, repCount, afterStep, finishStep, stosSpec, Operand.write,
      dataAccess, afterFetches, beforeFetch, resetStepFields]
  refine ⟨_, hstep s h hcode hs, ReadyToStep.of_fixedPart_model (s := clearRep s) h hfixed
    (DataModel.modelReady_memStore (rdi.read s) ((Operand.reg 0 : Operand n).read s)
      (ReadyToStep.model h) hp.write.low hp.write.safe hfixed rfl),
    repStosStep_repeat s len n _, ?_, ⟨?_, ?_, ?_⟩, trivial, ?_⟩
  · rw [clearRep_RIP, repStosStep_rip s len n _ h.msr, hp.rip]
    rfl
  · rw [Operand.read_clearRep]
    simp [Operand.read, repStosStep_gpr, gprIndex, Vector.getElem_set]
    rfl
  · rw [Operand.read_clearRep]
    simp [Operand.read, repStosStep_gpr, gprIndex]
  · show Operand.read _ _ = _
    rw [Operand.read_clearRep]
    simp only [Operand.read, repStosStep_external]
    exact memLoad_memStore_of_accessible _ _ hn h128 _ hp.write.mem hp.write.low
  · rw [repStosIterEffect_components]
    exact AgreesExcept.repStosStep s len n _

omit [DataModel σ] in
/-- One iteration of `rep stos` writes memory exactly as `repStosIterEffect` says: the memory after
it is the start state's with RAX's low `n` bits stored at RDI. -/
theorem StepExactRep.of_repStos
    (hstep : ∀ s, ReadyMidRep s → CodeIn code s → pre s →
      X86.Machine.step s translation events = some (.next (afterStep s len fun t =>
        repCount (stosSpec n { t with Next_IP := BitVec.add p (BitVec.ofNat 64 len) })))) :
    StepExactRep pre code (repStosIterEffect n p len) := by
  intro s h hcode hs s' hs'
  rw [hstep s h hcode hs] at hs'
  cases hs'
  simp only [repStosIterEffect, applyWrites, List.foldl, Write.apply, Operand.write]
  rfl

end Steps

attribute [x86_compose] stosEffect repStosIterEffect

/-- `stosEffect` reads only the observable state, at a width of whole bytes. -/
theorem stosEffect_local_of {τ : Type} [PhysicalMemory τ] {n : Nat} (hn : n % 8 = 0)
    {p : BitVec 64} {len : Nat} : Effect.Local (σ := τ) (stosEffect n p len) := by
  effect_local [stosEffect, hn]

/-- `repStosIterEffect` reads only the observable state, at a width of whole bytes. -/
theorem repStosIterEffect_local_of {τ : Type} [PhysicalMemory τ] {n : Nat} (hn : n % 8 = 0)
    {p : BitVec 64} {len : Nat} : Effect.Local (σ := τ) (repStosIterEffect n p len) := by
  effect_local [repStosIterEffect, hn]

@[x86_local] theorem stosEffect_local8 {τ : Type} [PhysicalMemory τ] {p : BitVec 64} {len : Nat} :
    Effect.Local (σ := τ) (stosEffect 8 p len) :=
  stosEffect_local_of (by decide)

@[x86_local] theorem repStosIterEffect_local8 {τ : Type} [PhysicalMemory τ] {p : BitVec 64}
    {len : Nat} : Effect.Local (σ := τ) (repStosIterEffect 8 p len) :=
  repStosIterEffect_local_of (by decide)

@[x86_local] theorem stosEffect_local16 {τ : Type} [PhysicalMemory τ] {p : BitVec 64} {len : Nat} :
    Effect.Local (σ := τ) (stosEffect 16 p len) :=
  stosEffect_local_of (by decide)

@[x86_local] theorem repStosIterEffect_local16 {τ : Type} [PhysicalMemory τ] {p : BitVec 64}
    {len : Nat} : Effect.Local (σ := τ) (repStosIterEffect 16 p len) :=
  repStosIterEffect_local_of (by decide)

@[x86_local] theorem stosEffect_local32 {τ : Type} [PhysicalMemory τ] {p : BitVec 64} {len : Nat} :
    Effect.Local (σ := τ) (stosEffect 32 p len) :=
  stosEffect_local_of (by decide)

@[x86_local] theorem repStosIterEffect_local32 {τ : Type} [PhysicalMemory τ] {p : BitVec 64}
    {len : Nat} : Effect.Local (σ := τ) (repStosIterEffect 32 p len) :=
  repStosIterEffect_local_of (by decide)

@[x86_local] theorem stosEffect_local64 {τ : Type} [PhysicalMemory τ] {p : BitVec 64} {len : Nat} :
    Effect.Local (σ := τ) (stosEffect 64 p len) :=
  stosEffect_local_of (by decide)

@[x86_local] theorem repStosIterEffect_local64 {τ : Type} [PhysicalMemory τ] {p : BitVec 64}
    {len : Nat} : Effect.Local (σ := τ) (repStosIterEffect 64 p len) :=
  repStosIterEffect_local_of (by decide)

end X86Proofs
