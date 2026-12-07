import X86Proofs.Step.Memory
import X86Proofs.Step.LegacyStep

/-!
# What the string instructions ask of a machine

A string instruction (`MOVS`, `STOS`, …) writes its destination through ES, which no other
instruction the library covers uses, and a `REP` string instruction steps one iteration at a time,
with lean-x86's `Repeat_String_Operation` flag set between iterations (`ReadyMidRep`). Two facts
of a machine beside its `MemoryModel` and `DataModel` cover both, stated once per machine as
`StringModel σ`:

- `modelReady_es`: in a state ready to step, ES can carry a data access (its code and 64-bit-mode
  flags are initialized, as `DataModel.modelReady_segments` says of SS and DS);
- `modelReady_repeat`: the model's readiness does not read the repeat flag.

The bare machine's instance is here, LinuxUser's in `LinuxUserProofs/Step/StringModel.lean`.

With them, for any machine:

- `ReadyMidRep.modelReady`, `ReadyMidRep.modelFetchReady`, `ReadyMidRep.modelDataReady`: a state
  ready mid-REP has the model's step, fetch and data facts, the flag notwithstanding;
- `step_scan_legacy0_midRep_model`: the step wrapper for any prefix list the scan covers and a
  one-byte opcode, from a state ready mid-REP (`step_scan_legacy0_midRep` on the bare machine).
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

/-- What the string instructions ask of a machine beside its memory model: ES can carry a data
access in every state ready to step, and readiness does not read the repeat flag. -/
class StringModel (σ : Type) [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] : Prop where
  /-- ES can carry a data access: its code and 64-bit-mode flags are initialized. -/
  modelReady_es : ∀ {s : X86.State σ}, MemoryModel.ModelReady s →
    s.ES.is_code.isSome ∧ s.ES.is_64bit_mode_data_segment.isSome
  /-- The model's readiness does not read `Repeat_String_Operation`. -/
  modelReady_repeat : ∀ {s : X86.State σ} (b : Bool), MemoryModel.ModelReady s →
    MemoryModel.ModelReady { s with Repeat_String_Operation := b }

/-- The bare machine's string facts: ES is the flat data segment, and `RamReady` does not read the
repeat flag. -/
instance [Bindings] : StringModel Ram where
  modelReady_es h := by
    change RamReady _ at h
    simp only [h.cpu.es]
    exact ⟨rfl, rfl⟩
  modelReady_repeat := fun {s} b h => by
    change RamReady _ at h
    show RamReady _
    have hst : SameControls s { s with Repeat_String_Operation := b } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hc := h.cpu
    exact ⟨⟨hc.cs, hc.ss, hc.ds, hc.es, hc.cpl, hc.cr0, hc.cr4, hc.efer, hc.maxPhysical, hc.early,
      reportsCPUFeature_of_sameControls hst hc.lam, reportsCPUFeature_of_sameControls hst hc.lass,
      hc.debug, hc.aet⟩, ⟨h.memory.cr3, h.memory.tables⟩, smrrUnblocked_of_sameControls hst h.smrr,
      writeBackMemoryType_of_sameControls hst h.memoryType,
      h.cetSS.imp fun _ => reportsCPUFeature_of_sameControls hst⟩

/-- `s` is `s` with the repeat flag cleared and set back. -/
theorem withRepeat_withRepeat_self {σ : Type} (s : X86.State σ) :
    { ({ s with Repeat_String_Operation := false } : X86.State σ) with
      Repeat_String_Operation := s.Repeat_String_Operation } = s := rfl

section MidRep

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [StringModel σ]

/-- The model's facts of a state ready mid-REP: readiness does not read the repeat flag. -/
theorem ReadyMidRep.modelReady {s : X86.State σ} (h : ReadyMidRep s) : MemoryModel.ModelReady s :=
  withRepeat_withRepeat_self s ▸
    StringModel.modelReady_repeat s.Repeat_String_Operation (ReadyToStep.model h)

/-- The fetch facts of a state ready mid-REP, at the state `Fetch_And_Execute` starts from. -/
theorem ReadyMidRep.modelFetchReady {s : X86.State σ} (h : ReadyMidRep s) :
    MemoryModel.FetchReady (beforeFetch s) :=
  MemoryModel.modelReady_fetchReady h.modelReady

/-- ES can carry a data access in a state ready mid-REP. -/
theorem ReadyMidRep.es {s : X86.State σ} (h : ReadyMidRep s) :
    s.ES.is_code.isSome ∧ s.ES.is_64bit_mode_data_segment.isSome :=
  StringModel.modelReady_es (s := { s with Repeat_String_Operation := false }) (ReadyToStep.model h)

/-- ES can carry a data access in a state ready to step. -/
theorem ReadyToStep.es {s : X86.State σ} (h : ReadyToStep s) :
    s.ES.is_code.isSome ∧ s.ES.is_64bit_mode_data_segment.isSome :=
  StringModel.modelReady_es h.model

/-- A state ready mid-REP is ready for a data access. -/
theorem ReadyMidRep.modelDataReady [DataModel σ] {s : X86.State σ} (h : ReadyMidRep s) :
    DataModel.DataReady s :=
  DataModel.modelReady_dataReady h.modelReady

/--
Step wrapper for prefixes `pre` (any the scan covers) and a one-byte legacy opcode, under
`ReadyMidRep` (the repeat flag may be set), for any machine with a string model: as
`step_scan_legacy0`, for the iterations of a `REP` string instruction after the first.
-/
theorem step_scan_legacy0_midRep_model
    (s t : X86.State σ) (h : ReadyMidRep s) (pre : List UInt8) (op : UInt8) (rest : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hop : LegacyOpcode op.toBitVec) (hlen : pre.length < 15)
    (hcode : BytesAt s s.RIP (pre ++ op :: rest))
    (hlow : s.RIP.toNat + (pre ++ op :: rest).length ≤ memoryLimit σ)
    (hdecode : (Decode_Legacy_0 (BitVec.add s.RIP (BitVec.ofNat 64 pre.length))
        (scanContext s.DS (PrefixSegments.ofState s) pre)).run
          (afterFetches (beforeFetch s) (pre.length + 1)) = some (.ok (), t))
    (hmode : In64BitMode t) :
    X86.Machine.step s translation events = some (.next (finishStep (finishDecoded
      (scanPreservesRepeat op.toBitVec (scanContext s.DS (PrefixSegments.ofState s) pre)) t))) := by
  apply step_of_fetchAndExecute s _ h.readyToStepCore _
    (hmode.of_cs_lma_eq
      (by cases (scanPreservesRepeat op.toBitVec (scanContext s.DS (PrefixSegments.ofState s) pre))
            <;> rfl)
      (by cases (scanPreservesRepeat op.toBitVec (scanContext s.DS (PrefixSegments.ofState s) pre))
            <;> rfl))
  rw [fetchAndExecute_scan_legacy0_of_fetchReady (beforeFetch s) h.modelFetchReady pre op rest hpre
    hop hlen hcode hlow]
  exact completeDecoded_run_ok _ _ hdecode

end MidRep

end X86Proofs
