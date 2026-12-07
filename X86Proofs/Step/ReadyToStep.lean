import X86Proofs.Step.Fetch
import X86Proofs.Step.Decode

/-!
# `ReadyToStep`: the machine facts every step lemma assumes

`ReadyToStep s` bundles `Prelude`'s machine predicates (for the processor and memory-type
configuration the `Bindings` select) with one fact of our own: the CPUID features the decoder
reads are answered (`DecoderFeatures`). It says nothing about RIP or the code: that the
instruction's bytes lie in the identity-mapped low 4 GiB is a hypothesis of each step lemma, next
to the bytes themselves, so `ReadyToStep` is about the machine only and every step preserves it.

`ReadyToStep.readyToStepCore` and `ReadyToStep.fetchReady` give the facts the step wrapper
(`Step/Wrapper.lean`) and the fetch lemma (`Step/Fetch.lean`) take.
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

/--
The control-register and code-segment facts every step lemma assumes, for any machine: a flat
64-bit code segment, long mode, no virtual-8086 interrupt extensions, breakpoints and AET off.
On the bare machine they follow from `Prelude.SupportedIntegerCPU` (`CpuReady.of_prelude`).
-/
structure CpuReady {σ : Type} (s : X86.State σ) : Prop where
  /-- A flat 64-bit code segment (`FlatCode64`). -/
  cs : FlatCode64 s.CS
  /-- Long mode enabled and active. -/
  efer : Prelude.EFER.LongModeActive s.IA32_EFER
  /-- Virtual-8086 interrupt extensions off. -/
  cr4 : Prelude.CR4.VirtualInterruptsDisabled s.CR4
  /-- Hardware breakpoints disabled. -/
  debug : Prelude.DR7.BreakpointsDisabled s.DR7
  /-- AET (asynchronous event tracing) disabled. -/
  aet : s.AET_EVENT_CTRL.ENABLE = 0

theorem CpuReady.of_prelude {σ : Type} {processor : X86.Machine.Processor} {s : X86.State σ}
    (cpu : Prelude.SupportedIntegerCPU processor s) : CpuReady s :=
  ⟨cpu.cs ▸ flatCode64_userCodeSegment, cpu.efer.toLongModeActive,
    cpu.cr4.toVirtualInterruptsDisabled, cpu.debug, cpu.aet⟩

section Generic

variable {σ : Type} [PhysicalMemory σ] [Bindings] [Translate_Linear_To_Physical.Semantics σ]
  [Handle_Vectored_Event.Semantics σ] [MemoryModel σ]

/--
The machine facts every step lemma assumes, for any machine with a memory model: the shared
control-register facts (`CpuReady`), an execution state between instructions
(`Prelude.ExecutionReady`), the CPUID answers the decoders read, and the model's own facts
(`MemoryModel.ModelReady`: on the bare machine `RamReady`, `ReadyToStep.ram`).
-/
structure ReadyToStep (s : X86.State σ) : Prop where
  /-- Flat 64-bit code segment, long mode, debug controls off. -/
  cpu : CpuReady s
  /-- Active thread, no pending event, no debug trap, TF/RF clear. -/
  ready : Prelude.ExecutionReady s
  /-- The CPUID features the generated decoders read are answered. -/
  features : DecoderFeatures s
  /-- The memory model's own facts. -/
  model : MemoryModel.ModelReady s

theorem ReadyToStep.readyToStepCore {s : X86.State σ} (h : ReadyToStep s) : ReadyToStepCore s :=
  ⟨h.cpu.cs, h.cpu.efer.lma, h.cpu.cr4, h.cpu.debug, h.cpu.aet, h.ready.event, h.ready.active,
    h.ready.sti, h.ready.movss, h.ready.singleStep, h.ready.taskSwitch, h.ready.breakpoint,
    h.ready.busLock, h.ready.tf, h.ready.rf⟩

/--
Preservation, for any machine: a state with the same fixed part as a ready state is ready if the
model's own facts hold of it. `ReadyToStep` reads nothing an instruction writes besides memory,
which only the model's facts read.
-/
theorem ReadyToStep.of_fixedPart_model {s t : X86.State σ} (h : ReadyToStep s)
    (hfixed : fixedPart t = fixedPart s) (hmodel : MemoryModel.ModelReady t) : ReadyToStep t := by
  have hst := SameControls.of_fixedPart hfixed
  have hcs : t.CS = s.CS := congrArg (·.CS) hfixed
  have hefer : t.IA32_EFER = s.IA32_EFER := congrArg (·.IA32_EFER) hfixed
  have hdr7 : t.DR7 = s.DR7 := congrArg (·.DR7) hfixed
  have haet : t.AET_EVENT_CTRL = s.AET_EVENT_CTRL := congrArg (·.AET_EVENT_CTRL) hfixed
  exact ⟨⟨hcs ▸ h.cpu.cs, hefer ▸ h.cpu.efer, hst.cr4 ▸ h.cpu.cr4, hdr7 ▸ h.cpu.debug,
      haet ▸ h.cpu.aet⟩,
    executionReady_of_fixedPart h.ready hfixed, h.features.of_sameControls hst, hmodel⟩

/--
Preservation, for any machine: a state with the same fixed part and the same memory as a ready
state is ready.
-/
theorem ReadyToStep.of_fixedPart {s t : X86.State σ} (h : ReadyToStep s)
    (hfixed : fixedPart t = fixedPart s) (hmem : t.external = s.external) : ReadyToStep t :=
  h.of_fixedPart_model hfixed (MemoryModel.modelReady_of_fixedPart h.model hfixed hmem)

/-- The fetch facts, at the state `Fetch_And_Execute` starts from. -/
theorem ReadyToStep.fetchReady {s : X86.State σ} (h : ReadyToStep s) :
    MemoryModel.FetchReady (beforeFetch s) :=
  MemoryModel.modelReady_fetchReady h.model

end Generic

/-! ### On the bare machine -/

/-- The bare machine's own facts of a state ready to step. -/
theorem ReadyToStep.ram [Bindings] {s : RamState} (h : ReadyToStep s) : RamReady s := h.model

theorem ReadyToStep.of_supported [instBindings : Bindings] {s : RamState}
    (h : Prelude.SupportedIntegerMachineState Bindings.processor s)
    (hsmrr : Prelude.SMRRUnblocked instBindings s)
    (hmt : Prelude.WriteBackMemoryType instBindings s 0) (hfeatures : DecoderFeatures s) :
    ReadyToStep s :=
  ⟨CpuReady.of_prelude h.integer, h.ready, hfeatures,
    ⟨h.integer, h.memory, hsmrr, hmt, hfeatures.cetSS⟩⟩

/-- `ReadyToStep` on the bare machine from `Prelude`'s predicates and the decoder's CPUID
answers. -/
theorem ReadyToStep.ofRam [instBindings : Bindings] {s : RamState}
    (cpu : Prelude.SupportedIntegerCPU Bindings.processor s)
    (memory : Prelude.IdentityMappedMemory s) (ready : Prelude.ExecutionReady s)
    (smrr : Prelude.SMRRUnblocked instBindings s)
    (memoryType : Prelude.WriteBackMemoryType instBindings s 0) (features : DecoderFeatures s) :
    ReadyToStep s :=
  ⟨CpuReady.of_prelude cpu, ready, features, ⟨cpu, memory, smrr, memoryType, features.cetSS⟩⟩

/-- A state ready to step with SSE supported is a supported machine state. -/
theorem ReadyToStep.supported [Bindings] {s : RamState} (h : ReadyToStep s)
    (hsse : Prelude.SupportedSSE Bindings.processor s) :
    Prelude.SupportedIntegerMachineState Bindings.processor s :=
  ⟨h.ram.cpu, hsse, h.ram.memory, h.ready⟩

/-- The bare machine's fetch facts, at the state `Fetch_And_Execute` starts from. -/
theorem ReadyToStep.ramFetchReady [Bindings] {s : RamState} (h : ReadyToStep s) :
    FetchReady (beforeFetch s) :=
  h.ram.fetchReady

/-! ### Ready to step in the middle of a REP string instruction -/

section MidRep

variable {σ : Type} [PhysicalMemory σ] [Bindings] [Translate_Linear_To_Physical.Semantics σ]
  [Handle_Vectored_Event.Semantics σ] [MemoryModel σ]

/--
`ReadyToStep` except for `Repeat_String_Operation`, for any machine with a memory model. Between
the iterations of a REP string instruction (`rep movsq`) the flag is set and RIP stays on the
instruction, so those states are not `ReadyToStep` (`ExecutionReady.repeatClear`); they are
`ReadyMidRep`. Nothing before `Fetch_And_Execute` and nothing in the fetch reads the flag
(`checkDebugTraps_run` handles both values), so the step wrappers that REP instructions use
(`step_f3_rex_legacy0`) take `ReadyMidRep`.
-/
def ReadyMidRep (s : X86.State σ) : Prop :=
  ReadyToStep { s with Repeat_String_Operation := false }

/-- A state with the flag clear is ready mid-REP iff it is ready. -/
theorem ReadyToStep.midRep {s : X86.State σ} (h : ReadyToStep s) : ReadyMidRep s := by
  have he : { s with Repeat_String_Operation := false } = s := by
    have : ∀ b, s.Repeat_String_Operation = b → { s with Repeat_String_Operation := b } = s := by
      rintro b rfl; rfl
    exact this _ h.ready.repeatClear
  unfold ReadyMidRep
  rw [he]
  exact h

/-- `ReadyMidRep` with the flag clear is `ReadyToStep`. -/
theorem ReadyMidRep.ready {s : X86.State σ} (h : ReadyMidRep s)
    (hrep : s.Repeat_String_Operation = false) : ReadyToStep s := by
  have he : { s with Repeat_String_Operation := false } = s := by
    have : ∀ b, s.Repeat_String_Operation = b → { s with Repeat_String_Operation := b } = s := by
      rintro b rfl; rfl
    exact this _ hrep
  unfold ReadyMidRep at h
  rwa [he] at h

theorem ReadyMidRep.readyToStepCore {s : X86.State σ} (h : ReadyMidRep s) : ReadyToStepCore s :=
  have h' := ReadyToStep.readyToStepCore (s := { s with Repeat_String_Operation := false }) h
  ⟨h'.cs, h'.lma, h'.cr4, h'.debug, h'.aet, h'.event, h'.active, h'.sti, h'.movss, h'.singleStep,
    h'.taskSwitch, h'.breakpoint, h'.busLock, h'.tf, h'.rf⟩

theorem ReadyMidRep.features {s : X86.State σ} (h : ReadyMidRep s) : DecoderFeatures s :=
  DecoderFeatures.of_sameControls (s := { s with Repeat_String_Operation := false })
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (ReadyToStep.features h)

end MidRep

theorem ReadyMidRep.fetchReady [Bindings] {s : RamState} (h : ReadyMidRep s) :
    FetchReady (beforeFetch s) :=
  have h' := ReadyToStep.ramFetchReady (s := { s with Repeat_String_Operation := false }) h
  have hst : SameControls (beforeFetch { s with Repeat_String_Operation := false })
      (beforeFetch s) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  ⟨h'.cs, h'.cr0, h'.cr3, h'.cr4, h'.efer, h'.maxPhysical, h'.early,
    reportsCPUFeature_of_sameControls hst h'.lam, reportsCPUFeature_of_sameControls hst h'.lass,
    h'.cetSS.imp fun _ => reportsCPUFeature_of_sameControls hst, smrrUnblocked_of_sameControls hst h'.smrr,
    writeBackMemoryType_of_sameControls hst h'.memoryType, h'.tables⟩

end X86Proofs
