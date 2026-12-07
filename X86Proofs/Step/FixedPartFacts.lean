import X86Proofs.Step.FixedPart

/-!
# `Prelude`'s machine facts at a state with the same fixed part

`Prelude`'s facts about the machine's configuration read only the controls (`SameControls`,
`X86Proofs/Core/ReadOnly.lean`), which `fixedPart` keeps (`SameControls.of_fixedPart`,
`X86Proofs/Step/FixedPart.lean`). So each holds at every state with the same fixed part, such as the
final state of a run that keeps it (`Satisfies.routine_exit`, `X86Proofs/VM/Frame.lean`): a CPUID
report (`ReportsCPUFeature.of_fixedPart`), no SMRR range blocking memory
(`SMRRUnblocked.of_fixedPart`), the memory types (`WriteBackMemoryType.of_fixedPart`), the LZCNT
query answered (`LeadingZeroCountReported.of_fixedPart`), and all of these together
(`MachineRamUnitStrideDecodable.of_fixedPart`). They are in `Prelude`'s namespaces, so a fact `hs`
carries over as `hs.of_fixedPart h`.

These sit beside `FixedPart.lean` rather than in it, which nearly every module of the library
imports.
-/

open X86 X86.Machine X86Proofs

namespace Prelude

variable [instBindings : X86.Machine.Bindings] {σ : Type} {s t : X86.State σ}

/-- A CPUID feature report holds at a state with the same fixed part. -/
theorem ReportsCPUFeature.of_fixedPart {feature : CPUID_Feature} {enabled : Bool}
    (hs : ReportsCPUFeature Bindings.processor s feature enabled)
    (h : fixedPart t = fixedPart s) : ReportsCPUFeature Bindings.processor t feature enabled :=
  reportsCPUFeature_of_sameControls (SameControls.of_fixedPart h) hs

/-- No SMRR range blocks memory at a state with the same fixed part. -/
theorem SMRRUnblocked.of_fixedPart (hs : SMRRUnblocked instBindings s)
    (h : fixedPart t = fixedPart s) : SMRRUnblocked instBindings t :=
  smrrUnblocked_of_sameControls (SameControls.of_fixedPart h) hs

/-- The memory types are the same at a state with the same fixed part. -/
theorem WriteBackMemoryType.of_fixedPart {selector : BitVec 3}
    (hs : WriteBackMemoryType instBindings s selector) (h : fixedPart t = fixedPart s) :
    WriteBackMemoryType instBindings t selector :=
  writeBackMemoryType_of_sameControls (SameControls.of_fixedPart h) hs

/-- The decoder's LZCNT query is answered at a state with the same fixed part. -/
theorem LeadingZeroCountReported.of_fixedPart (hs : LeadingZeroCountReported instBindings s)
    (h : fixedPart t = fixedPart s) : LeadingZeroCountReported instBindings t :=
  let ⟨enabled, he⟩ := hs
  ⟨enabled, he.of_fixedPart h⟩

/-- `MachineRamUnitStrideDecodable` (no SMRR range blocks memory, write-back memory below the user
address limit, string instructions one element at a time, the LZCNT query answered) holds at a
state with the same fixed part: a routine statement's final state has it when its initial state
does. -/
theorem MachineRamUnitStrideDecodable.of_fixedPart
    (hs : MachineRamUnitStrideDecodable instBindings s) (h : fixedPart t = fixedPart s) :
    MachineRamUnitStrideDecodable instBindings t :=
  ⟨hs.smrr.of_fixedPart h, hs.memoryType.of_fixedPart h, hs.stringStride,
    hs.leadingZeroCount.of_fixedPart h⟩

end Prelude
