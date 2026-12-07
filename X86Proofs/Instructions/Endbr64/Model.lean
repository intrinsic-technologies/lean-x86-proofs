import X86Proofs.Step.Fetch
import X86Proofs.Step.Paging

/-!
# What `ENDBR64` needs of a machine

`ENDBR64` (`F3 0F 1E FA`) clears the CET end-branch tracker only if end-branch tracking is enabled,
which depends on `CR4.CET` and the CPL (`Is_End_Branch_Enabled`). A memory model's readiness
(`MemoryModel.ModelReady`) says nothing of either, so `EndBranchModel` is the extra fact a machine
gives for its ready states: `CR4.CET` (bit 23) is clear and the CPL is in lean-x86's range.

- `instance : EndBranchModel Ram`: the bare machine's readiness has the supported integer CR4 and
  the CPL range (`Prelude.SupportedIntegerCPU`).

A LinuxUser process's instance is `LinuxUserProofs.endBranchModel` (its `CR4` is `0x10620` and its
CPL 3 in a ready state).

Choice: this is a separate class rather than two more fields of `MemoryModel` (which every machine
would then have to give, and which would change a shared class); folding it into `MemoryModel`
later only changes where the two facts come from.
-/

namespace X86Proofs

open X86 X86.Machine X86.Helpers

/-- A machine whose ready states have CET end-branch tracking off: `CR4.CET` clear, and the CPL
in lean-x86's range. -/
class EndBranchModel (σ : Type) [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] : Prop where
  /-- In a ready state `CR4.CET` (bit 23) is clear. -/
  modelReady_cet : ∀ {s : X86.State σ}, MemoryModel.ModelReady s → s.CR4.extractLsb' 23 1 = 0
  /-- In a ready state the CPL is between 0 and 3. -/
  modelReady_cpl : ∀ {s : X86.State σ}, MemoryModel.ModelReady s → 0 ≤ s.CPL ∧ s.CPL ≤ 3

/-- The bare machine's ready states have the supported integer CR4 (`CR4.CET` clear) and the CPL
range. -/
instance [Bindings] : EndBranchModel Ram where
  modelReady_cet h := supportedIntegerCR4_extractLsb_cet h.cpu.cr4
  modelReady_cpl h := h.cpu.cpl

end X86Proofs
