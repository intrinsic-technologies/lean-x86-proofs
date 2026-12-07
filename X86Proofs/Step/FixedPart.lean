import X86Proofs.Step.ReadyToStepCore
import X86Proofs.Core.Xmm
import X86Proofs.Core.Flags
import X86Proofs.Core.ReadOnly

/-!
# The fixed part of a state

`fixedPart s` is what none of the library's instructions writes: `s` with the components an
instruction may write (general-purpose registers, the status flags, DF, RIP, the XMM parts of the
ZMM registers, MXCSR, the x87 state), the per-step bookkeeping (the oracle, `Next_IP`, the trace
of memory accesses, and the fields `step` resets at its start) and the memory replaced by fixed
values. It holds the segment registers, the control registers, the other bits of RFLAGS and the
event and debug state.

Memory is dropped by giving the result the memory type `Unit`, so the definition is the same for
every machine; a statement that also needs the memory unchanged says so beside it.

Two states with the same fixed part have the same controls (`SameControls.of_fixedPart`) and are
equally ready to begin an instruction (`executionReady_of_fixedPart`). Each machine's own
readiness facts are kept too, which is a law of its memory model
(`MemoryModel.modelReady_of_fixedPart`).
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess

/--
The part of `s` no instruction of the library writes: `s` with the components an instruction may
write (general-purpose registers, the status flags, DF, RIP, the XMM parts of the ZMM registers,
MXCSR, the x87 registers, status, tag and control words and last-instruction pointers), the
per-step bookkeeping (the oracle, `Next_IP`, the trace of memory accesses, and the fields `step`
resets at its start, `beforeFetch`) and the memory replaced by fixed values.
-/
def fixedPart {σ : Type} (s : X86.State σ) : X86.State Unit :=
  { beforeFetch s with
    GPR := Vector.replicate _ 0
    ZMM := s.ZMM.map xmmClear
    RFLAGS := clearDirectionFlag (clearStatusFlags s.RFLAGS)
    RIP := 0
    MXCSR := 0
    FP87 := Vector.replicate _ 0
    FP87_Status := 0
    FP87_Tag_Word := 0
    FP87_Control := 0
    FP87_FIP := 0
    FP87_FCS := 0
    FP87_FDP := 0
    FP87_FDS := 0
    FP87_FOP := 0
    Next_IP := 0
    oracle := {}
    external := ()
    traceEventsRev := [] }

variable {σ : Type} {s t : X86.State σ}

/-- `fixedPart` keeps every control register. -/
theorem SameControls.of_fixedPart (h : fixedPart t = fixedPart s) : SameControls s t :=
  ⟨congrArg (·.XCR0) h, congrArg (·.CR0) h, congrArg (·.CR4) h,
    congrArg (·.IA32_PAT) h, congrArg (·.IA32_MTRR_DEF_TYPE) h,
    congrArg (·.MTRR_Fixed) h, congrArg (·.MTRR_Base) h, congrArg (·.MTRR_Mask) h,
    congrArg (·.IA32_SMRR_PHYSBASE) h, congrArg (·.IA32_SMRR_PHYSMASK) h,
    congrArg (·.«SMM::In_SMM») h⟩

/-- `fixedPart` keeps every bit of RFLAGS that is neither a status flag nor DF. -/
theorem extractLsb'_rflags_of_fixedPart (h : fixedPart t = fixedPart s) (j : Nat) (hj : j < 64)
    (hstatus : (0x8D5#64).getLsbD j = false) (hdf : j ≠ 10) :
    t.RFLAGS.extractLsb' j 1 = s.RFLAGS.extractLsb' j 1 := by
  have hflags : clearDirectionFlag (clearStatusFlags t.RFLAGS) =
      clearDirectionFlag (clearStatusFlags s.RFLAGS) := congrArg (·.RFLAGS) h
  have := congrArg (fun r => r.extractLsb' j 1) hflags
  simpa only [extractLsb'_clearDirectionFlag _ j hj hdf,
    extractLsb'_clearStatusFlags _ j hj hstatus] using this

/-- A state with the same fixed part is as ready to begin an instruction: `Prelude.ExecutionReady`
reads the event and debug state and the TF and RF bits, which are neither status flags nor DF. -/
theorem executionReady_of_fixedPart (h : Prelude.ExecutionReady s)
    (hfixed : fixedPart t = fixedPart s) : Prelude.ExecutionReady t :=
  ⟨(congrArg (·.Current_Event) hfixed).trans h.event,
    (congrArg (·.Thread_Status) hfixed).trans h.active,
    (congrArg (·.Event_Blocked.STI_BLOCKING) hfixed).trans h.sti,
    (congrArg (·.Event_Blocked.MOVSS_BLOCKING) hfixed).trans h.movss,
    (congrArg (·.Debug_Single_Step_Trap_Detected) hfixed).trans h.singleStep,
    (congrArg (·.Debug_Task_Switch_Trap_Detected) hfixed).trans h.taskSwitch,
    (congrArg (·.Debug_Breakpoint_Trap_Detected) hfixed).trans h.breakpoint,
    (congrArg (·.Debug_Bus_Lock_Trap_Detected) hfixed).trans h.busLock,
    ⟨(extractLsb'_rflags_of_fixedPart hfixed 8 (by decide) (by decide) (by decide)).trans h.tf.tf⟩,
    ⟨(extractLsb'_rflags_of_fixedPart hfixed 16 (by decide) (by decide) (by decide)).trans
      h.rf.rf⟩,
    (congrArg (·.Repeat_String_Operation) hfixed).trans h.repeatClear,
    (congrArg (·.«MSRLIST::In_Process») hfixed).trans h.msr⟩

end X86Proofs
