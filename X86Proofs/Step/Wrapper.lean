import X86Proofs.Step.ReadyToStepCore
import X86Proofs.Step.Debug

/-!
# The step wrapper

Under `ReadyToStepCore s`, lean-x86's `step s` runs `Fetch_And_Execute` from `beforeFetch s`, then
does `finishStep` (RIP := Next_IP). Every step lemma goes through `step_of_fetchAndExecute`; the
fetch and decode inside `Fetch_And_Execute` stay a black box here. `step_run_of_fetchAndExecute`
holds for any
`X86.State σ` and any translation and event delivery (class parameters, not the hardware
instances of `Core/Hardware.lean`, which exist for `Ram` only).

Other outcomes of `Fetch_And_Execute`:
`step_of_fetchAndExecute_branch`, for one that branches, which `Step` does not check for 64-bit
mode again; `step_of_fetchAndExecute_fault`, for one that raises an exception, which `Step`
catches and delivers (`Handle_Exception`), clearing the per-step flags (`finishFault`);
`step_of_fetchAndExecute_externalFailure`, which propagates an external failure.

RF does not change a step (for an instruction run again after a fault, which sets RF): from a state
whose `clearResumeFlag` is ready to step, the debug-trap check passes
(`checkDebugTraps_run_of_clearResumeFlag`), and `Step` and the machine's step run as from
`clearResumeFlag` (`step_run_clearResumeFlag`, `step_clearResumeFlag`).
-/

namespace X86Proofs

open X86 X86.Machine X86.Helpers X86.UserProcess

variable {σ : Type}

theorem handleAsynchronousEvent_run [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    (s : X86.State σ) (he : s.Current_Event = .No_Event)
    (hb : s.Event_Blocked.STI_BLOCKING = false) :
    Handle_Asynchronous_Event.run s = (.ok false, s) := by
  unfold Handle_Asynchronous_Event
  rw [accelerated_eq_self]
  simp only [Handle_Asynchronous_Event.source, X86.RFLAGS.IF, X86.Event_Blocked.setSTI_BLOCKING]
  simp [get, getThe, liftM, bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind,
    ExceptT.bindCont, MonadStateOf.get, monadLift, MonadLift.monadLift, pure, ExceptT.pure,
    StateT.pure, StateT.get, ExceptT.lift, Functor.map, StateT.map, Bind.bind, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, he, x86_runtime, HOr.hOr, OrOp.or, strictOr,
    HAnd.hAnd, AndOp.and, strictAnd]
  rw [← he, ← hb]

theorem inPVIMode_run (s : X86.State σ) (hcr4 : Prelude.CR4.VirtualInterruptsDisabled s.CR4) :
    In_PVI_Mode.run s = (.ok false, s) := by
  have hpvi : BitVec.extractLsb' 1 1 s.CR4 = 0 := hcr4.pvi
  simp [In_PVI_Mode, cr0PE_eq, rflagsVM_eq, X86.CR4.PVI, get, getThe, liftM, bind, ExceptT.bind,
    ExceptT.run, ExceptT.mk, StateT.bind, ExceptT.bindCont, MonadStateOf.get, monadLift,
    MonadLift.monadLift, pure, ExceptT.pure, StateT.pure, StateT.get, ExceptT.lift, Functor.map,
    StateT.map, Bind.bind, x86_runtime, HAnd.hAnd, AndOp.and, strictAnd, hpvi]

theorem inVMEMode_run (s : X86.State σ) (hcr4 : Prelude.CR4.VirtualInterruptsDisabled s.CR4) :
    In_VME_Mode.run s = (.ok false, s) := by
  have hvme : BitVec.extractLsb' 0 1 s.CR4 = 0 := hcr4.vme
  simp [In_VME_Mode, cr0PE_eq, rflagsVM_eq, X86.CR4.VME, get, getThe, liftM, bind, ExceptT.bind,
    ExceptT.run, ExceptT.mk, StateT.bind, ExceptT.bindCont, MonadStateOf.get, monadLift,
    MonadLift.monadLift, pure, ExceptT.pure, StateT.pure, StateT.get, ExceptT.lift, Functor.map,
    StateT.map, Bind.bind, x86_runtime, HAnd.hAnd, AndOp.and, strictAnd, hvme]

theorem checkDebugTraps_run [X86.Get_CPUID_Value.Binding σ] [X86.Helpers.Unimplemented_Feature.Binding σ] (s : X86.State σ) (branch : Bool) (h : ReadyToStepCore s) :
    (Check_Debug_Traps branch).run s = (.ok (), s) := by
  have hb := getInstructionBreakpointMatch_run s h.cs h.lma h.debug
  have hg : (get : X86.Runtime.SpecM X86.Exception (X86.State σ) (X86.State σ)).run s = (.ok s, s) :=
    rfl
  have hr : X86.RFLAGS.RF.run s = (.ok 0, s) := by
    change (Except.ok (ε := X86.Runtime.Error X86.Exception) (BitVec.extractLsb' 16 1 s.RFLAGS), s) = _
    rw [show BitVec.extractLsb' 16 1 s.RFLAGS = 0 from h.rf.rf]
  have ht : X86.RFLAGS.TF.run s = (.ok 0, s) := by
    change (Except.ok (ε := X86.Runtime.Error X86.Exception) (BitVec.extractLsb' 8 1 s.RFLAGS), s) = _
    rw [show BitVec.extractLsb' 8 1 s.RFLAGS = 0 from h.tf.tf]
  have hc : X86.IA32_DEBUGCTL.BTF.run s = (.ok (BitVec.extractLsb' 1 1 s.IA32_DEBUGCTL), s) := rfl
  have hz : (Std.Bits.Zero 4 : X86.Runtime.SpecM X86.Exception (X86.State σ) (BitVec 4)).run s =
      (.ok 0, s) := rfl
  unfold Check_Debug_Traps
  rw [accelerated_eq_self]
  unfold Check_Debug_Traps.source
  cases hrep : s.Repeat_String_Operation <;>
  simp only [hrep, specM_bind_run _ _ hz, pure_bind, specM_bind_run _ _ hg, specM_bind_run _ _ hr, specM_bind_run _ _ ht, specM_bind_run _ _ hc,
    h.aet, h.movss, h.singleStep, h.taskSwitch, h.breakpoint, h.busLock, specM_bind_run _ _ hb,
    HAnd.hAnd, AndOp.and, strictAnd, HOr.hOr, OrOp.or, strictOr,
    BitVec.reduceBEq, Bool.not_false, Bool.not_true, Bool.false_and,
    Bool.and_true, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, specM_pure_run]

theorem ReadyToStepCore.resetStepFields {s : X86.State σ} (h : ReadyToStepCore s) : ReadyToStepCore (resetStepFields s) :=
  ⟨h.cs, h.lma, h.cr4, h.debug, h.aet, h.event, h.active, h.sti, h.movss, h.singleStep,
    h.taskSwitch, h.breakpoint, h.busLock, h.tf, h.rf⟩

theorem setRF_zero_run (s : X86.State σ) (h : Prelude.RFLAGS.ResumeFlagClear s.RFLAGS) :
    (X86.RFLAGS.setRF 0).run s = (.ok (), s) := by
  have hrf : BitVec.extractLsb' 16 1 s.RFLAGS = 0 := h.rf
  have hbit : s.RFLAGS.getLsbD 16 = false := by
    have := congrArg (fun b : BitVec 1 => b.getLsbD 0) hrf
    simpa [BitVec.getLsbD_extractLsb'] using this
  have hb : X86.Runtime.setSlice s.RFLAGS 16 1 0 = s.RFLAGS := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_setSlice _ _ _ _ _ hi]
    split
    · rename_i h
      rw [show i = 16 by omega, hbit]
      simp
    · rfl
  change (Except.ok (ε := X86.Runtime.Error X86.Exception) (),
    {s with RFLAGS := X86.Runtime.setSlice s.RFLAGS 16 1 0}) = _
  rw [hb]

/--
lean-x86's generated `Step` under `ReadyToStepCore s`: it runs `Fetch_And_Execute` from
`beforeFetch s` and, if that returns normally in 64-bit mode, finishes with `finishStep`.
-/
theorem step_run_of_fetchAndExecute [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    (s t : X86.State σ) (h : ReadyToStepCore s)
    (hfetch : Fetch_And_Execute.run (beforeFetch s) = some (.ok (), t))
    (hmode : In64BitMode t) :
    Step.run s = some (.ok (), finishStep t) := by
  unfold Step
  simp only [partialSpecM_get_bind_run, partialSpecM_modify_bind_run,
    partialSpecM_liftTotal_modify_bind_run, X86.Concurrent_Exception.setvalid,
    X86.Default_Error_Code.assign, x86_runtime, pure_bind]
  refine (partialSpecM_bind_run _ _ (t := finishStep t) (value := ()) ?_).trans ?_
  · apply partialSpecM_tryCatch_run
    have hs := h.resetStepFields
    refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _
      (handleAsynchronousEvent_run (resetStepFields s) hs.event hs.sti))).trans ?_
    simp only [Bool.not_false, ↓reduceIte, partialSpecM_get_bind_run]
    simp only [show (resetStepFields s).Thread_Status = .THREAD_ACTIVE from hs.active]
    refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ (inPVIMode_run (resetStepFields s) hs.cr4))).trans ?_
    refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ (inVMEMode_run (resetStepFields s) hs.cr4))).trans ?_
    have hvif : X86.RFLAGS.VIF.run (resetStepFields s) =
        (.ok (BitVec.extractLsb' 19 1 s.RFLAGS), resetStepFields s) := rfl
    have hvip : X86.RFLAGS.VIP.run (resetStepFields s) =
        (.ok (BitVec.extractLsb' 20 1 s.RFLAGS), resetStepFields s) := rfl
    refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ hvif)).trans ?_
    refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ hvip)).trans ?_
    simp only [HOr.hOr, OrOp.or, strictOr, HAnd.hAnd, AndOp.and, strictAnd,
      Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hd := checkDebugTraps_run (resetStepFields s) s.Branch_Taken hs
    refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ hd)).trans ?_
    refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ (setRF_zero_run (resetStepFields s) hs.rf))).trans ?_
    simp only [partialSpecM_modify_bind_run]
    refine (partialSpecM_bind_run _ _ hfetch).trans ?_
    simp only [h.movss, Bool.false_eq_true, ↓reduceIte, partialSpecM_get_bind_run]
    by_cases ha : (!t.Branch_Taken && !t.Repeat_String_Operation && !t.«MSRLIST::In_Process») = true
    · simp only [ha, ↓reduceIte, finishStep]
      simp only [X86.RIP.assign]
      have hm : In64BitMode { t with RIP := t.Next_IP } := hmode.of_cs_lma_eq rfl rfl
      refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ hm)).trans ?_
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, partialSpecM_pure_run]
    · simp only [ha, Bool.false_eq_true, ↓reduceIte, finishStep, partialSpecM_pure_run]
  · rfl

/--
The step wrapper. Under `ReadyToStepCore s`, if `Fetch_And_Execute` (fetch, decode and the form's
code) run from `beforeFetch s` returns normally with state `t` still in 64-bit mode, then
`step s` is `.next` of `t` with `Next_IP` copied into RIP (`finishStep`).

It holds for any memory and any translation and event delivery, which `step` takes as arguments:
on the bare machine they are the hardware ones (`Core/Hardware.lean`), which `step s` defaults to;
LinuxUser passes its own.
-/
theorem step_of_fetchAndExecute [PhysicalMemory σ] [Bindings]
    [translation : Translate_Linear_To_Physical.Semantics σ]
    [events : Handle_Vectored_Event.Semantics σ] (s t : X86.State σ)
    (h : ReadyToStepCore s)
    (hfetch : Fetch_And_Execute.run (beforeFetch s) = some (.ok (), t))
    (hmode : In64BitMode t) :
    X86.Machine.step s translation events = some (.next (finishStep t)) := by
  unfold X86.Machine.step
  rw [step_run_of_fetchAndExecute s t h hfetch hmode]
  rfl

/--
`step_of_fetchAndExecute` for an instruction that branches (`Branch_Taken`, as a far branch or
`SYSCALL` does): `Step` keeps the branch's RIP and does not check the mode again, so the state
`Fetch_And_Execute` returns need not be in 64-bit mode (`SYSCALL`'s is in the kernel's code
segment).
-/
theorem step_of_fetchAndExecute_branch [PhysicalMemory σ] [Bindings]
    [translation : Translate_Linear_To_Physical.Semantics σ]
    [events : Handle_Vectored_Event.Semantics σ] (s t : X86.State σ) (h : ReadyToStepCore s)
    (hfetch : Fetch_And_Execute.run (beforeFetch s) = some (.ok (), t))
    (hbranch : t.Branch_Taken = true) :
    X86.Machine.step s translation events = some (.next (finishStep t)) := by
  unfold X86.Machine.step
  have hrun : X86.Helpers.Step.run s = some (.ok (), finishStep t) := by
    unfold X86.Helpers.Step
    simp only [partialSpecM_get_bind_run, partialSpecM_modify_bind_run,
      partialSpecM_liftTotal_modify_bind_run, X86.Concurrent_Exception.setvalid,
      X86.Default_Error_Code.assign, x86_runtime, pure_bind]
    refine (partialSpecM_bind_run _ _ (t := finishStep t) (value := ()) ?_).trans ?_
    · apply partialSpecM_tryCatch_run
      have hs := h.resetStepFields
      refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _
        (handleAsynchronousEvent_run (resetStepFields s) hs.event hs.sti))).trans ?_
      simp only [Bool.not_false, ↓reduceIte, partialSpecM_get_bind_run]
      simp only [show (resetStepFields s).Thread_Status = .THREAD_ACTIVE from hs.active]
      refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _
        (inPVIMode_run (resetStepFields s) hs.cr4))).trans ?_
      refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _
        (inVMEMode_run (resetStepFields s) hs.cr4))).trans ?_
      have hvif : X86.RFLAGS.VIF.run (resetStepFields s) =
          (.ok (BitVec.extractLsb' 19 1 s.RFLAGS), resetStepFields s) := rfl
      have hvip : X86.RFLAGS.VIP.run (resetStepFields s) =
          (.ok (BitVec.extractLsb' 20 1 s.RFLAGS), resetStepFields s) := rfl
      refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ hvif)).trans ?_
      refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ hvip)).trans ?_
      simp only [HOr.hOr, OrOp.or, strictOr, HAnd.hAnd, AndOp.and, strictAnd,
        Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hd := checkDebugTraps_run (resetStepFields s) s.Branch_Taken hs
      refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ hd)).trans ?_
      refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _
        (setRF_zero_run (resetStepFields s) hs.rf))).trans ?_
      simp only [partialSpecM_modify_bind_run]
      refine (partialSpecM_bind_run _ _ hfetch).trans ?_
      simp only [h.movss, Bool.false_eq_true, ↓reduceIte, partialSpecM_get_bind_run]
      have ha : (!t.Branch_Taken && !t.Repeat_String_Operation && !t.«MSRLIST::In_Process») =
          false := by
        simp [hbranch]
      simp only [ha, Bool.false_eq_true, ↓reduceIte, finishStep, partialSpecM_pure_run]
    · rfl
  rw [hrun]
  rfl

/-- What `Step` does after `Handle_Exception` delivers a fault: no interrupt shadow, no `REP`
continuation, no MSR list in progress. -/
def finishFault (u : X86.State σ) : X86.State σ :=
  { u with
    Event_Blocked := { u.Event_Blocked with MOVSS_BLOCKING := false }
    Repeat_String_Operation := false
    Repeat_String_RF_Pending := false
    «MSRLIST::In_Process» := false }

/-- Run the common step preamble up to a fetch or execution error inside the exception handler. -/
local macro "fetch_error_body" st:term:max ready:term:max fetch:term:max : tactic => `(tactic| (
  have hs := ($ready).resetStepFields
  refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _
    (handleAsynchronousEvent_run (resetStepFields $st) hs.event hs.sti))).trans ?_
  simp only [Bool.not_false, ↓reduceIte, partialSpecM_get_bind_run]
  simp only [show (resetStepFields $st).Thread_Status = .THREAD_ACTIVE from hs.active]
  refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _
    (inPVIMode_run (resetStepFields $st) hs.cr4))).trans ?_
  refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _
    (inVMEMode_run (resetStepFields $st) hs.cr4))).trans ?_
  have hvif : X86.RFLAGS.VIF.run (resetStepFields $st) =
      (.ok (BitVec.extractLsb' 19 1 ($st).RFLAGS), resetStepFields $st) := rfl
  have hvip : X86.RFLAGS.VIP.run (resetStepFields $st) =
      (.ok (BitVec.extractLsb' 20 1 ($st).RFLAGS), resetStepFields $st) := rfl
  refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ hvif)).trans ?_
  refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ hvip)).trans ?_
  simp only [HOr.hOr, OrOp.or, strictOr, HAnd.hAnd, AndOp.and, strictAnd,
    Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hd := checkDebugTraps_run (resetStepFields $st) ($st).Branch_Taken hs
  refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ hd)).trans ?_
  refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _
    (setRF_zero_run (resetStepFields $st) hs.rf))).trans ?_
  simp only [partialSpecM_modify_bind_run]
  exact partialSpecM_bind_run_error _ _ $fetch))

/--
The step wrapper's fault path. Under `ReadyToStepCore s`, if `Fetch_And_Execute`, run from
`beforeFetch s`, raises an exception `info` in state `t`, and `Handle_Exception` delivers it from
`t` to `u`, then `step s` goes on to `u` with the per-step flags cleared (`finishFault`).
-/
theorem step_of_fetchAndExecute_fault [PhysicalMemory σ] [Bindings]
    [translation : Translate_Linear_To_Physical.Semantics σ]
    [events : Handle_Vectored_Event.Semantics σ] (s t u : X86.State σ) (h : ReadyToStepCore s)
    (info : Exception_Info)
    (hfetch : Fetch_And_Execute.run (beforeFetch s) =
      some (.error (.raised (.Exception_Info info)), t))
    (hhandle : (Handle_Exception info.vector info.linear_address info.error_code).run t =
      some (.ok (), u)) :
    X86.Machine.step s translation events = some (.next (finishFault u)) := by
  unfold X86.Machine.step
  have hrun : X86.Helpers.Step.run s = some (.ok (), finishFault u) := by
    unfold X86.Helpers.Step
    simp only [partialSpecM_get_bind_run, partialSpecM_modify_bind_run,
      partialSpecM_liftTotal_modify_bind_run, X86.Concurrent_Exception.setvalid,
      X86.Default_Error_Code.assign, x86_runtime, pure_bind]
    refine (partialSpecM_bind_run _ _ (t := finishFault u) (value := ()) ?_).trans ?_
    · rw [partialSpecM_tryCatch_run_error _ _ (e := .raised (.Exception_Info info)) (t := t)
        ?hbody]
      · rw [partialSpecM_bind_run _ _ hhandle]
        simp only [h.movss,
          Bool.false_eq_true, ↓reduceIte]
        rfl
      case hbody =>
        fetch_error_body s h hfetch
    · rfl
  rw [hrun]
  rfl

/-- An external failure during fetch or execution propagates through the processor step
with its original reason and failure state. -/
theorem step_of_fetchAndExecute_externalFailure [PhysicalMemory σ] [Bindings]
    [tr : Translate_Linear_To_Physical.Semantics σ] [ev : Handle_Vectored_Event.Semantics σ]
    (s t : X86.State σ) (h : ReadyToStepCore s) (why : String)
    (hfetch : Fetch_And_Execute.run (beforeFetch s) = some (.error (.externalFailure why), t)) :
    X86.Machine.step s tr ev = some (.failed (.externalFailure why) t) := by
  unfold X86.Machine.step
  have hrun : X86.Helpers.Step.run s = some (.error (.externalFailure why), t) := by
    unfold X86.Helpers.Step
    simp only [partialSpecM_get_bind_run, partialSpecM_modify_bind_run,
      partialSpecM_liftTotal_modify_bind_run, X86.Concurrent_Exception.setvalid,
      X86.Default_Error_Code.assign, x86_runtime, pure_bind]
    apply partialSpecM_bind_run_error
    rw [partialSpecM_tryCatch_run_error _ _ (e := .externalFailure why) (t := t) ?hbody]
    · rfl
    case hbody =>
      fetch_error_body s h hfetch
  rw [hrun]
  rfl

/-! ### The resume flag does not change a step

A fault is delivered with RF (RFLAGS bit 16) set, and the instruction may run again from there; the
step lemmas above ask RF clear (`ReadyToStepCore.rf`). The step checks debug traps, which RF does
not change, then clears RF, so the step from a state is the step from it with RF clear. -/

/-- The state with RFLAGS' resume flag (RF, bit 16) clear. -/
def clearResumeFlag (s : X86.State σ) : X86.State σ :=
  { s with RFLAGS := X86.Runtime.setSlice s.RFLAGS 16 1 0 }

/-- The debug-trap check passes, the state unchanged, from a state whose `clearResumeFlag` is ready
to step: with TF clear and no breakpoint enabled, RF changes nothing. -/
theorem checkDebugTraps_run_of_clearResumeFlag [X86.Get_CPUID_Value.Binding σ]
    [X86.Helpers.Unimplemented_Feature.Binding σ] (s : X86.State σ) (branch : Bool)
    (h : ReadyToStepCore (clearResumeFlag s)) :
    (Check_Debug_Traps branch).run s = (.ok (), s) := by
  have htf : BitVec.extractLsb' 8 1 s.RFLAGS = 0 := by
    have hkeep : (clearResumeFlag s).RFLAGS.extractLsb' 8 1 = s.RFLAGS.extractLsb' 8 1 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rcases (by omega : i = 0) with rfl
      simp only [clearResumeFlag, BitVec.getLsbD_extractLsb']
      rw [getLsbD_setSlice _ _ _ _ _ (by decide : 8 < 64)]
      simp
    rw [← hkeep]
    exact h.tf.tf
  have hb := getInstructionBreakpointMatch_run s h.cs h.lma h.debug
  have hg : (get : X86.Runtime.SpecM X86.Exception (X86.State σ) (X86.State σ)).run s =
      (.ok s, s) := rfl
  have hr : X86.RFLAGS.RF.run s = (.ok (s.RFLAGS.extractLsb' 16 1), s) := rfl
  have ht : X86.RFLAGS.TF.run s = (.ok 0, s) := by
    change (Except.ok (ε := X86.Runtime.Error X86.Exception) (BitVec.extractLsb' 8 1 s.RFLAGS),
      s) = _
    rw [htf]
  have hc : X86.IA32_DEBUGCTL.BTF.run s = (.ok (BitVec.extractLsb' 1 1 s.IA32_DEBUGCTL), s) := rfl
  have hz : (Std.Bits.Zero 4 : X86.Runtime.SpecM X86.Exception (X86.State σ) (BitVec 4)).run s =
      (.ok 0, s) := rfl
  unfold Check_Debug_Traps
  rw [accelerated_eq_self]
  unfold Check_Debug_Traps.source
  cases hrep : s.Repeat_String_Operation <;>
  cases hrf : (s.RFLAGS.extractLsb' 16 1 == 0) <;>
  simp only [hrep, specM_bind_run _ _ hz, pure_bind, specM_bind_run _ _ hg,
    specM_bind_run _ _ hr, specM_bind_run _ _ ht, specM_bind_run _ _ hc,
    show s.AET_EVENT_CTRL.ENABLE = 0 from h.aet,
    show s.Event_Blocked.MOVSS_BLOCKING = false from h.movss,
    show s.Debug_Single_Step_Trap_Detected = false from h.singleStep,
    show s.Debug_Task_Switch_Trap_Detected = false from h.taskSwitch,
    show s.Debug_Breakpoint_Trap_Detected = false from h.breakpoint,
    show s.Debug_Bus_Lock_Trap_Detected = false from h.busLock,
    specM_bind_run _ _ hb, hrf,
    HAnd.hAnd, AndOp.and, strictAnd, HOr.hOr, OrOp.or, strictOr,
    BitVec.reduceBEq, Bool.not_false, Bool.not_true, Bool.false_and,
    Bool.and_true, Bool.false_or, Bool.true_and,
    Bool.false_eq_true, ↓reduceIte, specM_pure_run]

/-- Binds whose first parts run alike run alike. -/
private theorem bind_run_congr {ε α β τ : Type}
    {a a' : X86.Runtime.PartialSpecM ε τ α}
    (b : α → X86.Runtime.PartialSpecM ε τ β) {s s' : τ}
    (h : a.run s = a'.run s') : (a >>= b).run s = (a' >>= b).run s' := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind,
    ExceptT.bindCont] at *
  rw [h]

/-- A `tryCatch` whose bodies run alike runs alike. -/
private theorem tryCatch_run_congr {ε α τ : Type}
    {a a' : X86.Runtime.PartialSpecM ε τ α}
    (handler : X86.Runtime.Error ε → X86.Runtime.PartialSpecM ε τ α) {s s' : τ}
    (h : a.run s = a'.run s') : (tryCatch a handler).run s = (tryCatch a' handler).run s' := by
  simp only [tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch,
    ExceptT.run, ExceptT.mk, Bind.bind, StateT.bind] at *
  rw [h]

/-- **RF does not change a step.** The generated step (`Step`) from a state runs as from the state
with RF clear, when that one is ready to step: the step checks debug traps, which RF does not
change (`checkDebugTraps_run_of_clearResumeFlag`), then clears RF. -/
theorem step_run_clearResumeFlag [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    (s : X86.State σ) (h : ReadyToStepCore (clearResumeFlag s)) :
    Step.run s = Step.run (clearResumeFlag s) := by
  have hid : clearResumeFlag (clearResumeFlag s) = clearResumeFlag s := by
    have hset := setRF_zero_run (clearResumeFlag s) h.rf
    have hrun : (X86.RFLAGS.setRF 0).run (clearResumeFlag s) =
        (.ok (), clearResumeFlag (clearResumeFlag s)) := rfl
    rw [hrun] at hset
    exact (Prod.mk.inj hset).2
  unfold Step
  simp only [partialSpecM_get_bind_run, partialSpecM_modify_bind_run,
    partialSpecM_liftTotal_modify_bind_run, X86.Concurrent_Exception.setvalid,
    X86.Default_Error_Code.assign, x86_runtime, pure_bind]
  apply bind_run_congr
  apply tryCatch_run_congr
  have hs := h.resetStepFields
  erw [partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _
      (handleAsynchronousEvent_run (resetStepFields s) hs.event hs.sti)),
    partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _
      (handleAsynchronousEvent_run (resetStepFields (clearResumeFlag s)) hs.event hs.sti))]
  simp only [Bool.not_false, ↓reduceIte, partialSpecM_get_bind_run,
    show (resetStepFields s).Thread_Status = .THREAD_ACTIVE from hs.active,
    show (resetStepFields (clearResumeFlag s)).Thread_Status = .THREAD_ACTIVE from hs.active]
  erw [partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _
      (inPVIMode_run (resetStepFields s) hs.cr4)),
    partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _
      (inPVIMode_run (resetStepFields (clearResumeFlag s)) hs.cr4)),
    partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _
      (inVMEMode_run (resetStepFields s) hs.cr4)),
    partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _
      (inVMEMode_run (resetStepFields (clearResumeFlag s)) hs.cr4))]
  have hvif (u : X86.State σ) : X86.RFLAGS.VIF.run u =
      (.ok (BitVec.extractLsb' 19 1 u.RFLAGS), u) := rfl
  have hvip (u : X86.State σ) : X86.RFLAGS.VIP.run u =
      (.ok (BitVec.extractLsb' 20 1 u.RFLAGS), u) := rfl
  simp only [partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ (hvif _)),
    partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ (hvip _)),
    HOr.hOr, OrOp.or, strictOr, HAnd.hAnd, AndOp.and, strictAnd,
    Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  erw [partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _
      (checkDebugTraps_run_of_clearResumeFlag (resetStepFields s) s.Branch_Taken hs)),
    partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _
      (checkDebugTraps_run (resetStepFields (clearResumeFlag s)) s.Branch_Taken hs))]
  simp only [X86.RFLAGS.setRF, partialSpecM_liftTotal_modify_bind_run]
  have hflags := congrArg (fun u => u.RFLAGS) hid
  change X86.Runtime.setSlice (X86.Runtime.setSlice s.RFLAGS 16 1 0) 16 1 0 =
    X86.Runtime.setSlice s.RFLAGS 16 1 0 at hflags
  simp only [clearResumeFlag, resetStepFields, hflags]
  rfl

/-- The machine's step from a state is its step from the state with RF clear, when that one is ready
to step (`step_run_clearResumeFlag`). -/
theorem step_clearResumeFlag [PhysicalMemory σ] [Bindings]
    [translation : Translate_Linear_To_Physical.Semantics σ]
    [events : Handle_Vectored_Event.Semantics σ]
    (s : X86.State σ) (h : ReadyToStepCore (clearResumeFlag s)) :
    X86.Machine.step s translation events =
      X86.Machine.step (clearResumeFlag s) translation events := by
  unfold X86.Machine.step
  rw [step_run_clearResumeFlag s h]

end X86Proofs
