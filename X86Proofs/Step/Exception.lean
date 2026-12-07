import X86Proofs.Core.Mode
import X86Proofs.Core.Run

/-!
# Delivering an exception

What lean-x86's `Handle_Exception` does with an exception the step catches, and whether its
delivery pushes an error code (`Should_Push_Error_Code`). The step's fault path
(`step_of_fetchAndExecute_fault`, `Step/Wrapper.lean`) takes the delivery as a hypothesis; a
memory's event delivery (`Handle_Vectored_Event`) decides what delivering does, so these lemmas
leave it a hypothesis too:

- `handleException_run_hardware`: an exception other than `#PF`, `#DF` and `#DB`, with none
  pending, is delivered as a hardware exception at RIP, which leaves none pending;
- `handleException_run_pf`: a `#PF` first sets CR2 to the faulting address (LAM off), then is
  delivered the same way;
- `shouldPushErrorCode_run_hardware`: in IA-32e mode a hardware exception pushes an error code
  exactly for `#DF`, `#TS`, `#NP`, `#SS`, `#GP`, `#PF`, `#AC` and `#CP`.

The only module that unfolds `Handle_Exception` and `Should_Push_Error_Code` (architecture.md §2
rule 5).
-/

namespace X86Proofs

open X86 X86.Machine X86.Helpers X86.UserProcess

variable {σ : Type}

/-- **Delivering a hardware exception.** `Handle_Exception` of a vector in range that is not `#PF`,
`#DF` or `#DB`, with no exception pending, delivers it as a hardware exception at RIP and leaves no
exception pending. -/
theorem handleException_run_hardware [Get_CPUID_Value.Binding σ]
    [Handle_Vectored_Event.Semantics σ] (fault delivered : X86.State σ) (vector : Int)
    (address : BitVec 64) (errorCode : BitVec 32)
    (hrange : X86.Runtime.inRange vector 0 255 = true)
    (hpf : (vector == PF_Exception) = false) (hdf : (vector == DF_Exception) = false)
    (hdb : (vector == DB_Exception) = false)
    (concurrent : fault.Concurrent_Exception.valid = false)
    (deliver : (Handle_Vectored_Event.interpreted .Hardware_Exception vector errorCode
      fault.RIP).run fault = (.ok (), delivered)) :
    (Handle_Exception vector address errorCode).run fault =
      some (.ok (), { delivered with
        Concurrent_Exception := { delivered.Concurrent_Exception with valid := false } }) := by
  unfold Handle_Exception
  have hassert : (X86.Runtime.assert (X86.Runtime.inRange vector 0 255) :
      X86.Runtime.PartialSpecM Exception (X86.State σ) Unit).run fault = some (.ok (), fault) := by
    rw [assert_of_true hrange]
    rfl
  rw [partialSpecM_bind_run _ _ hassert]
  simp only [hpf, Bool.false_eq_true, ↓reduceIte]
  rw [partialSpecM_bind_run _ _ (partialSpecM_tryCatch_run _ _ ?body)]
  · rfl
  case body =>
    simp only [partialSpecM_get_bind_run, concurrent, Bool.false_eq_true, ↓reduceIte, hdf, hdb]
    exact partialSpecM_liftTotal_run _ deliver

/-- **Delivering a page fault.** `Handle_Exception` of a `#PF` at `address`, in 64-bit mode with no
exception pending and LAM off: CR2 set to the address, then the delivery as a hardware exception at
RIP, which leaves no exception pending. -/
theorem handleException_run_pf [Get_CPUID_Value.Binding σ] [Handle_Vectored_Event.Semantics σ]
    (fault delivered : X86.State σ) (address : BitVec 64) (errorCode : BitVec 32)
    (concurrent : fault.Concurrent_Exception.valid = false)
    (lam : CPUID_LAM.run fault = (.ok false, fault))
    (mode : In64BitMode fault)
    (deliver : (Handle_Vectored_Event.interpreted .Hardware_Exception PF_Exception errorCode
      fault.RIP).run { fault with CR2 := address } = (.ok (), delivered)) :
    (Handle_Exception PF_Exception address errorCode).run fault =
      some (.ok (), { delivered with
        Concurrent_Exception := { delivered.Concurrent_Exception with valid := false } }) := by
  unfold Handle_Exception
  have hassert : (X86.Runtime.assert (X86.Runtime.inRange PF_Exception 0 255) :
      X86.Runtime.PartialSpecM Exception (X86.State σ) Unit).run fault = some (.ok (), fault) :=
    rfl
  rw [partialSpecM_bind_run _ _ hassert]
  simp only [show (PF_Exception == PF_Exception) = true from rfl, ↓reduceIte, bind_assoc]
  rw [partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ lam),
    partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ mode)]
  simp only [HAnd.hAnd, AndOp.and, strictAnd, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, pure_bind, X86.CR2.assign, partialSpecM_liftTotal_modify_bind_run]
  rw [partialSpecM_bind_run _ _ (partialSpecM_tryCatch_run _ _ ?body)]
  · rfl
  case body =>
    simp only [partialSpecM_get_bind_run, concurrent, Bool.false_eq_true, ↓reduceIte,
      show (PF_Exception == DF_Exception) = false from rfl,
      show (PF_Exception == DB_Exception) = false from rfl]
    exact partialSpecM_liftTotal_run _ deliver

/-- The error-code decision for every event kind in IA-32e mode. -/
theorem shouldPushErrorCode_run (s : X86.State σ) (event : Vectored_Event_Type) (vector : Int)
    (valid : X86.Runtime.inRange vector 0 255 = true)
    (mode : Current_Mode.run s = (.ok .IA32e_Mode, s)) :
    (Should_Push_Error_Code event vector).run s =
      (.ok ((event == .Hardware_Exception) && ((vector == DF_Exception) || (vector == TS_Exception) ||
        (vector == NP_Exception) || (vector == SS_Exception) || (vector == GP_Exception) ||
        (vector == PF_Exception) || (vector == AC_Exception) || (vector == CP_Exception))), s) := by
  unfold Should_Push_Error_Code
  simp only [assert_of_true valid, pure_bind]
  refine (specM_bind_run _ _ mode).trans ?_
  cases event <;> rfl

/-- **Whether a delivery pushes an error code.** In IA-32e mode, for a hardware exception with a
vector in range, `Should_Push_Error_Code` says whether the vector is one of `#DF`, `#TS`, `#NP`,
`#SS`, `#GP`, `#PF`, `#AC` and `#CP`, the state unchanged. -/
theorem shouldPushErrorCode_run_hardware (s : X86.State σ) (vector : Int)
    (hrange : X86.Runtime.inRange vector 0 255 = true)
    (mode : Current_Mode.run s = (.ok .IA32e_Mode, s)) :
    (Should_Push_Error_Code .Hardware_Exception vector).run s =
      (.ok ((vector == DF_Exception) || (vector == TS_Exception) || (vector == NP_Exception) ||
        (vector == SS_Exception) || (vector == GP_Exception) || (vector == PF_Exception) ||
        (vector == AC_Exception) || (vector == CP_Exception)), s) :=
  shouldPushErrorCode_run s .Hardware_Exception vector hrange mode

end X86Proofs
