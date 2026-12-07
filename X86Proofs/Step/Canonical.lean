import X86Proofs.Core.Runtime
import X86Proofs.Core.Mode

/-!
# Canonical addresses, for any machine

`Is_Canonical_Wrt_Paging_Mode` on an access of `count` bytes checks its first and last byte at
position 48 when 4-level paging is on and LAM is off. `isCanonicalWrtPagingMode_run_of_position`
is that reduction for any machine, and `isCanonicalWrtPagingMode_run_zero` the size-0 check of
`Check_New_RIP`, which looks at the first byte alone; `isCanonicalWrtPagingMode_zero_run`: in any
mode the size-0 check is that of a 1-byte access. Each machine supplies the control-register
bits and the position checks (addresses below 4 GiB on the bare machine,
`isCanonicalWrtPagingMode_run` in `Step/LogicalToLinear.lean`; below 2^47 for a LinuxUser
process). This file is the one place that looks inside `Is_Canonical_Wrt_Paging_Mode`.
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

/-- An access of `count` bytes at `address` is canonical in 4-level paging without LAM, if its
first and last bytes are canonical at position 48. `ignoreLAM` is lean-x86's flag for an
instruction fetch; with LAM not reported the answer is the same either way. -/
theorem isCanonicalWrtPagingMode_run_of_position [Bindings] {σ : Type} (s : X86.State σ)
    (address : BitVec 64) (count : Nat)
    (hpg : s.CR0.extractLsb' 31 1 = 1) (hpae : s.CR4.extractLsb' 5 1 = 1)
    (hla57 : s.CR4.extractLsb' 12 1 = 0) (hlme : s.IA32_EFER.LME = 1)
    (hl : (CPUID_LAM : X86.Runtime.SpecM X86.Exception (X86.State σ) Bool) s = (.ok false, s))
    (hpos : 0 < count)
    (hfirst : Is_Canonical_Wrt_Position address 48 = .ok true)
    (hlast : Is_Canonical_Wrt_Position (address + BitVec.ofNat 64 count - 1#64) 48 = .ok true)
    (ignoreLAM : Bool := false) :
    (Is_Canonical_Wrt_Paging_Mode address ((count : Int) * 8) ignoreLAM).run s = (.ok true, s) := by
  have hnonneg : 0 ≤ ((count : Int) * 8) := by omega
  have hnonzero : ((count : Int) * 8) ≠ 0 := by omega
  simp [Is_Canonical_Wrt_Paging_Mode, hl, cr0PG_eq, cr4PAE_eq, X86.CR4.LA57, bind, pure, get,
    getThe, ExceptT.bind, ExceptT.pure, ExceptT.run, ExceptT.mk, ExceptT.bindCont, StateT.bind,
    StateT.pure, MonadStateOf.get, StateT.get, Functor.map, StateT.map, Bind.bind, Pure.pure,
    ExceptT.lift, liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, x86_runtime,
    hpg, hpae, hla57, hlme, stdSubtractInt_eq_ok (n := 64) _ _ (by decide),
    hfirst, Except.mapError, strictAnd, HAnd.hAnd, AndOp.and, Bool.and, hnonneg, hnonzero]
  rw [hlast]
  rfl

/-- The size-0 check (`Check_New_RIP`'s, of a target alone) in 4-level paging without LAM: only
the address itself is checked at position 48, with or without LAM masking (`ignoreLAM`). -/
theorem isCanonicalWrtPagingMode_run_zero [Bindings] {σ : Type} (s : X86.State σ)
    (address : BitVec 64)
    (hpg : s.CR0.extractLsb' 31 1 = 1) (hpae : s.CR4.extractLsb' 5 1 = 1)
    (hla57 : s.CR4.extractLsb' 12 1 = 0) (hlme : s.IA32_EFER.LME = 1)
    (hl : (CPUID_LAM : X86.Runtime.SpecM X86.Exception (X86.State σ) Bool) s = (.ok false, s))
    (hfirst : Is_Canonical_Wrt_Position address 48 = .ok true) (ignoreLAM : Bool := false) :
    (Is_Canonical_Wrt_Paging_Mode address (((0 : Nat) : Int) * 8) ignoreLAM).run s =
      (.ok true, s) := by
  simp [Is_Canonical_Wrt_Paging_Mode, hl, cr0PG_eq, cr4PAE_eq, X86.CR4.LA57, bind, pure, get,
    getThe, ExceptT.bind, ExceptT.pure, ExceptT.run, ExceptT.mk, ExceptT.bindCont, StateT.bind,
    StateT.pure, MonadStateOf.get, StateT.get, Functor.map, StateT.map, Bind.bind, Pure.pure,
    ExceptT.lift, liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, x86_runtime,
    hpg, hpae, hla57, hlme, hfirst, Except.mapError, strictAnd, HAnd.hAnd, AndOp.and, Bool.and]

/-- The size-0 check (`Check_New_RIP`'s, of a target alone) is the check of a 1-byte access at
the same address, in any mode and with or without LAM masking (`ignoreLAM`, which
`Check_New_RIP` sets): the last byte of a 1-byte access is its first, so both look at the address
alone. A machine's canonicality of data accesses (`DataModel.canonical`) so gives a branch
target's. -/
theorem isCanonicalWrtPagingMode_zero_run [Bindings] {σ : Type} (s : X86.State σ)
    (address : BitVec 64) (ignoreLAM : Bool := false) :
    (Is_Canonical_Wrt_Paging_Mode address 0 ignoreLAM).run s =
      (Is_Canonical_Wrt_Paging_Mode address (((1 : Nat) : Int) * 8) ignoreLAM).run s := by
  have hp : ∀ {ε α β : Type} (a : α) (f : α → StateT (X86.State σ) Id (Except ε β)),
      (StateT.pure (Except.ok a) : StateT (X86.State σ) Id (Except ε α)).bind
        (ExceptT.bindCont f) = f a := fun _ _ => rfl
  simp [Is_Canonical_Wrt_Paging_Mode, cr0PG_eq, cr4PAE_eq, X86.CR4.LA57, bind, pure, get,
    getThe, ExceptT.bind, ExceptT.pure, ExceptT.run, ExceptT.mk, ExceptT.bindCont, StateT.bind,
    StateT.pure, MonadStateOf.get, StateT.get, Functor.map, StateT.map, Bind.bind, Pure.pure,
    ExceptT.lift, liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, x86_runtime,
    stdSubtractInt_eq_ok (n := 64) _ _ (by decide), Except.mapError, hp, BitVec.add_sub_cancel]

end X86Proofs
