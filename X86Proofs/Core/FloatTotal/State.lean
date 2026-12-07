import X86Proofs.Core.FloatTotal.Operations

/-!
Unpacking preserves agreement between the cached NaN flag and the exponent and fraction fields,
including when DAZ replaces a subnormal with signed zero. Rounding sets both optional controls.
-/

namespace X86Proofs.FloatTotal

open X86 X86.Helpers X86.Runtime X86.Machine
open scoped X86.Runtime.Syntax

abbrev MachineM := SpecM X86.Exception RamState

def StateReturns (s : RamState) (m : MachineM α) (P : α → Prop) : Prop :=
  ∃ v, m.run s = (.ok v, s) ∧ P v

theorem StateReturns.bind {s : RamState} {m : MachineM α} {k : α → MachineM β}
    (hm : StateReturns s m P) (hk : ∀ v, P v → StateReturns s (k v) Q) :
    StateReturns s (m >>= k) Q := by
  obtain ⟨v, hv, hp⟩ := hm
  obtain ⟨a, ha, hq⟩ := hk v hp
  exact ⟨a, (specM_bind_run _ _ hv).trans ha, hq⟩

theorem StateReturns.lifted {m : Result α} (s : RamState) (hm : Returns m P) :
    StateReturns s (liftM m) P := by
  obtain ⟨v, hv, hp⟩ := hm
  exact ⟨v, liftM_run_of_ok hv s, hp⟩

theorem lift_ok {m : Result α} {v : α} (h : m = .ok v) : (liftM m : MachineM α) = pure v := by
  rw [h]; rfl

theorem read_ok {m : Type → Type} [Monad m] [MonadExcept (Error ε) m]
    (o : Option α) [Inhabited α] (h : o.isSome) :
    (readInitialized o : m α) = pure (o.getD default) := by
  cases o <;> first | rfl | contradiction

def raw (E N : Int) (x : Bits N) : UFloat E N :=
  (PFloatUnpack (E := E) (N := N) ⟨x⟩).toOption.getD default

def cleared {E N} (u : UFloat E N) : UFloat E N :=
  ⟨u.sign, 0, none, none, none, none, none, false, false⟩

def subnormal {E N} (u : UFloat E N) := (UFloatIsSubnormal u).toOption.getD false

theorem subnormal_eq (hf : Format E N) (u : UFloat E N) :
    UFloatIsSubnormal u = .ok (subnormal u) := by cases hf <;> rfl

theorem unpack (hf : Format E N) (s : RamState) (x : Bits N) (daz : Bool) :
    StateReturns s (FP.Unpack x E daz) (fun u => u.isnan = nan u) := by
  have hr : (FP.Unpack (size := N) x E daz : MachineM _).run s =
      ((if (daz and subnormal (raw E N x)) then pure (cleared (raw E N x))
        else pure (raw E N x)) : MachineM _).run s := by cases hf <;> rfl
  unfold StateReturns
  rw [hr]
  split
  · exact ⟨_, rfl, by cases hf <;> dsimp only [nan, cleared] <;> decide⟩
  · refine ⟨_, rfl, ?_⟩
    have hflags : (raw E N x).isnan = ((exponentBits E N x == BitVec.allOnes E.toNat) and
        !(fractionBits E N x == 0)) := by cases hf <;> rfl
    have hmag : (raw E N x).magnitude = x.extractLsb' 0 (N-1).toNat := by cases hf <;> rfl
    change (raw E N x).isnan = nan (raw E N x)
    rw [hflags, nan, hmag]
    unfold exponentBits fractionBits
    rw [BitVec.extractLsb'_extractLsb'_of_le (by cases hf <;> decide),
      BitVec.extractLsb'_extractLsb'_of_le (by cases hf <;> decide)]

theorem rounding_context (hf : Format E N) (s : RamState) (rm : Rounding_Mode) (ftz : Bool) :
    (FP.Rounding_Context E N rm ftz : MachineM _).run s =
      (.ok (context E N rm ftz (s.MXCSR.extractLsb' 10 1 == 1) (s.MXCSR.extractLsb' 11 1 == 1)), s) := by
  cases hf <;> rfl

def snan {E N} (u : UFloat E N) := (UFloatIsSNaN u).toOption.getD false

theorem snan_eq (hf : Format E N) (u : UFloat E N) :
    UFloatIsSNaN u = .ok (snan u) := by cases hf <;> rfl

def packed {E N} (u : UFloat E N) := (FP.Pack u).toOption.getD 0

theorem pack_eq (hf : Format E N) (u : UFloat E N) : FP.Pack u = .ok (packed u) := by
  cases hf <;> rfl

theorem inexact_eq (hf : Format E N) (u : UFloat E N) (hu : Initialized u) :
    UFloatIsInexact u = .ok (u.inexact.getD false) := by
  have h := hu.inexact
  cases hf <;>
    simp (disch := decide) only [UFloatIsInexact, assert_of_true, pure_bind, read_ok _ h] <;>
    change (if u.inexact.getD false then (pure true : Result _) else pure false) = .ok (u.inexact.getD false) <;>
    cases u.inexact.getD false <;> rfl

theorem format_size (hf : Format E N) : (N == 16 || N == 32 || N == 64) = true := by
  cases hf <;> decide

theorem format_exp (hf : Format E N) : (if N == 16 then 5 else if N == 32 then 8 else 11) = E := by
  cases hf <;> rfl

theorem StateReturns.after {s : RamState} {m : MachineM α} {k : α → MachineM β}
    (h : m.run s = (.ok v, s)) (hk : StateReturns s (k v) Q) : StateReturns s (m >>= k) Q := by
  obtain ⟨a, ha, hp⟩ := hk
  exact ⟨a, (specM_bind_run _ _ h).trans ha, hp⟩

theorem op_result (hf : Format E N) (op : «FP::Arithmetic_Op_Type») (x y : UFloat E N)
    (hx : nan x = false) (hy : nan y = false) (rm : Rounding_Mode) (ftz om um : Bool) (s : RamState) :
    StateReturns s (match op with
      | .FP_ADD => liftM (UFloatAdd x y (context E N rm ftz om um))
      | .FP_SUB => liftM (UFloatSub x y (context E N rm ftz om um))
      | .FP_MUL => liftM (UFloatMul x y (context E N rm ftz om um))
      | .FP_DIV => liftM (UFloatDiv x y (context E N rm ftz om um))) Initialized := by
  cases op <;> apply StateReturns.lifted
  · cases hf <;> apply uaddsub (by constructor) x y hx hy false
  · cases hf <;> apply uaddsub (by constructor) x y hx hy true
  · exact umul hf x y hx hy rm ftz om um
  · exact udiv hf x y hx hy rm ftz om um

end X86Proofs.FloatTotal
