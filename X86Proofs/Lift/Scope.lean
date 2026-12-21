import X86Proofs.Lift.Lockstep

set_option autoImplicit false

namespace X86Proofs.Lift.RegMap

open X86.Machine X86Proofs.CFG

def source? (ρ : RegMap) (index : Nat) : Option Nat :=
  (ρ.map Prod.swap).lookup index

def reconstructible (ρ : RegMap) (arity : Nat) : Bool :=
  ρ.all fun (reg, index) => index < arity && ρ.source? index == some reg

noncomputable def scope {σ : Type} [PhysicalMemory σ] (ρ : RegMap) (arity : Nat)
    (s : X86.State σ) : Values Value arity :=
  Vector.ofFn fun i =>
    match ρ.source? i.val with
    | some r =>
      if r < Reg.count then (Reg.ofIndex r).read s
      else (Reg.gpr (BitVec.ofNat 5 (r - Reg.count))).read s
    | none => ⟨1, 0⟩

theorem scope_get {σ : Type} [PhysicalMemory σ] {ρ : RegMap} {arity reg i : Nat}
    (bound : i < arity) (found : ρ.source? i = some reg) (s : X86.State σ) :
    Reg.slotMatches reg (ρ.scope arity s)[i] s := by
  simp only [scope, Vector.getElem_ofFn, found]
  unfold Reg.slotMatches
  split <;> rfl

theorem at_scope {σ : Type} [PhysicalMemory σ] {ρ : RegMap} {arity : Nat}
    (ok : ρ.reconstructible arity = true) (s : X86.State σ) : At ρ (ρ.scope arity s) s := by
  intro i j member
  have tested := List.all_eq_true.mp ok (i, j) member
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at tested
  exact ⟨tested.1, scope_get tested.1 tested.2 s⟩

end X86Proofs.Lift.RegMap
