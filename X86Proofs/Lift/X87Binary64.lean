import X86Proofs.Instructions.X87Binary64.Effect
import X86Proofs.Lift.Footprint

namespace X86Proofs.Lift

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs

variable {σ : Type} [PhysicalMemory σ]

/-- FLD can update any physical slot and FSTP can read any slot. Both guard the tag, TOP,
exception status and masks. FCS comes from the Linux user-segment invariant. -/
def x87Regs : List Reg :=
  [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw]

private theorem fpr_mem : ∀ r : BitVec 3, Reg.fpr r ∈ x87Regs := by decide

/-- The x87 operand values shared between the machine and its instruction state. -/
private structure StackEq (s t : X86.State σ) : Prop where
  status : (Operand.fsw : Operand 16).read t = Operand.fsw.read s
  tags : (Operand.ftw : Operand 16).read t = Operand.ftw.read s
  control : (Operand.fcw : Operand 16).read t = Operand.fcw.read s
  slot : ∀ r, (Operand.fpr r : Operand 80).read t = (Operand.fpr r).read s

private theorem StackEq.fromRegs {p : BitVec 64} {L : List Reg} (s : X86.State σ)
    (h : ∀ r ∈ x87Regs, r ∈ L) : StackEq s (stateOf p (entriesOf L s) s.external) := by
  refine ⟨?_, ?_, ?_, fun r => ?_⟩
  · exact congrArg (Value.get 16) (read_stateOf_entriesOf s (h .fsw (by decide)))
  · exact congrArg (Value.get 16) (read_stateOf_entriesOf s (h .ftw (by decide)))
  · exact congrArg (Value.get 16) (read_stateOf_entriesOf s (h .fcw (by decide)))
  · exact congrArg (Value.get 80) (read_stateOf_entriesOf s (h (.fpr r) (fpr_mem r)))

theorem X87StackOk.of_stateOf (pop : Bool) {p : BitVec 64} {L : List Reg} (s : X86.State σ)
    (h : ∀ r ∈ x87Regs, r ∈ L) :
    X87StackOk pop (stateOf p (entriesOf L s) s.external) → X87StackOk pop s := by
  have hs := StackEq.fromRegs (p := p) s h
  simp only [X87StackOk, hs.status, hs.tags, hs.control, hs.slot]
  exact id

private theorem fld64_local (p : BitVec 64) (len : Nat) (am : AddrMode) :
    Effect.Local (σ := σ) (fld64Effect p len am) := by
  refine ⟨fun _ _ _ => rfl, fun s t h => ?_, fun _ _ _ => rfl, fun _ _ _ _ hi => congrArg some hi, ?_⟩
  · simp only [fld64Effect, fld64Value, x87Top, AddrMode.addr_obs h, h.read_fsw, h.read_ftw,
      h.read_mem, h.read_fpr]
    rfl
  · intro s w hw
    simp only [fld64Effect, x87MemWrites, List.mem_append, List.mem_map, List.mem_cons,
      List.mem_nil_iff, or_false] at hw
    rcases hw with ⟨_, _, rfl⟩ | rfl | rfl | rfl | rfl <;> change (_ : Nat) = _ <;> rfl

private theorem fstp64_local (p : BitVec 64) (len : Nat) (am : AddrMode) :
    Effect.Local (σ := σ) (fstp64Effect p len am) := by
  refine ⟨fun _ _ _ => rfl, fun s t h => ?_, fun _ _ _ => rfl, fun _ _ _ _ hi => congrArg some hi, ?_⟩
  · simp only [fstp64Effect, fstp64Value, x87Top, AddrMode.addr_obs h, h.read_fsw, h.read_ftw,
      h.read_fcw, h.read_fpr]
  · intro s w hw
    simp only [fstp64Effect, x87MemWrites, List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact (by decide : 64 % 8 = 0)
    all_goals rfl

theorem fld64Effect_footprint (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (fld64Effect p len am) (x87Regs ++ addrRegs am) []
      (x87Slots.map Component.fpr ++ [.ftw, .fsw, .fcc, .fpuPtr, .rip]) := by
  refine ⟨.ofLocal (fld64_local ..), ?_, ?_, by lift_params, ?_⟩
  · intro s
    have h := StackEq.fromRegs (p := p) s (fun r (hr : r ∈ x87Regs) => List.mem_append_left (addrRegs am) hr)
    simp only [fld64Effect, fld64Value, x87Top, h.status, h.slot, h.tags,
      Operand.read_mem_external, stateOf_external, addr_stateOf_append]
    rfl
  · unfold x87Regs; lift_closed
  · intro s c _; rw [fld64Effect_components]

theorem fstp64Effect_footprint (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (fstp64Effect p len am) (x87Regs ++ addrRegs am) []
      [.ftw, .fsw, .fcc, .fpuPtr, .rip] := by
  refine ⟨.ofLocal (fstp64_local ..), ?_, ?_, by lift_params, ?_⟩
  · intro s
    have h := StackEq.fromRegs (p := p) s (fun r (hr : r ∈ x87Regs) => List.mem_append_left (addrRegs am) hr)
    simp only [fstp64Effect, fstp64Value, x87Top, h.status, h.slot, h.tags, h.control, addr_stateOf_append]
  · unfold x87Regs; lift_closed
  · lift_components [fstp64Effect_components]

end X86Proofs.Lift
