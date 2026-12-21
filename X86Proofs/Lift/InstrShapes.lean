import X86Proofs.Lift.InstrOn

/-!
# An instruction's lockstep in one step, by its shape

The lockstep of an instruction inside a block (`InstrStepOn`, `Lift/InstrOn.lean`) is built from
its operations' rules: an `out` operation per output it keeps (`InstrInsideOn.out`), then its
`exec` (`InstrInsideOn.exec`), each with its side conditions on literals (operands present in the
register map, `operandsOk`; the map after it, `remapOk`; a register output's validity). A lifted
program's lockstep proofs state almost every instruction in one of three shapes: its `exec` alone,
one output then its `exec`, two outputs then its `exec`. Each shape has one rule here, generic in
the machine (`InstrMachine`), the instruction's facts and run, and the outputs, whose side
conditions on literals are a single Boolean the kernel evaluates (`by kernel_decide`): an
instruction's certificate is one application of a rule proved once, not the chain of the generic
rules and their side conditions elaborated one by one.

- `InstrStepOn.execOnly`: the `exec` alone (a store, a push, a compare whose flags no one reads).
- `InstrStepOn.regOut`: one register output, its validity (`EffectPart.regValid`) in the Boolean.
- `InstrStepOn.out1`: one output of any kind, its validity (`EffectPart.Valid`) and whether the
  effect sets the flags (`hsets`) as the rules take them.
- `InstrStepOn.out2`: two outputs likewise.
-/

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

variable {σ : Type}

/-- A register output that is valid for an instruction whose components are `cs` (as
`EffectPart.Valid` asks of a register: not a flag, not the flags' register, among the
components), decided on literals; `false` for a flag or the target. -/
def EffectPart.regValid (cs : List Component) : EffectPart → Bool
  | .reg r => !r.isFlag && decide (r ≠ .fcc) && decide (r.component ∈ cs)
  | _ => false

theorem EffectPart.valid_of_regValid {e : X86.State σ → Effect} {cs : List Component}
    {o : EffectPart} (h : o.regValid cs = true) : EffectPart.Valid e cs o ∧ o.isFlag = false := by
  cases o with
  | reg r =>
    simp only [EffectPart.regValid, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at h
    exact ⟨⟨h.1.1, h.1.2, h.2⟩, rfl⟩
  | _ => simp [EffectPart.regValid] at h

section Shapes

variable [PhysicalMemory σ] [MemoryLayout σ] [WriteGuard σ] {M : InstrMachine σ}
  {code blockCode : CodeMap} {n : Nat} {ρ ρ' : RegMap} {p p' : BitVec 64} {ib : List UInt8}
  {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {R : List Reg} {F : List StatusFlag}
  {cs : List Component}

/-- An instruction that keeps no output: its `exec` operation alone, the operands and the
register map after it checked at once. -/
theorem InstrStepOn.execOnly (facts : InstrFacts p pre e R F cs)
    (run : M.RunsEffect code blockCode p ib (Reg.operands R F) pre e)
    (hrip : ∀ s, pre s → (e s).rip = p') (next : p + BitVec.ofNat 64 ib.length = p')
    {args : Vector (Fin n) (Reg.operands R F).length}
    (h : (operandsOk ρ (Reg.operands R F) args && remapOk ρ [] cs ρ') = true) :
    InstrStepOn M code blockCode ρ p ib
      (.letOp (.exec p pre e (Reg.operands R F)) args .nil : Ops (OpOn σ) n (n + 1)) ρ' p' := by
  simp only [Bool.and_eq_true] at h
  exact InstrStepOn.ofInside (InstrInsideOn.exec facts run hrip next h.1 h.2)

/-- An instruction that keeps one output `o` of any kind, then runs: the operands of both
operations and the register map after it checked at once. -/
theorem InstrStepOn.out1 (facts : InstrFacts p pre e R F cs)
    (run : M.RunsEffect code blockCode p ib (Reg.operands R F) pre e) (o : EffectPart)
    (valid : EffectPart.Valid e cs o)
    (hsets : o.isFlag = true → R.any Reg.isFlag = false → ∀ s, (e s).flags.isSome = true)
    (hrip : ∀ s, pre s → (e s).rip = p') (next : p + BitVec.ofNat 64 ib.length = p')
    {args : Vector (Fin n) (o.reads R F).length}
    {args' : Vector (Fin (n + 1)) (Reg.operands R F).length}
    (h : (operandsOk ρ (o.reads R F) args && operandsOk ρ (Reg.operands R F) args' &&
      remapOk ρ [(o, n)] cs ρ') = true) :
    InstrStepOn M code blockCode ρ p ib
      (.letOp (.out p e (o.reads R F) o) args
        (.letOp (.exec p pre e (Reg.operands R F)) args' .nil)) ρ' p' := by
  simp only [Bool.and_eq_true] at h
  exact InstrStepOn.ofInside (InstrInsideOn.out facts o valid hsets h.1.1
    (InstrInsideOn.exec facts run hrip next h.1.2 h.2))

/-- An instruction that keeps one register output `o`, then runs: the output's validity
(`EffectPart.regValid`), the operands of both operations and the register map after it checked at
once. -/
theorem InstrStepOn.regOut (facts : InstrFacts p pre e R F cs)
    (run : M.RunsEffect code blockCode p ib (Reg.operands R F) pre e) (o : EffectPart)
    (hrip : ∀ s, pre s → (e s).rip = p') (next : p + BitVec.ofNat 64 ib.length = p')
    {args : Vector (Fin n) (o.reads R F).length}
    {args' : Vector (Fin (n + 1)) (Reg.operands R F).length}
    (h : (o.regValid cs && operandsOk ρ (o.reads R F) args &&
      operandsOk ρ (Reg.operands R F) args' && remapOk ρ [(o, n)] cs ρ') = true) :
    InstrStepOn M code blockCode ρ p ib
      (.letOp (.out p e (o.reads R F) o) args
        (.letOp (.exec p pre e (Reg.operands R F)) args' .nil)) ρ' p' := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨valid, hflag⟩ := EffectPart.valid_of_regValid (e := e) h.1.1.1
  exact InstrStepOn.out1 facts run o valid (fun h => absurd h (by simp [hflag])) hrip next
    (by simp only [Bool.and_eq_true]; exact ⟨⟨h.1.1.2, h.1.2⟩, h.2⟩)

/-- An instruction that keeps two outputs `o₁` and `o₂`, then runs: the operands of the three
operations and the register map after it checked at once. -/
theorem InstrStepOn.out2 (facts : InstrFacts p pre e R F cs)
    (run : M.RunsEffect code blockCode p ib (Reg.operands R F) pre e) (o₁ o₂ : EffectPart)
    (valid₁ : EffectPart.Valid e cs o₁)
    (hsets₁ : o₁.isFlag = true → R.any Reg.isFlag = false → ∀ s, (e s).flags.isSome = true)
    (valid₂ : EffectPart.Valid e cs o₂)
    (hsets₂ : o₂.isFlag = true → R.any Reg.isFlag = false → ∀ s, (e s).flags.isSome = true)
    (hrip : ∀ s, pre s → (e s).rip = p') (next : p + BitVec.ofNat 64 ib.length = p')
    {args₁ : Vector (Fin n) (o₁.reads R F).length}
    {args₂ : Vector (Fin (n + 1)) (o₂.reads R F).length}
    {args' : Vector (Fin (n + 2)) (Reg.operands R F).length}
    (h : (operandsOk ρ (o₁.reads R F) args₁ && operandsOk ρ (o₂.reads R F) args₂ &&
      operandsOk ρ (Reg.operands R F) args' && remapOk ρ [(o₁, n), (o₂, n + 1)] cs ρ') = true) :
    InstrStepOn M code blockCode ρ p ib
      (.letOp (.out p e (o₁.reads R F) o₁) args₁
        (.letOp (.out p e (o₂.reads R F) o₂) args₂
          (.letOp (.exec p pre e (Reg.operands R F)) args' .nil))) ρ' p' := by
  simp only [Bool.and_eq_true] at h
  exact InstrStepOn.ofInside (InstrInsideOn.out facts o₁ valid₁ hsets₁ h.1.1.1
    (InstrInsideOn.out facts o₂ valid₂ hsets₂ h.1.1.2
      (InstrInsideOn.exec facts run hrip next h.1.2 h.2)))

end Shapes

end X86Proofs.Lift
