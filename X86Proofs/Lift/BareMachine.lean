import X86Proofs.Lift.InstrOn

/-!
# The bare machine, as a machine instructions are proved against

`bareMachine`: the bare machine (`X86.Machine.Ram`) as an `InstrMachine` (`Lift/InstrOn.lean`):
ready to step with SSE supported at every boundary, an instruction's run its machine steps inside
the block's code, keeping what no instruction's effect writes (`fixedPart`). An instruction's run
on it, from its run with its effect (`RunsEffect.machine`) or from its specification
(`InstrSpec.runsEffect`). The VM's lockstep at the bare machine (`VM/Instrs.lean`, a lifted
program's `M.Fn.<F>.Instrs`) is proved against it.
-/

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

/-- The bare machine, as a machine the lifted IR's instructions are proved against: at every
boundary the state is ready to step with SSE supported, and an instruction of a block's code `c`
runs from `t` to `u` in one or more machine steps, every state between at `t`'s address in `c`,
keeping what no instruction's effect writes (`fixedPart`). At least one step, and between them the
instruction's address, so that an infinite run of the VM is one of the machine, at the addresses
the VM's run goes through (`VM/Diverge.lean`). -/
def bareMachine [Bindings] : InstrMachine Ram where
  Ready _ t := ReadyToStep t ∧ Prelude.SupportedSSE Bindings.processor t
  Step c t Q := ∃ u, (∃ k, Runs (onlyAt c t.RIP) (k + 1) t u) ∧ fixedPart u = fixedPart t ∧ Q u
  mono := fun ⟨u, hrun, hfixed, hq⟩ h => ⟨u, hrun, hfixed, h u hq⟩

section Runs

variable [Bindings] {code : CodeMap} {blockCode : CodeMap}

/-- The bare machine runs an instruction from its run with its effect (`RunsEffect`: one step,
`StepEffect.runs`, or a `rep` string instruction's loop) whose writes have supported sizes: with
its memory the start's with the effect's writes applied, since the write guard makes the bytes it
writes present (`exec_run`'s argument). -/
theorem RunsEffect.machine {p : BitVec 64} {ib : List UInt8} {pre : RamState → Prop}
    {e : RamState → Effect} (run : RunsEffect pre (codeRange p ib) e)
    (full : ∀ s, ∀ w ∈ (e s).writes, w.Full) (L : List Reg) :
    bareMachine.RunsEffect code blockCode p ib L pre e := by
  intro t _ hready hcode hib hblock hpre _ hok
  obtain ⟨havoid, hpresent⟩ := hok
  obtain ⟨m, t', hrun, hready', hholds⟩ :=
    run t hready.1 (hcode.mono fun x hx => hblock x (hib x hx)) hpre
  refine ⟨t', ⟨m, hrun.mono (onlyAt_mono hib)⟩, hholds.agrees.rest,
    ⟨hready', SupportedSSE.of_agreesExcept hholds.agrees hready.2⟩, hholds.codeIn havoid hcode,
    ?_, external_eq_of_holds hholds (full t) hpresent⟩
  rwa [clearRep_eq hready.1.ready.repeatClear, clearRep_eq hready'.ready.repeatClear]

/-- The bare machine runs an instruction with a specification (`InstrSpec`). -/
theorem InstrSpec.runsEffect {p : BitVec 64} {ib : List UInt8} {pre : RamState → Prop}
    {e : RamState → Effect} {R : List Reg} {F : List StatusFlag} {cs : List Component}
    (spec : InstrSpec p ib pre e R F cs) (L : List Reg) :
    bareMachine.RunsEffect code blockCode p ib L pre e :=
  spec.run.machine spec.isLocal.full L

end Runs

end X86Proofs.Lift
