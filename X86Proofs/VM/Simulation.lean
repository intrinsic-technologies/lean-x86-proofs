import X86Proofs.VM.Instrs
import X86Proofs.VM.Exec
import X86Proofs.Lift.BareMachine

/-!
# The bare machine refines the VM

From an image's certificate at the bare machine (`Image.Instrs bareMachine img`, `VM/Instrs.lean`),
the machine implements the bare-machine VM running the image:

- `Image.simulationFixed G base hout s₀ : Simulation (machineAnyReturn boundary) (bareVMInstr img)
  (FixedRel G base s₀) (FixedRetRel img base s₀)`: an instruction step of a thread is the machine's
  run of the instruction (`Image.Instrs.step`, an advance at a boundary whose return address is
  outside the image's code), and a return with no frame left the run of its `ret` (an advance off
  the boundary, or the runner's return), keeping what no instruction's effect writes
  (`fixedPart`) as in `s₀`. `machineAnyReturn` is the runner whose returns may stop off the
  boundary (`CFG/Machine.lean`): `Simulation.toMachine` makes it a simulation by the machine at the
  boundary when the output relation puts the machine there.
- `Image.simulation`: the same without `fixedPart`.
- `Image.blockSimulationFixed`, `Image.blockSimulation`: the same for the VM by blocks
  (`bareVM img`), through the instruction level (`Thread.instr_simulates`).

`base` is what the outermost return fixes (`StackOk`): a routine's caller asks for its signature's
returns.
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

variable [Bindings] {img : Image Ram}

/-- `ThreadRel` at the bare machine, with what no instruction's effect writes (`fixedPart`: the
segment registers, the control registers, …) as in the machine state `s₀`. -/
def FixedRel (G : Image.Instrs bareMachine img) (base : Nat) (s₀ : RamState) (t : Thread Ram)
    (s : RamState) : Prop :=
  ThreadRel G base t s ∧ fixedPart s = fixedPart s₀

/-- `ThreadRetRel` at the bare machine, with what no instruction's effect writes as in `s₀`. -/
def FixedRetRel (img : Image Ram) (base : Nat) (s₀ : RamState)
    (o : CFG.Output Value Ram Reg.count) (u : RamState) : Prop :=
  ThreadRetRel bareMachine img base o u ∧ fixedPart u = fixedPart s₀

variable {G : Image.Instrs bareMachine img} {base : Nat}

/-- A related state's RIP is an address of the image's code. -/
theorem ThreadAt.codeAt {t : Thread Ram} {s : RamState} (h : ThreadAt G base t s) :
    CodeAt img.code s.RIP := by
  obtain ⟨_, _, -, is, blockCode, -, -, -, hlock, hrip, -, hbytes, hblock, -⟩ := h
  rw [hrip]
  exact ((codeAt_codeRange (List.length_pos_iff.mpr hlock.code_ne_nil)).mono hbytes).mono hblock

/-- The bare machine runs a related thread's instruction step that goes on, in machine steps inside
the image's code, keeping `fixedPart`, to a related state: an advance at a boundary whose return
address is outside the image's code. -/
theorem Image.Instrs.advance (G : Image.Instrs bareMachine img) {boundary : ReturnBoundary}
    (hout : ReturnOutside boundary img.code) {s₀ s : RamState} {t t' : Thread Ram}
    (h : FixedRel G base s₀ t s) (hstep : t.step img = .next t') :
    ∃ u, (machineAnyReturn boundary).Reaches s u ∧ FixedRel G base s₀ t' u := by
  obtain ⟨blockCode, hin, u, ⟨k, hrun⟩, hfixed, hrel⟩ := G.step h.1 hstep
  have hne : u.RIP ≠ boundary.rip := ReturnOutside.ne hout hrel.boundary.codeAt
  exact ⟨u, .single ⟨k + 1, hrun.advances_to_label
    (ReturnOutside.mono hout fun x hx => hin x (onlyAt_sub x hx)) hne⟩, hrel,
    hfixed.trans h.2⟩

/-- The bare machine runs a related thread's instruction step that returns with no frame left, in
machine steps inside the image's code, keeping `fixedPart`, to a state related to the return: an
advance off the boundary, or the runner's return. -/
theorem Image.Instrs.ret (G : Image.Instrs bareMachine img) {boundary : ReturnBoundary}
    (hout : ReturnOutside boundary img.code) {s₀ s : RamState} {t : Thread Ram}
    {o : CFG.Output Value Ram Reg.count} (h : FixedRel G base s₀ t s)
    (hstep : t.step img = .done o) :
    ∃ u, (machineAnyReturn boundary).Exec s u ∧ FixedRetRel img base s₀ o u := by
  obtain ⟨blockCode, hin, u, ⟨k, hrun⟩, hfixed, hret⟩ := G.step_done h.1 hstep
  have hblockOut : ReturnOutside boundary (onlyAt blockCode s.RIP) :=
    ReturnOutside.mono hout fun x hx => hin x (onlyAt_sub x hx)
  refine ⟨u, .ret ⟨k + 1, ?_⟩, hret, hfixed.trans h.2⟩
  by_cases hat : AtBoundary boundary u
  · exact .inr (hrun.returns hblockOut (Nat.succ_ne_zero k) hat)
  · refine .inl ⟨hrun.advances hblockOut fun _ => ?_, hat⟩
    by_cases hrip : u.RIP = boundary.rip
    · exact .inr fun hrsp => hat ⟨hrip, hrsp⟩
    · exact .inl hrip

/-- **The bare machine implements the VM by instructions**, at any boundary whose return address
is outside the image's code, from the image's certificate, keeping what no instruction's effect
writes as in `s₀`. -/
theorem Image.simulationFixed (G : Image.Instrs bareMachine img) (base : Nat)
    {boundary : ReturnBoundary} (hout : ReturnOutside boundary img.code) (s₀ : RamState) :
    Simulation (machineAnyReturn boundary) (bareVMInstr img) (FixedRel G base s₀)
      (FixedRetRel img base s₀) where
  step hrel hstep := G.advance hout hrel hstep
  ret hrel hret := G.ret hout hrel hret

/-- **The bare machine implements the VM by instructions** (`Image.simulationFixed`, forgetting
`fixedPart`). -/
theorem Image.simulation (G : Image.Instrs bareMachine img) (base : Nat)
    {boundary : ReturnBoundary} (hout : ReturnOutside boundary img.code) :
    Simulation (machineAnyReturn boundary) (bareVMInstr img) (ThreadRel G base)
      (ThreadRetRel bareMachine img base) where
  step {_ _ s} hrel hstep :=
    let ⟨u, hreach, hrel'⟩ := G.advance hout (s₀ := s) ⟨hrel, rfl⟩ hstep
    ⟨u, hreach, hrel'.1⟩
  ret {_ _ s} hrel hret :=
    let ⟨u, hexec, hret'⟩ := G.ret hout (s₀ := s) ⟨hrel, rfl⟩ hret
    ⟨u, hexec, hret'.1⟩

/-- **The bare machine implements the VM by blocks** (`bareVM img`), through the instruction level
(`Thread.instr_simulates`), keeping what no instruction's effect writes as in `s₀`. -/
theorem Image.blockSimulationFixed (G : Image.Instrs bareMachine img) (base : Nat)
    {boundary : ReturnBoundary} (hout : ReturnOutside boundary img.code) (s₀ : RamState) :
    Simulation (machineAnyReturn boundary) (bareVM img) (FixedRel G base s₀)
      (FixedRetRel img base s₀) where
  step {x y a} hrel hstep := by
    obtain ⟨_, hr, rfl⟩ := (Thread.instr_simulates img).step (rfl : x = x) hstep
    exact (Image.simulationFixed G base hout s₀).reaches hr hrel
  ret {x o a} hrel hret := by
    obtain ⟨_, he, rfl⟩ := (Thread.instr_simulates img).ret (rfl : x = x) hret
    exact (Image.simulationFixed G base hout s₀).exec he hrel

/-- **The bare machine implements the VM by blocks** (`Image.blockSimulationFixed`, forgetting
`fixedPart`). -/
theorem Image.blockSimulation (G : Image.Instrs bareMachine img) (base : Nat)
    {boundary : ReturnBoundary} (hout : ReturnOutside boundary img.code) :
    Simulation (machineAnyReturn boundary) (bareVM img) (ThreadRel G base)
      (ThreadRetRel bareMachine img base) where
  step {x y a} hrel hstep := by
    obtain ⟨_, hr, rfl⟩ := (Thread.instr_simulates img).step (rfl : x = x) hstep
    exact (Image.simulation G base hout).reaches hr hrel
  ret {x o a} hrel hret := by
    obtain ⟨_, he, rfl⟩ := (Thread.instr_simulates img).ret (rfl : x = x) hret
    exact (Image.simulation G base hout).exec he hrel

end X86Proofs.VM
