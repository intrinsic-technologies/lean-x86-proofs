import X86Proofs.CFG.Simulation
import X86Proofs.Program.Execution
import X86Proofs.Program.Entry
import X86Proofs.Program.ReadWrite.WriteFrame
import X86Proofs.Step.Sse
import Prelude.Execution.Termination

/-!
# The machine as a level, and CFG programs against it

lean-x86's machine, run by the return-boundary runner (`Program/Execution.lean`), as a level of the
refinement chain (a `Semantics`, `Core/Simulation.lean`), the simulations of a CFG program by it,
and the routine theorems they give.

- **The machine.** `machine boundary`: a step advances, a return reaches the boundary
  (`AtBoundary`). `machineAnyReturn boundary` is the machine whose returns may also stop off the
  boundary: a lifted function's `ret` pops whatever is on the stack. `Simulation.toMachine` and
  `Simulation.toSegment` turn a simulation by it into one by the machine or by its segments.
- **Simulations of a program.** `MachineSimulation` and `MachineSegmentSimulation` (lean-hashes'
  `CFGSimulation` and `CFGSegmentSimulation`) are simulations of a program by the machine and by its
  segments, built per block (`MachineSimulation.BlockSimulation`, `MachineSimulation.of_blocks`)
  with the runner's `Advances` and `Returns` (`Outcome.MatchedByMachine`,
  `Outcome.MatchedBySegment`). A call inside a block is matched through the callee's summary
  (`Summary.matchedByMachine`, `Summary.matchedBySegment`).
- **Routine theorems.** `RoutineReturns.of_simulation`: a simulation of `hi` by the machine at the
  boundary of a call at `initial`, an execution of `hi`, and the output relation give the unique
  execution `Prelude.UniqueExecution` asks for. `RoutineResult` bundles the Prelude-level facts a
  statement lists about the final state, from an invariant (`MachineInvariant`) the simulation's
  output relation carries.
-/

namespace X86Proofs.CFG

open X86 X86.Machine X86.UserProcess X86Proofs

/-! ## The machine as a level -/

section Machine

variable [Bindings] {boundary : ReturnBoundary}

/-- The machine at return boundary `boundary`, as a level: a step advances, a return reaches the
boundary. -/
def machine (boundary : ReturnBoundary) : Semantics where
  State := RamState
  Output := RamState
  Step s t := ∃ n, Advances boundary n s t
  Ret s t := ∃ n, Returns boundary n s t

/-- The machine's runs are the runner's advances. -/
theorem machine_reaches_iff {s t : (machine boundary).State} :
    (machine boundary).Reaches s t ↔ ∃ n, Advances boundary n s t := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, (advances_zero _ _ _).mpr rfl⟩
    | step hs _ ih =>
      obtain ⟨m, hm⟩ := hs
      obtain ⟨n, hn⟩ := ih
      exact ⟨m + n, hm.trans hn⟩
  · rintro ⟨n, h⟩
    exact .step ⟨n, h⟩ (.refl _)

/-- The machine's executions are the runner's returns. -/
theorem machine_exec_iff {s t : (machine boundary).State} :
    (machine boundary).Exec s t ↔ ∃ n, Returns boundary n s t := by
  constructor
  · intro h
    induction h with
    | ret hr => exact hr
    | step hs _ ih =>
      obtain ⟨m, hm⟩ := hs
      obtain ⟨n, hn⟩ := ih
      exact ⟨m + n, hm.returns hn⟩
  · rintro ⟨n, h⟩
    exact .ret ⟨n, h⟩

/-- The executions of the machine's segments are the runner's advances. -/
theorem machine_segment_exec_iff {s t : (machine boundary).State} :
    (machine boundary).segment.Exec s t ↔ ∃ n, Advances boundary n s t :=
  Semantics.segment_exec_iff.trans machine_reaches_iff

/-- The caller's return address lies outside `code`: no instruction of `code` is at it. -/
def ReturnOutside (boundary : ReturnBoundary) (code : CodeMap) : Prop :=
  ∀ x ∈ code, x.1 ≠ boundary.rip

/-- The machine at return boundary `boundary`, as a level whose returns are an advance to a state
off the boundary, or the runner's return. A lifted function's `ret` is one or the other, by what it
pops. -/
def machineAnyReturn (boundary : ReturnBoundary) : Semantics where
  State := RamState
  Output := RamState
  Step s t := ∃ n, Advances boundary n s t
  Ret s t := ∃ n, (Advances boundary n s t ∧ ¬ AtBoundary boundary t) ∨ Returns boundary n s t

end Machine

end X86Proofs.CFG

/-! A simulation by `machineAnyReturn` as one by the machine or its segments, stated in
`Simulation`'s namespace so that `Simulation.toMachine` and `sim.toSegment` name them
(`Core/Simulation.lean` knows no machine). -/

namespace X86Proofs.Simulation

open X86 X86.Machine X86.UserProcess CFG

variable [Bindings] {boundary : ReturnBoundary} {hi : Semantics} {R : hi.State → RamState → Prop}
  {post : hi.Output → RamState → Prop}

/-- A simulation by the machine returning either way is one by the machine at the boundary, when
every output relation puts the machine at the boundary (a routine's return). -/
theorem toMachine (sim : Simulation (machineAnyReturn boundary) hi R post)
    (h : ∀ o t, post o t → AtBoundary boundary t) : Simulation (machine boundary) hi R post where
  step hx hs := sim.step hx hs
  ret hx hr := by
    obtain ⟨o', he, hp⟩ := sim.ret hx hr
    obtain ⟨u, hu, n, hret⟩ := Semantics.exec_iff.mp he
    exact ⟨o', Semantics.Reaches.exec (L := machine boundary) hu
      (.ret ⟨n, hret.resolve_left fun h' => h'.2 (h _ _ hp)⟩), hp⟩

/-- A simulation by the machine returning either way is one by the machine's segments, when no
output relation puts the machine at the boundary (a callee returning into its caller). -/
theorem toSegment (sim : Simulation (machineAnyReturn boundary) hi R post)
    (h : ∀ o t, post o t → ¬ AtBoundary boundary t) :
    Simulation (machine boundary).segment hi R post where
  step hx hs := sim.step hx hs
  ret hx hr := by
    obtain ⟨o', he, hp⟩ := sim.ret hx hr
    obtain ⟨u, hu, n, hret⟩ := Semantics.exec_iff.mp he
    rcases hret with ⟨hadv, -⟩ | hret
    · exact ⟨o', Semantics.segment_exec_iff.mpr
        (Semantics.Reaches.tail (L := machine boundary) hu ⟨n, hadv⟩), hp⟩
    · exact absurd (Returns.atBoundary hret) (h _ _ hp)

end X86Proofs.Simulation

namespace X86Proofs.CFG

open X86 X86.Machine X86.UserProcess X86Proofs

/-! ## CFG programs against the machine -/

section CFGMachine

variable {Op : Nat → Type} {Label Value Store : Type} {signature : Label → Nat} {results : Nat}
  {program : Program Op Label signature results} {dialect : Dialect Op Value Store} [Bindings]
  {boundary : ReturnBoundary}
  {R : CFG.State Value Store Label signature results → RamState → Prop}
  {post : Output Value Store results → RamState → Prop}

/-- The machine implements `program`, through `R`, and returns through `boundary` with `post` when
the program returns (lean-hashes' `CFGSimulation`). -/
abbrev MachineSimulation (program : Program Op Label signature results)
    (dialect : Dialect Op Value Store) (boundary : ReturnBoundary)
    (R : CFG.State Value Store Label signature results → RamState → Prop)
    (post : Output Value Store results → RamState → Prop) : Prop :=
  Simulation (machine boundary) (program.sem dialect) R post

/-- The machine's segments implement `program`, through `R`, and reach a state with `post` when
the program returns (lean-hashes' `CFGSegmentSimulation`; a callee inside its caller). -/
abbrev MachineSegmentSimulation (program : Program Op Label signature results)
    (dialect : Dialect Op Value Store) (boundary : ReturnBoundary)
    (R : CFG.State Value Store Label signature results → RamState → Prop)
    (post : Output Value Store results → RamState → Prop) : Prop :=
  Simulation (machine boundary).segment (program.sem dialect) R post

/-- What the machine, from `s`, must do to match a block's outcome: going on by an advance to a
related state, a return by the runner's return at a state related to the output by `post`. A stuck
block asks nothing. `Outcome.MatchedBy` the machine, stated with the runner
(`MatchedByMachine.toMatchedBy`). -/
def Outcome.MatchedByMachine (boundary : ReturnBoundary)
    (R : CFG.State Value Store Label signature results → RamState → Prop)
    (post : Output Value Store results → RamState → Prop) (s : RamState) :
    Outcome Value Store Label signature results → Prop
  | .next state => ∃ n t, Advances boundary n s t ∧ R state t
  | .done output => ∃ n t, Returns boundary n s t ∧ post output t
  | .stuck => True

/-- `Outcome.MatchedByMachine` for a callee inside its caller: a return is an advance too. -/
def Outcome.MatchedBySegment (boundary : ReturnBoundary)
    (R : CFG.State Value Store Label signature results → RamState → Prop)
    (post : Output Value Store results → RamState → Prop) (s : RamState) :
    Outcome Value Store Label signature results → Prop
  | .next state => ∃ n t, Advances boundary n s t ∧ R state t
  | .done output => ∃ n t, Advances boundary n s t ∧ post output t
  | .stuck => True

/-- Block `label` of `program` against the machine: from every state at `label` related to `s`,
the machine matches the block's outcome (`Program.BlockSimulation` with the runner). -/
def MachineSimulation.BlockSimulation (program : Program Op Label signature results)
    (dialect : Dialect Op Value Store) (boundary : ReturnBoundary)
    (R : CFG.State Value Store Label signature results → RamState → Prop)
    (post : Output Value Store results → RamState → Prop) (label : Label) : Prop :=
  ∀ (arguments : Values Value (signature label)) (store : Store)
    (stack : List (StackFrame Value Label signature results)) (s : RamState),
    R ⟨⟨label, arguments, store⟩, stack⟩ s →
      (program.step dialect ⟨⟨label, arguments, store⟩, stack⟩).MatchedByMachine boundary R post s

/-- Block `label` of `program` against the machine's segments. -/
def MachineSegmentSimulation.BlockSimulation (program : Program Op Label signature results)
    (dialect : Dialect Op Value Store) (boundary : ReturnBoundary)
    (R : CFG.State Value Store Label signature results → RamState → Prop)
    (post : Output Value Store results → RamState → Prop) (label : Label) : Prop :=
  ∀ (arguments : Values Value (signature label)) (store : Store)
    (stack : List (StackFrame Value Label signature results)) (s : RamState),
    R ⟨⟨label, arguments, store⟩, stack⟩ s →
      (program.step dialect ⟨⟨label, arguments, store⟩, stack⟩).MatchedBySegment boundary R post s

namespace Outcome

variable {s s' : RamState} {t : Outcome Value Store Label signature results}

/-- An advance before a matched outcome. -/
theorem MatchedByMachine.advances {m : Nat} (h : Advances boundary m s s')
    (hm : t.MatchedByMachine boundary R post s') : t.MatchedByMachine boundary R post s := by
  cases t with
  | next state =>
    obtain ⟨n, u, hadv, hu⟩ := hm
    exact ⟨m + n, u, h.trans hadv, hu⟩
  | done output =>
    obtain ⟨n, u, hret, hu⟩ := hm
    exact ⟨m + n, u, h.returns hret, hu⟩
  | stuck => trivial

/-- An advance before a matched outcome of a segment. -/
theorem MatchedBySegment.advances {m : Nat} (h : Advances boundary m s s')
    (hm : t.MatchedBySegment boundary R post s') : t.MatchedBySegment boundary R post s := by
  cases t with
  | next state =>
    obtain ⟨n, u, hadv, hu⟩ := hm
    exact ⟨m + n, u, h.trans hadv, hu⟩
  | done output =>
    obtain ⟨n, u, hadv, hu⟩ := hm
    exact ⟨m + n, u, h.trans hadv, hu⟩
  | stuck => trivial

/-- `MatchedByMachine` is `MatchedBy` the machine. -/
theorem MatchedByMachine.toMatchedBy (hm : t.MatchedByMachine boundary R post s) :
    t.MatchedBy (machine boundary) R post s := by
  cases t with
  | next state =>
    obtain ⟨n, u, hadv, hu⟩ := hm
    exact ⟨u, .step ⟨n, hadv⟩ (.refl _), hu⟩
  | done output =>
    obtain ⟨n, u, hret, hu⟩ := hm
    exact ⟨u, .ret ⟨n, hret⟩, hu⟩
  | stuck => trivial

/-- `MatchedBySegment` is `MatchedBy` the machine's segments. -/
theorem MatchedBySegment.toMatchedBy (hm : t.MatchedBySegment boundary R post s) :
    t.MatchedBy (machine boundary).segment R post s := by
  cases t with
  | next state =>
    obtain ⟨n, u, hadv, hu⟩ := hm
    exact ⟨u, .step ⟨n, hadv⟩ (.refl _), hu⟩
  | done output =>
    obtain ⟨n, u, hadv, hu⟩ := hm
    exact ⟨u, machine_segment_exec_iff.mpr ⟨n, hadv⟩, hu⟩
  | stuck => trivial

end Outcome

/-- A `MachineSimulation` from one obligation per label (`Simulation.of_blocks`). -/
theorem MachineSimulation.of_blocks
    (h : ∀ label, MachineSimulation.BlockSimulation program dialect boundary R post label) :
    MachineSimulation program dialect boundary R post :=
  Simulation.of_blocks fun label arguments store stack s hs =>
    (h label arguments store stack s hs).toMatchedBy

/-- A `MachineSegmentSimulation` from one obligation per label. -/
theorem MachineSegmentSimulation.of_blocks
    (h : ∀ label, MachineSegmentSimulation.BlockSimulation program dialect boundary R post label) :
    MachineSegmentSimulation program dialect boundary R post :=
  Simulation.of_blocks fun label arguments store stack s hs =>
    (h label arguments store stack s hs).toMatchedBy

/-- An execution of the program, from a state related to `s`, is matched by the runner returning
from `s` at a state related to the output. -/
theorem MachineSimulation.execution (sim : MachineSimulation program dialect boundary R post)
    {state : CFG.State Value Store Label signature results} {output : Output Value Store results}
    (h : program.Exec dialect state output) (s : RamState) (hs : R state s) :
    ∃ n t, Returns boundary n s t ∧ post output t := by
  obtain ⟨t, he, hp⟩ := Simulation.exec sim h.sem hs
  obtain ⟨n, hn⟩ := machine_exec_iff.mp he
  exact ⟨n, t, hn, hp⟩

/-- An execution of the program, from a state related to `s`, is matched by the runner advancing
from `s` to a state related to the output. -/
theorem MachineSegmentSimulation.execution
    (sim : MachineSegmentSimulation program dialect boundary R post)
    {state : CFG.State Value Store Label signature results} {output : Output Value Store results}
    (h : program.Exec dialect state output) (s : RamState) (hs : R state s) :
    ∃ n t, Advances boundary n s t ∧ post output t := by
  obtain ⟨t, he, hp⟩ := Simulation.exec sim h.sem hs
  obtain ⟨n, hn⟩ := machine_segment_exec_iff.mp he
  exact ⟨n, t, hn, hp⟩

end CFGMachine

section MachineCalls

variable {Op : Nat → Type} {Label Value Store : Type} {signature : Label → Nat} {results : Nat}
  [Bindings] {boundary : ReturnBoundary}
  {R : CFG.State Value Store Label signature results → RamState → Prop}
  {post : Output Value Store results → RamState → Prop}
  {α β : Type} {Entry : α → RamState → Prop} {f : α → β} {Done : β → RamState → Prop}

/-- A call inside a caller's block, against the machine: the machine advances from `s` to the
callee's entry on `a` (`hpre`, `he`), the callee runs by its summary, and from every state where it
has returned with `Done (f a)` the rest of the block matches the outcome (`hrest`). -/
theorem Summary.matchedByMachine (h : Summary (machine boundary) Entry f Done) {m : Nat}
    {s s₁ : RamState} {a : α} (hpre : Advances boundary m s s₁) (he : Entry a s₁)
    {t : Outcome Value Store Label signature results}
    (hrest : ∀ u, Done (f a) u → t.MatchedByMachine boundary R post u) :
    t.MatchedByMachine boundary R post s := by
  obtain ⟨u, hu, hd⟩ := h a s₁ he
  obtain ⟨n, hn⟩ := machine_reaches_iff.mp hu
  exact Outcome.MatchedByMachine.advances hpre (Outcome.MatchedByMachine.advances hn (hrest u hd))

/-- `Summary.matchedByMachine` in a caller that is itself a callee (`Outcome.MatchedBySegment`). -/
theorem Summary.matchedBySegment (h : Summary (machine boundary) Entry f Done) {m : Nat}
    {s s₁ : RamState} {a : α} (hpre : Advances boundary m s s₁) (he : Entry a s₁)
    {t : Outcome Value Store Label signature results}
    (hrest : ∀ u, Done (f a) u → t.MatchedBySegment boundary R post u) :
    t.MatchedBySegment boundary R post s := by
  obtain ⟨u, hu, hd⟩ := h a s₁ he
  obtain ⟨n, hn⟩ := machine_reaches_iff.mp hu
  exact Outcome.MatchedBySegment.advances hpre (Outcome.MatchedBySegment.advances hn (hrest u hd))

end MachineCalls

/-! ## Routine theorems -/

/-- Called from `initial`, the routine returns: the runner with the boundary of a near call at
`initial` returns with least fuel `fuel` at the unique final state `final`, and `post final`. -/
def RoutineReturns (bindings : Bindings) (initial : RamState) (post : RamState → Prop) : Prop :=
  ∃ fuel final, Prelude.UniqueExecution initial fuel final ∧ post final

/-- A routine's return from a simulation of `hi` by the machine at the boundary of a call at
`initial` (`hb`), an execution of `hi` from a point related to `initial`, and the output
relation. -/
theorem RoutineReturns.of_simulation [bindings : Bindings] {initial : RamState}
    {boundary : ReturnBoundary} (hb : Prelude.nearReturn64Boundary initial = .ok boundary)
    {hi : Semantics} {R : hi.State → RamState → Prop} {post : hi.Output → RamState → Prop}
    (sim : Simulation (machine boundary) hi R post)
    {x : hi.State} {o : hi.Output} (hexec : hi.Exec x o) (hentry : R x initial) :
    RoutineReturns bindings initial (post o) := by
  obtain ⟨final, he, hpost⟩ := sim.exec hexec hentry
  obtain ⟨n, hn⟩ := machine_exec_iff.mp he
  obtain ⟨fuel, hunique⟩ := Returns.unique_of_boundary hb hn
  exact ⟨fuel, final, hunique, hpost⟩

section

variable {Op : Nat → Type} {Label Value Store : Type} {signature : Label → Nat} {results : Nat}
  {program : Program Op Label signature results} {dialect : Dialect Op Value Store}

/-- `RoutineReturns.of_simulation` for a CFG program. -/
theorem RoutineReturns.of_cfg [bindings : Bindings] {initial : RamState}
    {boundary : ReturnBoundary} (hb : Prelude.nearReturn64Boundary initial = .ok boundary)
    {R : CFG.State Value Store Label signature results → RamState → Prop}
    {post : Output Value Store results → RamState → Prop}
    (sim : MachineSimulation program dialect boundary R post)
    {state : CFG.State Value Store Label signature results} {output : Output Value Store results}
    (hexec : program.Exec dialect state output) (hentry : R state initial) :
    RoutineReturns bindings initial (post output) :=
  of_simulation hb sim hexec.sem hentry

end

/-- Weaken what the routine promises. -/
theorem RoutineReturns.mono {bindings : Bindings} {initial : RamState}
    {post post' : RamState → Prop} (h : RoutineReturns bindings initial post)
    (hpost : ∀ final, post final → post' final) : RoutineReturns bindings initial post' :=
  let ⟨fuel, final, hu, hp⟩ := h
  ⟨fuel, final, hu, hpost final hp⟩

/-- What every state of a routine's run keeps, from its initial state `original`: ready to step,
SSE supported, memory outside `regions` as in `original`, the direction flag clear. -/
structure MachineInvariant [Bindings] {n : Nat} (original : RamState)
    (regions : Vector Prelude.MemoryRegion n) (s : RamState) : Prop where
  ready : ReadyToStep s
  sse : Prelude.SupportedSSE Bindings.processor s
  written : Prelude.MemoryWriteFrame original s regions
  direction : Prelude.RFLAGS.DirectionFlagClear s.RFLAGS

namespace MachineInvariant

variable [Bindings] {n : Nat} {original s t : RamState} {regions : Vector Prelude.MemoryRegion n}

/-- A supported machine state: `ReadyToStep` and `SupportedSSE`. -/
theorem supported (h : MachineInvariant original regions s) :
    Prelude.SupportedIntegerMachineState Bindings.processor s :=
  h.ready.supported h.sse

/-- The invariant at the start of the run. -/
theorem initial (hready : ReadyToStep s) (hsse : Prelude.SupportedSSE Bindings.processor s)
    (hdf : Prelude.RFLAGS.DirectionFlagClear s.RFLAGS) : MachineInvariant s regions s :=
  ⟨hready, hsse, memoryWriteFrame_refl s regions, hdf⟩

/-- The invariant at a starting state with the library's assumptions (`EntryReady`). -/
theorem of_entryReady {code : CodeMap} (h : EntryReady code s)
    (hdf : Prelude.RFLAGS.DirectionFlagClear s.RFLAGS) : MachineInvariant s regions s :=
  initial h.ready h.sse hdf

/-- The invariant after a run to a ready state that keeps SSE, the direction flag and memory
outside `regions` (`Prelude.MemoryWriteFrame`). -/
theorem of_writeFrame (h : MachineInvariant original regions s) (hready : ReadyToStep t)
    (hsse : Prelude.SupportedSSE Bindings.processor t)
    (hwritten : Prelude.MemoryWriteFrame s t regions)
    (hdf : Prelude.RFLAGS.DirectionFlagClear t.RFLAGS) : MachineInvariant original regions t :=
  ⟨hready, hsse, memoryWriteFrame_trans h.written hwritten, hdf⟩

/-- The invariant after a change `AgreesExcept cs` allows, to a ready state, when the memory
components of `cs` lie in `regions` and `cs` does not write the direction flag. -/
theorem of_agreesExcept {cs : List Component} (h : MachineInvariant original regions s)
    (hready : ReadyToStep t) (hag : AgreesExcept cs s t) (hw : WritesWithin cs regions)
    (hdf : Component.df ∉ cs) :
    MachineInvariant original regions t :=
  h.of_writeFrame hready (SupportedSSE.of_agreesExcept hag h.sse) (hag.memoryWriteFrame hw)
    (hag.directionFlagClear hdf h.direction)

end MachineInvariant

/-- What a routine's return concludes, in the shape of lean-hashes' statement: called from
`initial`, the runner returns with least fuel `fuel` at the unique final state `final`, a supported
machine state whose memory outside `regions` is as in `initial`, with the direction flag clear and
`post final`. -/
def RoutineResult (bindings : Bindings) (initial : RamState) {n : Nat}
    (regions : Vector Prelude.MemoryRegion n) (post : RamState → Prop) : Prop :=
  ∃ fuel final, Prelude.UniqueExecution initial fuel final ∧
    Prelude.SupportedIntegerMachineState bindings.processor final ∧
    Prelude.MemoryWriteFrame initial final regions ∧
    Prelude.RFLAGS.DirectionFlagClear final.RFLAGS ∧ post final

/-- The bundled conclusions from a routine's return whose final state has the invariant. -/
theorem RoutineResult.of_routineReturns [bindings : Bindings] {initial : RamState} {n : Nat}
    {regions : Vector Prelude.MemoryRegion n} {post : RamState → Prop}
    (h : RoutineReturns bindings initial fun t => MachineInvariant initial regions t ∧ post t) :
    RoutineResult bindings initial regions post :=
  let ⟨fuel, final, hu, hinv, hp⟩ := h
  ⟨fuel, final, hu, hinv.supported, hinv.written, hinv.direction, hp⟩

/-- `RoutineReturns.of_simulation` with the bundled conclusions: the simulation's output relation
gives the invariant at the final state. -/
theorem RoutineResult.of_simulation [bindings : Bindings] {initial : RamState} {n : Nat}
    {regions : Vector Prelude.MemoryRegion n} {boundary : ReturnBoundary}
    (hb : Prelude.nearReturn64Boundary initial = .ok boundary) {hi : Semantics}
    {R : hi.State → RamState → Prop} {post : hi.Output → RamState → Prop}
    (sim : Simulation (machine boundary) hi R
      fun o t => MachineInvariant initial regions t ∧ post o t)
    {x : hi.State} {o : hi.Output} (hexec : hi.Exec x o) (hentry : R x initial) :
    RoutineResult bindings initial regions (post o) :=
  RoutineResult.of_routineReturns (RoutineReturns.of_simulation hb sim hexec hentry)

/-- Weaken what the routine promises. -/
theorem RoutineResult.mono {bindings : Bindings} {initial : RamState} {n : Nat}
    {regions : Vector Prelude.MemoryRegion n} {post post' : RamState → Prop}
    (h : RoutineResult bindings initial regions post) (hpost : ∀ final, post final → post' final) :
    RoutineResult bindings initial regions post' :=
  let ⟨fuel, final, hu, hs, hw, hd, hp⟩ := h
  ⟨fuel, final, hu, hs, hw, hd, hpost final hp⟩

end X86Proofs.CFG
