/-!
# Levels driven by decisions, and lockstep between them

A machine whose environment decides what the program cannot (which task runs, what an instruction
reads that is unspecified, how a syscall is answered) steps on a **decision**: its step is a
function of the state and one decision. A level above it
that takes the same decisions, one step for one step, is related to it by a `Lockstep`, and then
the two levels' runs agree decision for decision. Nothing here is about x86 or about a particular
decision type.

- **Levels.** `DecisionSemantics Decision Event`: states and a step on a decision, which gives the
  next state and the events the step emits (`StepResult.next`), rejects the decision as impossible
  in that state (`reject`), or is stuck (`stuck`: a failed guard of an upper level, a gap of the
  machine's model). `DecisionSemantics.run` follows a list of decisions to the first rejection or
  stuck step.
- **Lockstep.** `Lockstep lo hi R`: a step of `hi` that goes on is the step of `lo` on the same
  decision, with the same events, to a related state, and a decision `hi` rejects `lo` rejects. A
  stuck step of `hi` asks nothing: whoever proves a property of `hi`'s runs shows they are never
  stuck.
- **Runs.** `Lockstep.run`: unless `hi`'s run is stuck, the two runs end the same way after the
  same decisions, with the same events, in related states. So a hypothesis about `lo`'s run under
  some decisions is one about `hi`'s. `Lockstep.accepted`: decisions `lo` never rejects, `hi`
  accepts to the end, unless it is stuck.

`Simulation` (`Core/Simulation.lean`) relates levels whose steps differ in number; a `Lockstep`
relates levels that step together, which is what carries a hypothesis about a decision sequence,
such as fairness, from one to the other.
-/

namespace X86Proofs

/-- What a step on a decision does. -/
inductive StepResult (State Event : Type) where
  /-- The step goes on to `state`, emitting `events`. -/
  | next (state : State) (events : List Event)
  /-- The decision is impossible in this state. -/
  | reject
  /-- The level has no step here: a failed guard, or a limit of a model. -/
  | stuck

/-- A level whose steps are driven by decisions: its states, and its step on a decision. -/
structure DecisionSemantics (Decision Event : Type) where
  /-- The states of a run. -/
  State : Type
  /-- The step from a state on a decision. -/
  step : State → Decision → StepResult State Event

/-- Why a run stopped: its decisions ran out, the level rejected one, or it was stuck. -/
inductive RunEnd where
  | exhausted
  | rejected
  | stuck
  deriving DecidableEq

/-- Where a run stopped, the events along it, and why it stopped. At a rejection or a stuck step
the state is the one before that decision. -/
structure Run (State Event : Type) where
  state : State
  events : List Event
  ending : RunEnd

namespace DecisionSemantics

variable {Decision Event : Type}

/-- Follow `decisions` from `state`, until they run out or the first rejection or stuck step. -/
def run (L : DecisionSemantics Decision Event) : L.State → List Decision → Run L.State Event
  | state, [] => ⟨state, [], .exhausted⟩
  | state, decision :: rest =>
    match L.step state decision with
    | .next next events =>
      let later := L.run next rest
      { later with events := events ++ later.events }
    | .reject => ⟨state, [], .rejected⟩
    | .stuck => ⟨state, [], .stuck⟩

variable {L : DecisionSemantics Decision Event} {state next : L.State} {decision : Decision}
  {rest : List Decision} {events : List Event}

@[simp] theorem run_nil : L.run state [] = ⟨state, [], .exhausted⟩ := rfl

/-- A run whose first step goes on is the rest of the run, after the step's events. -/
theorem run_cons_next (h : L.step state decision = .next next events) :
    L.run state (decision :: rest) =
      { L.run next rest with events := events ++ (L.run next rest).events } := by
  simp only [run, h]

/-- A run whose first decision is rejected stops there. -/
theorem run_cons_reject (h : L.step state decision = .reject) :
    L.run state (decision :: rest) = ⟨state, [], .rejected⟩ := by
  simp only [run, h]

/-- A run whose first step is stuck stops there. -/
theorem run_cons_stuck (h : L.step state decision = .stuck) :
    L.run state (decision :: rest) = ⟨state, [], .stuck⟩ := by
  simp only [run, h]

end DecisionSemantics

/-- `lo` follows `hi` decision for decision, through the state relation `R`. -/
structure Lockstep {Decision Event : Type} (lo hi : DecisionSemantics Decision Event)
    (R : hi.State → lo.State → Prop) : Prop where
  /-- A step of `hi` that goes on is `lo`'s step on the same decision, with the same events. -/
  next : ∀ {x y : hi.State} {a : lo.State} {decision : Decision} {events : List Event},
    R x a → hi.step x decision = .next y events →
      ∃ b, lo.step a decision = .next b events ∧ R y b
  /-- A decision `hi` rejects, `lo` rejects. -/
  reject : ∀ {x : hi.State} {a : lo.State} {decision : Decision},
    R x a → hi.step x decision = .reject → lo.step a decision = .reject

namespace Lockstep

variable {Decision Event : Type} {lo mid hi : DecisionSemantics Decision Event}
  {R : hi.State → lo.State → Prop}

/-- A level follows itself. -/
theorem refl (L : DecisionSemantics Decision Event) : Lockstep L L Eq where
  next := by
    rintro x y a decision events rfl h
    exact ⟨y, h, rfl⟩
  reject := by
    rintro x a decision rfl h
    exact h

/-- Lockstep composes: if `lo` follows `mid` and `mid` follows `hi`, `lo` follows `hi`. -/
theorem trans {R₁ : mid.State → lo.State → Prop} {R₂ : hi.State → mid.State → Prop}
    (low : Lockstep lo mid R₁) (high : Lockstep mid hi R₂) :
    Lockstep lo hi fun x a => ∃ m, R₂ x m ∧ R₁ m a where
  next := by
    rintro x y a decision events ⟨m, hxm, hma⟩ h
    obtain ⟨n, hn, hyn⟩ := high.next hxm h
    obtain ⟨b, hb, hnb⟩ := low.next hma hn
    exact ⟨b, hb, n, hyn, hnb⟩
  reject := by
    rintro x a decision ⟨m, hxm, hma⟩ h
    exact low.reject hma (high.reject hxm h)

/-- Unless `hi`'s run is stuck, `lo`'s run on the same decisions ends the same way, with the same
events, in a related state. -/
theorem run (sim : Lockstep lo hi R) {x : hi.State} {a : lo.State} (h : R x a)
    (decisions : List Decision) (hstuck : (hi.run x decisions).ending ≠ .stuck) :
    (lo.run a decisions).ending = (hi.run x decisions).ending ∧
      (lo.run a decisions).events = (hi.run x decisions).events ∧
      R (hi.run x decisions).state (lo.run a decisions).state := by
  induction decisions generalizing x a with
  | nil => exact ⟨rfl, rfl, h⟩
  | cons decision rest ih =>
    cases hstep : hi.step x decision with
    | next y events =>
      obtain ⟨b, hb, hyb⟩ := sim.next h hstep
      rw [DecisionSemantics.run_cons_next hstep] at hstuck ⊢
      rw [DecisionSemantics.run_cons_next hb]
      obtain ⟨hend, hevents, hrel⟩ := ih hyb hstuck
      exact ⟨hend, by rw [hevents], hrel⟩
    | reject =>
      rw [DecisionSemantics.run_cons_reject hstep,
        DecisionSemantics.run_cons_reject (sim.reject h hstep)]
      exact ⟨rfl, rfl, h⟩
    | stuck =>
      rw [DecisionSemantics.run_cons_stuck hstep] at hstuck
      exact absurd rfl hstuck

/-- Decisions `lo` never rejects, `hi` accepts to the end, unless it is stuck. -/
theorem accepted (sim : Lockstep lo hi R) {x : hi.State} {a : lo.State} (h : R x a)
    (decisions : List Decision) (hlo : (lo.run a decisions).ending ≠ .rejected)
    (hstuck : (hi.run x decisions).ending ≠ .stuck) :
    (hi.run x decisions).ending = .exhausted := by
  obtain ⟨hend, -, -⟩ := sim.run h decisions hstuck
  rw [hend] at hlo
  cases hending : (hi.run x decisions).ending with
  | exhausted => rfl
  | rejected => exact absurd hending hlo
  | stuck => exact absurd hending hstuck

end Lockstep

end X86Proofs
