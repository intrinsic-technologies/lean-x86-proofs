import X86Proofs.Core.Simulation
import X86Proofs.Core.Lockstep

/-!
# Infinite runs, and refinements that keep them

`Simulation.exec` (`Core/Simulation.lean`) carries a finite execution of the upper level down; a
run that never returns proves nothing there, since a step of the upper level may be matched by no
step of the lower one. This module carries infinite runs down, for levels with returns and for
levels driven by decisions. Nothing here is about x86.

- **Infinite runs.** `Semantics.Plus` is one or more steps (CompCert's `plus`);
  `Semantics.Diverges L s` is an infinite run of `L` from `s` (each state stepping to the next: it
  never returns and is never stuck). It is proved from an invariant that always steps
  (`Diverges.of_invariant`), or always reaches itself again in one or more steps
  (`Diverges.of_plus_invariant`: a loop's head), and survives steps before it
  (`Semantics.Reaches.diverges`).
- **Simulations that keep them.** `PlusSimulation lo hi R`: every step of `hi` from a state
  related to `a` is matched by one or more steps of `lo` from `a`, to a related state (CompCert's
  `fsim_simulation` with `plus`). `PlusSimulation.diverges`: an infinite run of `hi` from a state
  related to `a` is matched by one of `lo` from `a`. The machine's own measure of an infinite run,
  its runner's fuel, is in `VM/Diverge.lean`.
- **Decision streams.** A level driven by decisions (`DecisionSemantics`) runs forever on an
  infinite stream of decisions when it neither rejects nor is stuck on any of its prefixes
  (`DecisionSemantics.Forever`, over the prefixes `take ds n`, `(List.range n).map ds`
  by `take_eq_map_range`; `Forever.of_invariant` from an invariant that every next decision
  keeps, `run_take_quiet` when it does so with no events). A `Lockstep` matches each step by one,
  so it keeps such runs, with the same events on every prefix (`Lockstep.forever`). The stream may
  interleave any tasks' decisions.
-/

namespace X86Proofs

namespace Semantics

variable {L : Semantics} {s t u : L.State}

/-! ## Infinite runs -/

/-- One or more steps. -/
def Plus (L : Semantics) (s t : L.State) : Prop := ∃ u, L.Step s u ∧ L.Reaches u t

/-- An infinite run of `L` from `s`: states from `s`, each stepping to the next. It never returns
and is never stuck. -/
def Diverges (L : Semantics) (s : L.State) : Prop :=
  ∃ run : Nat → L.State, run 0 = s ∧ ∀ n, L.Step (run n) (run (n + 1))

/-- One step is one or more. -/
theorem Plus.single (h : L.Step s t) : L.Plus s t := ⟨t, h, .refl t⟩

/-- One or more steps are steps. -/
theorem Plus.reaches (h : L.Plus s t) : L.Reaches s t :=
  let ⟨_, hs, hr⟩ := h
  .step hs hr

/-- One or more steps, then steps. -/
theorem Plus.trans_reaches (h₁ : L.Plus s t) (h₂ : L.Reaches t u) : L.Plus s u :=
  let ⟨v, hs, hr⟩ := h₁
  ⟨v, hs, hr.trans h₂⟩

/-- Steps, then one or more. -/
theorem Reaches.trans_plus (h₁ : L.Reaches s t) (h₂ : L.Plus t u) : L.Plus s u := by
  induction h₁ with
  | refl => exact h₂
  | step hs _ ih => exact ⟨_, hs, (ih h₂).reaches⟩

/-- Steps, then one more. -/
theorem Reaches.tail_plus (h : L.Reaches s t) (hs : L.Step t u) : L.Plus s u :=
  h.trans_plus (.single hs)

/-- One or more steps compose. -/
theorem Plus.trans (h₁ : L.Plus s t) (h₂ : L.Plus t u) : L.Plus s u :=
  h₁.trans_reaches h₂.reaches

/-- **An invariant that always steps gives an infinite run** (the coinduction principle of
`Diverges`). -/
theorem Diverges.of_invariant (Inv : L.State → Prop) (h0 : Inv s)
    (hstep : ∀ x, Inv x → ∃ y, L.Step x y ∧ Inv y) : L.Diverges s := by
  let next : {x // Inv x} → {x // Inv x} := fun x =>
    ⟨Classical.choose (hstep x.1 x.2), (Classical.choose_spec (hstep x.1 x.2)).2⟩
  let run : Nat → {x // Inv x} := fun n => Nat.rec ⟨s, h0⟩ (fun _ x => next x) n
  exact ⟨fun n => (run n).1, rfl, fun n => (Classical.choose_spec (hstep (run n).1 (run n).2)).1⟩

/-- **An invariant reached again in one or more steps gives an infinite run**: a loop whose
head, with the invariant, runs one or more steps to its head again with the invariant. -/
theorem Diverges.of_plus_invariant (Inv : L.State → Prop) (h0 : Inv s)
    (hstep : ∀ x, Inv x → ∃ y, L.Plus x y ∧ Inv y) : L.Diverges s := by
  refine Diverges.of_invariant (fun x => ∃ y, Inv y ∧ L.Reaches x y) ⟨s, h0, .refl s⟩ ?_
  rintro x ⟨y, hy, hxy⟩
  cases hxy with
  | refl =>
    obtain ⟨z, ⟨v, hv, hvz⟩, hz⟩ := hstep x hy
    exact ⟨v, hv, z, hz, hvz⟩
  | step hs hr => exact ⟨_, hs, y, hy, hr⟩

/-- An infinite run goes on: its first step, to a state an infinite run goes on from. -/
theorem Diverges.step (h : L.Diverges s) : ∃ t, L.Step s t ∧ L.Diverges t := by
  obtain ⟨run, h0, hrun⟩ := h
  exact ⟨run 1, h0 ▸ hrun 0, fun n => run (n + 1), rfl, fun n => hrun (n + 1)⟩

/-- A step before an infinite run. -/
theorem Diverges.of_step (hs : L.Step s t) (h : L.Diverges t) : L.Diverges s :=
  Diverges.of_invariant (fun x => x = s ∨ L.Diverges x) (.inl rfl) fun x hx => by
    rcases hx with rfl | hx
    · exact ⟨t, hs, .inr h⟩
    · obtain ⟨y, hy, hd⟩ := hx.step
      exact ⟨y, hy, .inr hd⟩

/-- Steps before an infinite run. -/
theorem Reaches.diverges (hr : L.Reaches s t) (h : L.Diverges t) : L.Diverges s := by
  induction hr with
  | refl => exact h
  | step hs _ ih => exact .of_step hs (ih h)

end Semantics

/-! ## Simulations that keep infinite runs -/

/-- `lo` matches every step of `hi` from a state related to `a` by one or more steps from `a`,
to a related state (CompCert's `fsim_simulation` with `plus`). -/
structure PlusSimulation (lo hi : Semantics) (R : hi.State → lo.State → Prop) : Prop where
  /-- A step of `hi` is matched by one or more steps of `lo`. -/
  step : ∀ {x y : hi.State} {a : lo.State}, R x a → hi.Step x y → ∃ b, lo.Plus a b ∧ R y b

namespace PlusSimulation

variable {lo hi : Semantics} {R : hi.State → lo.State → Prop}

/-- One or more steps of `hi` are matched by one or more of `lo`. -/
theorem plus (sim : PlusSimulation lo hi R) {x y : hi.State} (h : hi.Plus x y) {a : lo.State}
    (ha : R x a) : ∃ b, lo.Plus a b ∧ R y b := by
  obtain ⟨v, hs, hr⟩ := h
  obtain ⟨b, hab, hb⟩ := sim.step ha hs
  clear hs ha
  induction hr generalizing b with
  | refl => exact ⟨b, hab, hb⟩
  | step hs _ ih =>
    obtain ⟨c, hbc, hc⟩ := sim.step hb hs
    exact ih c (hab.trans hbc) hc

/-- **An infinite run of `hi` is matched by one of `lo`**, from related states. -/
theorem diverges (sim : PlusSimulation lo hi R) {x : hi.State} (h : hi.Diverges x) {a : lo.State}
    (ha : R x a) : lo.Diverges a := by
  refine Semantics.Diverges.of_plus_invariant (fun b => ∃ y, hi.Diverges y ∧ R y b) ⟨x, h, ha⟩ ?_
  rintro b ⟨y, hy, hb⟩
  obtain ⟨y', hs, hy'⟩ := hy.step
  obtain ⟨b', hp, hb'⟩ := sim.step hb hs
  exact ⟨b', hp, y', hy', hb'⟩

end PlusSimulation

/-! ## Decision streams -/

namespace DecisionSemantics

variable {Decision Event : Type} {L : DecisionSemantics Decision Event}

/-- The first `n` decisions of a stream. -/
def take (ds : Nat → Decision) : Nat → List Decision
  | 0 => []
  | n + 1 => ds 0 :: take (fun i => ds (i + 1)) n

/-- The first `n` decisions of a stream, as `LinuxUserPrelude`'s runs state them
(`decisionsBefore ds n = (List.range n).map ds`). -/
theorem take_eq_map_range (ds : Nat → Decision) (n : Nat) :
    take ds n = (List.range n).map ds := by
  induction n generalizing ds with
  | zero => rfl
  | succ n ih =>
    simp only [take, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl

/-- `L` runs forever on the decisions `ds` from `x`: on no prefix of them does it reject a
decision or get stuck. -/
def Forever (L : DecisionSemantics Decision Event) (x : L.State) (ds : Nat → Decision) : Prop :=
  ∀ n, (L.run x (take ds n)).ending = .exhausted

/-- **An invariant that every next decision keeps gives a run forever**: from a state with the
invariant at position `k` of the stream, its decision `ds k` goes on to one with the invariant at
`k + 1`. -/
theorem Forever.of_invariant {ds : Nat → Decision} (Inv : Nat → L.State → Prop) {x : L.State}
    (h0 : Inv 0 x)
    (hstep : ∀ k y, Inv k y → ∃ z events, L.step y (ds k) = .next z events ∧ Inv (k + 1) z) :
    L.Forever x ds := by
  intro n
  induction n generalizing ds Inv x with
  | zero => rfl
  | succ n ih =>
    obtain ⟨z, events, hz, hinv⟩ := hstep 0 x h0
    simp only [take]
    rw [run_cons_next hz]
    exact ih (ds := fun i => ds (i + 1)) (fun k y => Inv (k + 1) y) hinv
      fun k y hy => hstep (k + 1) y hy

/-- **An invariant that every next decision keeps with no events**: every prefix of the stream
runs to the end with no events, at a state with the invariant at its position. -/
theorem run_take_quiet {ds : Nat → Decision} (Inv : Nat → L.State → Prop) {x : L.State}
    (h0 : Inv 0 x) (hstep : ∀ k y, Inv k y → ∃ z, L.step y (ds k) = .next z [] ∧ Inv (k + 1) z)
    (n : Nat) : ∃ y, L.run x (take ds n) = ⟨y, [], .exhausted⟩ ∧ Inv n y := by
  induction n generalizing ds Inv x with
  | zero => exact ⟨x, rfl, h0⟩
  | succ n ih =>
    obtain ⟨z, hz, hinv⟩ := hstep 0 x h0
    obtain ⟨y, hy, hyinv⟩ := ih (ds := fun i => ds (i + 1)) (fun k y => Inv (k + 1) y) hinv
      fun k y hy => hstep (k + 1) y hy
    refine ⟨y, ?_, hyinv⟩
    simp only [take]
    rw [run_cons_next hz, hy]
    rfl

end DecisionSemantics

/-- **A lockstep keeps runs forever**: on a stream of decisions `hi` runs forever on from `x`,
`lo` runs forever from a related `a`, with the same events on every prefix, in related states. -/
theorem Lockstep.forever {Decision Event : Type} {lo hi : DecisionSemantics Decision Event}
    {R : hi.State → lo.State → Prop} (sim : Lockstep lo hi R) {x : hi.State} {a : lo.State}
    (h : R x a) {ds : Nat → Decision} (hf : hi.Forever x ds) :
    lo.Forever a ds ∧ ∀ n,
      (lo.run a (DecisionSemantics.take ds n)).events =
          (hi.run x (DecisionSemantics.take ds n)).events ∧
        R (hi.run x (DecisionSemantics.take ds n)).state
          (lo.run a (DecisionSemantics.take ds n)).state := by
  have hrun := fun n => sim.run h (DecisionSemantics.take ds n) (by rw [hf n]; nofun)
  exact ⟨fun n => (hrun n).1.trans (hf n), fun n => (hrun n).2⟩

end X86Proofs
