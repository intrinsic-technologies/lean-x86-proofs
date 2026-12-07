/-!
# Simulations: refinement between levels

Each level of the refinement chain (the machine at a return
boundary, the lifted IR, a user IR, …) is a `Semantics`, a transition system with returns
(CompCert's `Smallstep.semantics`): a type of states, a type of outputs, a relation "continues to"
(`Step`) and a relation "returns with" (`Ret`). Refinements are stated against this interface only,
so a new level plugs in by being a `Semantics`. Nothing here is about CFGs or x86: CFG programs are
levels by `Program.sem` (`CFG/Simulation.lean`), the machine by `machine` (`CFG/Machine.lean`).

- **Levels.** `Star r` is the reflexive-transitive closure of `r` (CompCert's `star`);
  `Semantics.Reaches` is zero or more steps; `Semantics.Exec s o` is finitely many steps and then a
  return with `o` (inductive, so a proof of it is a finite run; `Semantics.exec_iff`).
  `Semantics.segment` has the same steps, and every state counts as a return of itself: a callee
  that runs inside its caller returns by continuing in the caller's level
  (`Semantics.segment_exec_iff`).
- **Simulations.** `Simulation lo hi R post` is a forward simulation with star steps: a step of `hi`
  from a state related to `a` is matched by zero or more steps of `lo` from `a` to a related state
  (`Simulation.step`, CompCert's `fsim_simulation`), and a return of `hi` by an execution of `lo`
  whose output is related by `post` (`Simulation.ret`, CompCert's `fsim_match_final_states`).
  `Simulation.exec` lifts every finite execution of `hi` to one of `lo` (by induction on the `hi`
  execution: no measure on `lo`), and `Simulation.trans` composes `lo ⊑ mid` and `mid ⊑ hi`. That is
  the pass interface: a new level is a new `Semantics` with one simulation against the level below.
-/

namespace X86Proofs

/-! ## Levels -/

/-- A level of semantics: states, outputs, a step that continues and a step that returns. -/
structure Semantics where
  /-- The states of a run. -/
  State : Type
  /-- What a run returns. -/
  Output : Type
  /-- `Step s t`: the run continues from `s` to `t`. -/
  Step : State → State → Prop
  /-- `Ret s o`: the run returns from `s` with `o`. -/
  Ret : State → Output → Prop

/-- Zero or more `r` steps: the reflexive-transitive closure of `r`. -/
inductive Star {α : Type} (r : α → α → Prop) : α → α → Prop where
  | refl (a : α) : Star r a a
  | step {a b c : α} : r a b → Star r b c → Star r a c

namespace Semantics

/-- Zero or more steps. -/
abbrev Reaches (L : Semantics) : L.State → L.State → Prop := Star L.Step

/-- From `s`, finitely many steps and then a return with `o`. -/
inductive Exec (L : Semantics) : L.State → L.Output → Prop where
  | ret {s : L.State} {o : L.Output} : L.Ret s o → Exec L s o
  | step {s t : L.State} {o : L.Output} : L.Step s t → Exec L t o → Exec L s o

variable {L : Semantics} {s t u : L.State} {o : L.Output}

theorem Reaches.single (h : L.Step s t) : L.Reaches s t := .step h (.refl t)

theorem Reaches.trans (h₁ : L.Reaches s t) (h₂ : L.Reaches t u) : L.Reaches s u := by
  induction h₁ with
  | refl => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

/-- One more step at the end. -/
theorem Reaches.tail (h : L.Reaches s t) (hs : L.Step t u) : L.Reaches s u :=
  h.trans (.single hs)

/-- Steps, then an execution: an execution. -/
theorem Reaches.exec (h : L.Reaches s t) (he : L.Exec t o) : L.Exec s o := by
  induction h with
  | refl => exact he
  | step hs _ ih => exact .step hs (ih he)

/-- An execution is some steps, then a return. -/
theorem exec_iff : L.Exec s o ↔ ∃ t, L.Reaches s t ∧ L.Ret t o := by
  constructor
  · intro h
    induction h with
    | ret hr => exact ⟨_, .refl _, hr⟩
    | step hs _ ih =>
      obtain ⟨t, hr, hret⟩ := ih
      exact ⟨t, .step hs hr, hret⟩
  · rintro ⟨t, hr, hret⟩
    exact hr.exec (.ret hret)

/-- `L`'s segments: the same states and steps, where a run may stop at any state, which is then
its output. A callee run inside its caller's level `L` is an execution of `L.segment`. -/
abbrev segment (L : Semantics) : Semantics where
  State := L.State
  Output := L.State
  Step := L.Step
  Ret := Eq

/-- An execution of `L.segment` with output `t` is a run of `L` to `t`. -/
theorem segment_exec_iff {s t : L.State} : L.segment.Exec s t ↔ L.Reaches s t := by
  rw [exec_iff (L := L.segment)]
  constructor
  · rintro ⟨u, hr, rfl⟩
    exact hr
  · intro h
    exact ⟨t, h, rfl⟩

end Semantics

/-! ## Simulations -/

/-- `lo` implements `hi` through the state relation `R` and the output relation `post`: a forward
simulation with star steps. -/
structure Simulation (lo hi : Semantics) (R : hi.State → lo.State → Prop)
    (post : hi.Output → lo.Output → Prop) : Prop where
  /-- A step of `hi` is matched by zero or more steps of `lo`. -/
  step : ∀ {x y : hi.State} {a : lo.State}, R x a → hi.Step x y → ∃ b, lo.Reaches a b ∧ R y b
  /-- A return of `hi` is matched by an execution of `lo` with a related output. -/
  ret : ∀ {x : hi.State} {o : hi.Output} {a : lo.State}, R x a → hi.Ret x o →
    ∃ o', lo.Exec a o' ∧ post o o'

namespace Simulation

variable {lo mid hi : Semantics} {R : hi.State → lo.State → Prop}
  {post : hi.Output → lo.Output → Prop}

/-- Steps of `hi` are matched by steps of `lo`. -/
theorem reaches (sim : Simulation lo hi R post) {x y : hi.State} (h : hi.Reaches x y)
    {a : lo.State} (ha : R x a) : ∃ b, lo.Reaches a b ∧ R y b := by
  induction h generalizing a with
  | refl => exact ⟨a, .refl a, ha⟩
  | step hs _ ih =>
    obtain ⟨b, hab, hb⟩ := sim.step ha hs
    obtain ⟨c, hbc, hc⟩ := ih hb
    exact ⟨c, hab.trans hbc, hc⟩

/-- A finite execution of `hi` is matched by a finite execution of `lo` with a related
output. -/
theorem exec (sim : Simulation lo hi R post) {x : hi.State} {o : hi.Output} (h : hi.Exec x o)
    {a : lo.State} (ha : R x a) : ∃ o', lo.Exec a o' ∧ post o o' := by
  induction h generalizing a with
  | ret hr => exact sim.ret ha hr
  | step hs _ ih =>
    obtain ⟨b, hab, hb⟩ := sim.step ha hs
    obtain ⟨o', he, hpost⟩ := ih hb
    exact ⟨o', hab.exec he, hpost⟩

/-- Every level implements itself. -/
theorem refl (L : Semantics) : Simulation L L Eq Eq where
  step := by
    rintro x y a rfl hs
    exact ⟨y, .single hs, rfl⟩
  ret := by
    rintro x o a rfl hr
    exact ⟨o, .ret hr, rfl⟩

/-- Composition: `lo ⊑ mid` and `mid ⊑ hi` give `lo ⊑ hi`, through the composed relations. -/
theorem trans {R₁ : mid.State → lo.State → Prop} {post₁ : mid.Output → lo.Output → Prop}
    {R₂ : hi.State → mid.State → Prop} {post₂ : hi.Output → mid.Output → Prop}
    (sim₁ : Simulation lo mid R₁ post₁) (sim₂ : Simulation mid hi R₂ post₂) :
    Simulation lo hi (fun x a => ∃ m, R₂ x m ∧ R₁ m a)
      (fun o o'' => ∃ o', post₂ o o' ∧ post₁ o' o'') where
  step := by
    rintro x y a ⟨m, hm, ha⟩ hs
    obtain ⟨m', hmm, hm'⟩ := sim₂.step hm hs
    obtain ⟨b, hab, hb⟩ := sim₁.reaches hmm ha
    exact ⟨b, hab, m', hm', hb⟩
  ret := by
    rintro x o a ⟨m, hm, ha⟩ hr
    obtain ⟨o', he, hpost₂⟩ := sim₂.ret hm hr
    obtain ⟨o'', he', hpost₁⟩ := sim₁.exec he ha
    exact ⟨o'', he', o', hpost₂, hpost₁⟩

/-- Weaken the output relation. -/
theorem mono {post' : hi.Output → lo.Output → Prop} (sim : Simulation lo hi R post)
    (hpost : ∀ o o', post o o' → post' o o') : Simulation lo hi R post' where
  step := sim.step
  ret := fun ha hr =>
    let ⟨o', he, hp⟩ := sim.ret ha hr
    ⟨o', he, hpost _ _ hp⟩

end Simulation

end X86Proofs
