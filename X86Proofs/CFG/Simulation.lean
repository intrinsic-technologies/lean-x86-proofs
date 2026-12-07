import X86Proofs.CFG.Lemma.IR
import X86Proofs.Core.Simulation

/-!
# CFG programs as levels, and their simulations block by block

A CFG program is a level of the refinement chain (a `Semantics`, `Core/Simulation.lean`), and a
simulation of it is proved one block at a time. Nothing here is about x86: the machine as a level
and the simulations of a program by it are in `CFG/Machine.lean`.

- **Programs.** A CFG program with a dialect is a level (`Program.sem`): its states carry the call
  stack, a step is `Program.step`, a block that goes on (a jump, a call, or a return into a frame),
  a return a block that returns with no frame left. `Program.exec_iff_run` and
  `Program.Exec.deterministic`.
- **Block by block.** `Simulation.of_blocks` builds a simulation of a program from one obligation
  per label (`Program.BlockSimulation`): from every state at the label, whatever its stack, related
  to `a`, `lo` matches the block's outcome (`Outcome.MatchedBy`); a stuck block asks nothing.
  `Simulation.block` gives the obligations back. With an inductive `R` (a constructor per label) one
  writes

  ```lean
  theorem simulation : Simulation lo (program.sem dialect) R post :=
    Simulation.of_blocks fun
      | .entry => entry_block
      | .header => header_block
      …
  ```
- **Call summaries.** `Summary L Entry f Done`: from any state where a callee starts on `a`, `L`
  continues to a state where it has finished with `f a` (a function summary, as in interprocedural
  analysis). An upper level's operation can stand for a whole call (a compression function), and
  its block's obligation is matched through the summary (`Summary.matchedBy`). A summary comes from
  the callee's own simulation by the segments of `L` and its execution (`Summary.of_simulation`,
  `Summary.of_cfg`).
-/

namespace X86Proofs.CFG

/-! ## Programs as levels -/

section Programs

variable {Op : Nat → Type} {Label Value Store : Type} {signature : Label → Nat} {results : Nat}
  {program : Program Op Label signature results} {dialect : Dialect Op Value Store}
  {state : CFG.State Value Store Label signature results}
  {output left right : Output Value Store results}

/-- A program with a dialect as a level: a step is a block that goes on (a jump, a call, a return
into a frame), a return a block that returns with no frame left. A stuck block does neither. -/
def Program.sem (program : Program Op Label signature results)
    (dialect : Dialect Op Value Store) : Semantics where
  State := CFG.State Value Store Label signature results
  Output := Output Value Store results
  Step state next := program.step dialect state = .next next
  Ret state output := program.step dialect state = .done output

/-- A program's execution as an execution of its level. -/
theorem Program.Exec.sem (h : program.Exec dialect state output) :
    (program.sem dialect).Exec state output := by
  induction h with
  | done h => exact .ret h
  | next h _ ih => exact .step h ih

/-- An execution of a program's level is an execution of the program. -/
theorem Program.Exec.of_sem {state : (program.sem dialect).State}
    {output : (program.sem dialect).Output} (h : (program.sem dialect).Exec state output) :
    program.Exec dialect state output := by
  induction h with
  | ret h => exact .done h
  | step h _ ih => exact .next h ih

/-- A program's execution is its execution as a level. -/
theorem Program.exec_iff_sem :
    program.Exec dialect state output ↔ (program.sem dialect).Exec state output :=
  ⟨Program.Exec.sem, Program.Exec.of_sem⟩

/-- An execution is a run that returns within some fuel. A proof that a program terminates
without getting stuck is a proof of `Exec`, and `run` with enough fuel computes the output. -/
theorem Program.exec_iff_run :
    program.Exec dialect state output ↔ ∃ fuel, program.run dialect fuel state = some output := by
  constructor
  · intro h
    induction h with
    | done h => exact ⟨1, by simp [Program.run, h]⟩
    | next h _ ih =>
        obtain ⟨fuel, hfuel⟩ := ih
        exact ⟨fuel + 1, by simp [Program.run, h, hfuel]⟩
  · rintro ⟨fuel, h⟩
    induction fuel generalizing state with
    | zero => simp [Program.run] at h
    | succ fuel ih =>
        cases hs : program.step dialect state with
        | done o =>
            simp only [Program.run, hs, Option.some.injEq] at h
            exact .done (h ▸ hs)
        | next next => exact .next hs (ih (by simpa [Program.run, hs] using h))
        | stuck => simp [Program.run, hs] at h

/-- A program returns at most one output from a state. -/
theorem Program.Exec.deterministic (hl : program.Exec dialect state left)
    (hr : program.Exec dialect state right) : left = right := by
  obtain ⟨m, hm⟩ := Program.exec_iff_run.mp hl
  obtain ⟨n, hn⟩ := Program.exec_iff_run.mp hr
  exact Program.run_deterministic hm hn

end Programs

/-! ## Simulations block by block -/

section Blocks

variable {Op : Nat → Type} {Label Value Store : Type} {signature : Label → Nat} {results : Nat}

/-- What `lo`, from `a`, must do to match a block's outcome: going on to `state` by a run to a
state related to it, a return with `output` by an execution with an output related to it. A stuck
block asks nothing: no execution of the program contains it. -/
def Outcome.MatchedBy (lo : Semantics)
    (R : CFG.State Value Store Label signature results → lo.State → Prop)
    (post : Output Value Store results → lo.Output → Prop) (a : lo.State) :
    Outcome Value Store Label signature results → Prop
  | .next state => ∃ b, lo.Reaches a b ∧ R state b
  | .done output => ∃ o, lo.Exec a o ∧ post output o
  | .stuck => True

/-- Block `label` of `program` is matched by `lo`: from every state at `label`, with any stack,
related to `a`, `lo` matches the block's outcome from `a`. -/
def Program.BlockSimulation (lo : Semantics) (program : Program Op Label signature results)
    (dialect : Dialect Op Value Store)
    (R : CFG.State Value Store Label signature results → lo.State → Prop)
    (post : Output Value Store results → lo.Output → Prop) (label : Label) : Prop :=
  ∀ (arguments : Values Value (signature label)) (store : Store)
    (stack : List (StackFrame Value Label signature results)) (a : lo.State),
    R ⟨⟨label, arguments, store⟩, stack⟩ a →
      (program.step dialect ⟨⟨label, arguments, store⟩, stack⟩).MatchedBy lo R post a

variable {lo : Semantics} {program : Program Op Label signature results}
  {dialect : Dialect Op Value Store}
  {R : CFG.State Value Store Label signature results → lo.State → Prop}
  {post : Output Value Store results → lo.Output → Prop}

namespace Outcome

/-- Going on, matched by a run of `lo`. -/
theorem MatchedBy.next {a b : lo.State} {state : CFG.State Value Store Label signature results}
    (h : lo.Reaches a b) (hR : R state b) : (Outcome.next state).MatchedBy lo R post a :=
  ⟨b, h, hR⟩

/-- A return, matched by an execution of `lo`. -/
theorem MatchedBy.done {a : lo.State} {o : lo.Output} {output : Output Value Store results}
    (h : lo.Exec a o) (hpost : post output o) :
    (Outcome.done output : Outcome Value Store Label signature results).MatchedBy lo R post a :=
  ⟨o, h, hpost⟩

/-- Steps of `lo` before a matched outcome. -/
theorem MatchedBy.reaches {a b : lo.State} {t : Outcome Value Store Label signature results}
    (h : lo.Reaches a b) (hm : t.MatchedBy lo R post b) : t.MatchedBy lo R post a := by
  cases t with
  | next state =>
    obtain ⟨c, hbc, hc⟩ := hm
    exact ⟨c, h.trans hbc, hc⟩
  | done output =>
    obtain ⟨o, he, hp⟩ := hm
    exact ⟨o, h.exec he, hp⟩
  | stuck => trivial

/-- A weaker relation and output relation. -/
theorem MatchedBy.mono {R' : CFG.State Value Store Label signature results → lo.State → Prop}
    {post' : Output Value Store results → lo.Output → Prop} {a : lo.State}
    {t : Outcome Value Store Label signature results} (hm : t.MatchedBy lo R post a)
    (hR : ∀ x b, R x b → R' x b) (hpost : ∀ o o', post o o' → post' o o') :
    t.MatchedBy lo R' post' a := by
  cases t with
  | next state =>
    obtain ⟨c, hac, hc⟩ := hm
    exact ⟨c, hac, hR _ _ hc⟩
  | done output =>
    obtain ⟨o, he, hp⟩ := hm
    exact ⟨o, he, hpost _ _ hp⟩
  | stuck => trivial

end Outcome

end Blocks

end X86Proofs.CFG

/-! The block-by-block constructions of a simulation, stated in `Simulation`'s namespace so that
`Simulation.of_blocks` and `sim.block` name them (`Core/Simulation.lean` cannot: it knows no CFG
program). -/

namespace X86Proofs.Simulation

open CFG

variable {Op : Nat → Type} {Label Value Store : Type} {signature : Label → Nat} {results : Nat}
  {lo : Semantics} {program : Program Op Label signature results}
  {dialect : Dialect Op Value Store}
  {R : CFG.State Value Store Label signature results → lo.State → Prop}
  {post : Output Value Store results → lo.Output → Prop}

/-- A simulation from its blocks: `lo` implements `program` if it matches every block. -/
theorem of_blocks (h : ∀ label, program.BlockSimulation lo dialect R post label) :
    Simulation lo (program.sem dialect) R post where
  step := by
    rintro ⟨⟨label, arguments, store⟩, stack⟩ next a ha hs
    have hm := h label arguments store stack a ha
    change program.step dialect ⟨⟨label, arguments, store⟩, stack⟩ = .next next at hs
    rw [hs] at hm
    exact hm
  ret := by
    rintro ⟨⟨label, arguments, store⟩, stack⟩ output a ha hr
    have hm := h label arguments store stack a ha
    change program.step dialect ⟨⟨label, arguments, store⟩, stack⟩ = .done output at hr
    rw [hr] at hm
    exact hm

/-- A simulation gives every block's obligation. -/
theorem block (sim : Simulation lo (program.sem dialect) R post) (label : Label) :
    program.BlockSimulation lo dialect R post label := by
  intro arguments store stack a ha
  cases hs : program.step dialect ⟨⟨label, arguments, store⟩, stack⟩ with
  | next state => exact sim.step (y := state) ha hs
  | done output => exact sim.ret (o := output) ha hs
  | stuck => trivial

end X86Proofs.Simulation

namespace X86Proofs.CFG

/-! ## Call summaries -/

/-- In level `L`, from any state with `Entry a`, the run continues to a state with
`Done (f a)`. -/
def Summary (L : Semantics) {α β : Type} (Entry : α → L.State → Prop) (f : α → β)
    (Done : β → L.State → Prop) : Prop :=
  ∀ a s, Entry a s → ∃ t, L.Reaches s t ∧ Done (f a) t

namespace Summary

variable {L : Semantics} {α β : Type} {Entry : α → L.State → Prop} {f : α → β}
  {Done : β → L.State → Prop}

/--
A call summary from the callee's refinement. For each call (argument `a`, state `s` with
`Entry a s`), some simulation of the callee's level `callee` by `L.segment` relates the callee's
entry `entry a` to `s`, and its output relation turns the callee's output `result a` into
`Done (f a)`; with the callee's execution from `entry a` with `result a`, that is the summary.
-/
theorem of_simulation {callee : Semantics} (entry : α → callee.State)
    (result : α → callee.Output) (hexec : ∀ a, callee.Exec (entry a) (result a))
    (hsim : ∀ a s, Entry a s → ∃ (R : callee.State → L.State → Prop)
      (post : callee.Output → L.State → Prop),
      Simulation L.segment callee R post ∧ R (entry a) s ∧ ∀ t, post (result a) t → Done (f a) t) :
    Summary L Entry f Done := by
  intro a s hs
  obtain ⟨R, post, sim, hentry, hdone⟩ := hsim a s hs
  obtain ⟨t, hrun, hpost⟩ := sim.exec (hexec a) hentry
  exact ⟨t, Semantics.segment_exec_iff.mp hrun, hdone t hpost⟩

/-- `Summary.of_simulation` for a callee given as a CFG program, executing from `entry a` with
`result a`. -/
theorem of_cfg {Op : Nat → Type} {Label Value Store : Type} {signature : Label → Nat}
    {results : Nat} {callee : Program Op Label signature results}
    {dialect : Dialect Op Value Store}
    (entry : α → CFG.State Value Store Label signature results)
    (result : α → Output Value Store results)
    (hexec : ∀ a, callee.Exec dialect (entry a) (result a))
    (hsim : ∀ a s, Entry a s →
      ∃ (R : CFG.State Value Store Label signature results → L.State → Prop)
        (post : Output Value Store results → L.State → Prop),
        Simulation L.segment (callee.sem dialect) R post ∧ R (entry a) s ∧
          ∀ t, post (result a) t → Done (f a) t) :
    Summary L Entry f Done :=
  of_simulation (callee := callee.sem dialect) entry result (fun a => (hexec a).sem) hsim

/--
A call inside a caller's block: the run reaches the call (`hpre`), where the callee runs on `a`
(`he`); the summary carries it to the callee's result, and the rest of the block continues from
there (`hpost`).
-/
theorem call (h : Summary L Entry f Done) {s s₁ : L.State} {a : α} (hpre : L.Reaches s s₁)
    (he : Entry a s₁) {Q : L.State → Prop} (hpost : ∀ t, Done (f a) t → ∃ u, L.Reaches t u ∧ Q u) :
    ∃ u, L.Reaches s u ∧ Q u := by
  obtain ⟨t, ht, hdone⟩ := h a s₁ he
  obtain ⟨u, hu, hq⟩ := hpost t hdone
  exact ⟨u, hpre.trans (ht.trans hu), hq⟩

/-- Consequence: a stronger entry condition, a weaker result. -/
theorem conseq {Entry' : α → L.State → Prop} {Done' : β → L.State → Prop}
    (h : Summary L Entry f Done) (hentry : ∀ a s, Entry' a s → Entry a s)
    (hdone : ∀ b t, Done b t → Done' b t) : Summary L Entry' f Done' := by
  intro a s hs
  obtain ⟨t, ht, hd⟩ := h a s (hentry a s hs)
  exact ⟨t, ht, hdone _ t hd⟩

/-- A call inside a caller's block: if `L` is at the callee's entry on `a` and matches the
outcome `t` from every state where the callee has finished with `f a`, it matches `t`. -/
theorem matchedBy {Label Value Store : Type} {signature : Label → Nat}
    {results : Nat} {R : CFG.State Value Store Label signature results → L.State → Prop}
    {post : Output Value Store results → L.Output → Prop} (h : Summary L Entry f Done) {a : α}
    {s : L.State} (he : Entry a s) {t : Outcome Value Store Label signature results}
    (hrest : ∀ u, Done (f a) u → t.MatchedBy L R post u) : t.MatchedBy L R post s :=
  let ⟨u, hu, hd⟩ := h a s he
  Outcome.MatchedBy.reaches hu (hrest u hd)

end Summary

end X86Proofs.CFG
