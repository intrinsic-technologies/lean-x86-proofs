import X86Proofs.CFG.Simulation

/-!
# Instruction steps: a CFG program stepped inside its blocks

`Program.step` runs a whole block. A machine whose tasks interleave between instructions needs the
program stepped one instruction at a time: a
state then is a position inside a block. This module adds that step to the CFG IR without changing
programs or dialects, and shows that it runs a block exactly as `Program.step` does.

- **Positions.** A `Cursor` is the values in scope, the rest of a block's body and the store.
  `Block.advance` runs the next operations of a body to a cursor (`Cursor.advance`), and
  `Cursor.finish` runs all that is left to the block's transfer. A `Point` is a cursor with its
  block's label and the number of the block's instructions already run; `Program.enter` is the
  point at a block's entry. A `PointState` is a point and the call stack.
- **Operations in a row.** `Ops Op n m` is a part of a body: operations taking `n` values in scope
  to `m`, such as one instruction's. `Ops.append` puts them in front of a body, `Ops.eval` runs
  them, and advancing over them is running them (`Block.advance_append`). `Block.opCount` is the
  number of operations of a body.
- **Instructions.** A program does not say where its instructions end: `counts label` lists, for
  the block at `label`, how many operations each of its instructions has, in order. The block's
  last instruction also runs what is left of the body, its terminator included, whatever its
  count. A block with no counts, or one, is a single step.
- **The step.** `Program.instrStep` runs one instruction from a point: inside the block it
  advances the cursor; the block's last instruction applies the block's transfer to the stack as
  `Program.step` does and enters the block it goes to. `Program.instrSem` is the level.
- **The same runs.** `Program.instrSem_simulates`: the instruction level implements the block
  level, each block step by its instructions' steps in order. `Program.sem_simulates_instr`: and
  the block level implements the instruction level, a step inside a block by no step, a block's
  last by the block's (`Program.Inside`). So the two levels have the same executions from a
  block's entry, whatever the counts: wrong counts cost a later proof against a machine, never
  soundness.
-/

namespace X86Proofs.CFG

/-- A position inside a block's body: the values in scope, the operations left with the
terminator, and the store. -/
structure Cursor (Op : Nat → Type) (Value Store Label : Type) (signature : Label → Nat)
    (results : Nat) where
  {size : Nat}
  scope : Values Value size
  body : Block Op Label signature results size
  store : Store

/-- A point of a run inside a block: the block's label, how many of its instructions have run, and
the position in its body. -/
structure Point (Op : Nat → Type) (Value Store Label : Type) (signature : Label → Nat)
    (results : Nat) where
  label : Label
  index : Nat
  cursor : Cursor Op Value Store Label signature results

/-- A point of a run, with the frames of the calls it is inside, innermost first. -/
structure PointState (Op : Nat → Type) (Value Store Label : Type) (signature : Label → Nat)
    (results : Nat) where
  point : Point Op Value Store Label signature results
  stack : List (StackFrame Value Label signature results) := []

/-- Where an instruction step goes: on to the next point, done with the program's output (a
return with no frame left), or stuck. -/
inductive PointOutcome (Op : Nat → Type) (Value Store Label : Type) (signature : Label → Nat)
    (results : Nat) where
  | next (state : PointState Op Value Store Label signature results)
  | done (output : Output Value Store results)
  | stuck

/-- Operations in a row, taking `n` values in scope to `m`: a part of a block's body, without its
end. -/
inductive Ops (Op : Nat → Type) : Nat → Nat → Type where
  /-- No operation. -/
  | nil {n : Nat} : Ops Op n n
  /-- Apply `op` to values `operands`, binding the result as value `n`, then the operations
  `next`. -/
  | letOp {n m arity : Nat} (op : Op arity) (operands : Vector (Fin n) arity)
      (next : Ops Op (n + 1) m) : Ops Op n m

section Semantics

variable {Op : Nat → Type} {Label Value Store : Type} {signature : Label → Nat} {results : Nat}

/-- How many operations there are. -/
def Ops.length {n m : Nat} : Ops Op n m → Nat
  | .nil => 0
  | .letOp _ _ next => next.length + 1

/-- The operations in front of a body. -/
def Ops.append {n m : Nat} :
    Ops Op n m → Block Op Label signature results m → Block Op Label signature results n
  | .nil, body => body
  | .letOp op operands next, body => .letOp op operands (next.append body)

/-- Run the operations from the values in scope and the store: the values and the store after
them, or `none` if one of them is stuck. -/
def Ops.eval (dialect : Dialect Op Value Store) {n m : Nat} :
    Ops Op n m → Values Value n → Store → Option (Values Value m × Store)
  | .nil, scope, store => some (scope, store)
  | .letOp op operands next, scope, store =>
      match dialect.eval op (scope.select operands) store with
      | some (value, store') => next.eval dialect (scope.push value) store'
      | none => none

/-- How many operations a body has before its terminator. -/
def Block.opCount {n : Nat} : Block Op Label signature results n → Nat
  | .letOp _ _ next => next.opCount + 1
  | .terminate _ => 0

/-- Run the next `count` operations of a body, or those before its terminator if they are fewer:
the position after them, or `none` if one of them is stuck. -/
def Block.advance (dialect : Dialect Op Value Store) {n : Nat} :
    Nat → Block Op Label signature results n → Values Value n → Store →
      Option (Cursor Op Value Store Label signature results)
  | 0, body, scope, store => some ⟨scope, body, store⟩
  | _ + 1, .terminate terminator, scope, store => some ⟨scope, .terminate terminator, store⟩
  | count + 1, .letOp op operands next, scope, store =>
      match dialect.eval op (scope.select operands) store with
      | some (value, store') => next.advance dialect count (scope.push value) store'
      | none => none

/-- Run the next `count` operations from a position. -/
def Cursor.advance (dialect : Dialect Op Value Store)
    (cursor : Cursor Op Value Store Label signature results) (count : Nat) :
    Option (Cursor Op Value Store Label signature results) :=
  cursor.body.advance dialect count cursor.scope cursor.store

/-- Run all that is left of the body from a position: where the block goes. -/
def Cursor.finish (dialect : Dialect Op Value Store)
    (cursor : Cursor Op Value Store Label signature results) :
    Transfer Value Store Label signature results :=
  cursor.body.eval dialect cursor.scope cursor.store

/-- The point at the entry of the block at `location`: none of its instructions run, its arguments
in scope, its whole body left. -/
def Program.enter (program : Program Op Label signature results)
    (location : Location Value Store Label signature) :
    Point Op Value Store Label signature results :=
  ⟨location.label, 0, ⟨location.arguments, program.blocks location.label, location.store⟩⟩

/-- The point state at the entry of a state's block, with its stack. -/
def Program.enterState (program : Program Op Label signature results)
    (state : State Value Store Label signature results) :
    PointState Op Value Store Label signature results :=
  ⟨program.enter state.location, state.stack⟩

/-- One instruction from a point. `counts label` lists how many operations each instruction of the
block at `label` has. Before the block's last instruction, the step runs the instruction's
operations and stays in the block. The last instruction (also the only step of a block with no
counts) runs what is left of the body and applies the block's transfer to the stack, as
`Program.step` does, entering the block it goes to. -/
def Program.instrStep (program : Program Op Label signature results) (counts : Label → List Nat)
    (dialect : Dialect Op Value Store) (state : PointState Op Value Store Label signature results) :
    PointOutcome Op Value Store Label signature results :=
  if state.point.index + 1 < (counts state.point.label).length then
    match state.point.cursor.advance dialect ((counts state.point.label).getD state.point.index 0)
    with
    | some cursor => .next ⟨⟨state.point.label, state.point.index + 1, cursor⟩, state.stack⟩
    | none => .stuck
  else
    match (state.point.cursor.finish dialect).next dialect state.stack with
    | .next next => .next (program.enterState next)
    | .done output => .done output
    | .stuck => .stuck

/-- A program stepped by instructions, as a level: a step is an instruction that goes on, a return
an instruction that returns with no frame left. -/
def Program.instrSem (program : Program Op Label signature results) (counts : Label → List Nat)
    (dialect : Dialect Op Value Store) : Semantics where
  State := PointState Op Value Store Label signature results
  Output := Output Value Store results
  Step state next := program.instrStep counts dialect state = .next next
  Ret state output := program.instrStep counts dialect state = .done output

/-- A point state is inside the block of a state: it has the state's stack, and what is left of its
body goes where the state's block goes. -/
def Program.Inside (program : Program Op Label signature results)
    (dialect : Dialect Op Value Store) (point : PointState Op Value Store Label signature results)
    (state : State Value Store Label signature results) : Prop :=
  point.stack = state.stack ∧
    point.point.cursor.finish dialect = program.runBlock dialect state.location

end Semantics

section Lemmas

variable {Op : Nat → Type} {Label Value Store : Type} {signature : Label → Nat} {results : Nat}
  {program : Program Op Label signature results} {counts : Label → List Nat}
  {dialect : Dialect Op Value Store}

/-! ## Advancing -/

@[simp] theorem Block.advance_zero {n : Nat} (body : Block Op Label signature results n)
    (scope : Values Value n) (store : Store) :
    body.advance dialect 0 scope store = some ⟨scope, body, store⟩ := by
  cases body <;> rfl

/-- At the terminator there is nothing to advance over. -/
@[simp] theorem Block.advance_terminate {n : Nat} (count : Nat)
    (terminator : Terminator Label signature results n) (scope : Values Value n) (store : Store) :
    (Block.terminate (Op := Op) terminator).advance dialect count scope store =
      some ⟨scope, .terminate terminator, store⟩ := by
  cases count <;> rfl

/-- Advancing over an operation: its value joins the scope, or the advance is stuck. -/
theorem Block.advance_letOp {n arity : Nat} (count : Nat) (op : Op arity)
    (operands : Vector (Fin n) arity) (next : Block Op Label signature results (n + 1))
    (scope : Values Value n) (store : Store) :
    (Block.letOp op operands next).advance dialect (count + 1) scope store =
      match dialect.eval op (scope.select operands) store with
      | some (value, store') => next.advance dialect count (scope.push value) store'
      | none => none :=
  rfl

/-- A body's run is the run of what is left after any number of its operations, and stuck if one
of them is. -/
theorem Block.eval_advance (count : Nat) {n : Nat} (body : Block Op Label signature results n)
    (scope : Values Value n) (store : Store) :
    body.eval dialect scope store =
      match body.advance dialect count scope store with
      | some cursor => cursor.finish dialect
      | none => .stuck := by
  induction count generalizing n store with
  | zero => rw [Block.advance_zero]; rfl
  | succ count ih =>
    cases body with
    | terminate terminator => rw [Block.advance_terminate]; rfl
    | letOp op operands next =>
      rw [Block.advance_letOp]
      cases h : dialect.eval op (scope.select operands) store with
      | none => simp only [Block.eval, h]
      | some result =>
        obtain ⟨value, store'⟩ := result
        simp only [Block.eval, h]
        exact ih next (scope.push value) store'

/-- Advancing over operations in front of a body is running them: the position is at the body, with
their values and store. -/
theorem Block.advance_append {n m : Nat} (ops : Ops Op n m)
    (body : Block Op Label signature results m) (scope : Values Value n) (store : Store) :
    (ops.append body).advance dialect ops.length scope store =
      match ops.eval dialect scope store with
      | some (scope', store') => some ⟨scope', body, store'⟩
      | none => none := by
  induction ops generalizing store with
  | nil => simp only [Ops.append, Ops.length, Block.advance_zero, Ops.eval]
  | letOp op operands next ih =>
    simp only [Ops.append, Ops.length, Block.advance_letOp, Ops.eval]
    cases h : dialect.eval op (scope.select operands) store with
    | none => rfl
    | some result =>
      obtain ⟨value, store'⟩ := result
      exact ih body (scope.push value) store'

/-- A body behind operations runs as the operations, then the body. -/
theorem Block.eval_append {n m : Nat} (ops : Ops Op n m)
    (body : Block Op Label signature results m) (scope : Values Value n) (store : Store) :
    (ops.append body).eval dialect scope store =
      match ops.eval dialect scope store with
      | some (scope', store') => body.eval dialect scope' store'
      | none => .stuck := by
  induction ops generalizing store with
  | nil => simp only [Ops.append, Ops.eval]
  | letOp op operands next ih =>
    simp only [Ops.append, Block.eval, Ops.eval]
    cases h : dialect.eval op (scope.select operands) store with
    | none => rfl
    | some result =>
      obtain ⟨value, store'⟩ := result
      exact ih body (scope.push value) store'

/-- A position's block goes where the position after some of its operations does, and is stuck if
one of them is. -/
theorem Cursor.finish_advance (cursor : Cursor Op Value Store Label signature results)
    (count : Nat) :
    cursor.finish dialect =
      match cursor.advance dialect count with
      | some cursor' => cursor'.finish dialect
      | none => .stuck :=
  Block.eval_advance count cursor.body cursor.scope cursor.store

/-- The position after some operations goes where the position before them does. -/
theorem Cursor.finish_of_advance {cursor cursor' : Cursor Op Value Store Label signature results}
    {count : Nat} (h : cursor.advance dialect count = some cursor') :
    cursor'.finish dialect = cursor.finish dialect := by
  have hfinish := cursor.finish_advance (dialect := dialect) count
  rw [h] at hfinish
  exact hfinish.symm

/-- A position one of whose next operations is stuck is in a stuck block. -/
theorem Cursor.finish_of_advance_none {cursor : Cursor Op Value Store Label signature results}
    {count : Nat} (h : cursor.advance dialect count = none) :
    cursor.finish dialect = .stuck := by
  have hfinish := cursor.finish_advance (dialect := dialect) count
  rw [h] at hfinish
  exact hfinish

/-! ## The step -/

variable {state : PointState Op Value Store Label signature results}

/-- An instruction before its block's last: its operations, and the next point of the block. -/
theorem Program.instrStep_inside
    (h : state.point.index + 1 < (counts state.point.label).length) :
    program.instrStep counts dialect state =
      match state.point.cursor.advance dialect
        ((counts state.point.label).getD state.point.index 0) with
      | some cursor => .next ⟨⟨state.point.label, state.point.index + 1, cursor⟩, state.stack⟩
      | none => .stuck := by
  simp only [Program.instrStep, h, ↓reduceIte]

/-- A block's last instruction: the block's transfer from the position, applied to the stack. -/
theorem Program.instrStep_last
    (h : ¬ state.point.index + 1 < (counts state.point.label).length) :
    program.instrStep counts dialect state =
      match (state.point.cursor.finish dialect).next dialect state.stack with
      | .next next => .next (program.enterState next)
      | .done output => .done output
      | .stuck => .stuck := by
  simp only [Program.instrStep, h, ↓reduceIte]

/-- An instruction before its block's last goes on, in the block, or is stuck: it never returns the
program's output. -/
theorem Program.instrStep_inside_cases
    (h : state.point.index + 1 < (counts state.point.label).length) :
    (∃ cursor, state.point.cursor.advance dialect
          ((counts state.point.label).getD state.point.index 0) = some cursor ∧
        program.instrStep counts dialect state =
          .next ⟨⟨state.point.label, state.point.index + 1, cursor⟩, state.stack⟩) ∨
      (state.point.cursor.finish dialect = .stuck ∧
        program.instrStep counts dialect state = .stuck) := by
  rw [Program.instrStep_inside h]
  cases hadvance : state.point.cursor.advance dialect
      ((counts state.point.label).getD state.point.index 0) with
  | none => exact .inr ⟨Cursor.finish_of_advance_none hadvance, rfl⟩
  | some cursor => exact .inl ⟨cursor, rfl, rfl⟩

/-- A state's block entry is inside its block. -/
theorem Program.inside_enterState (state : State Value Store Label signature results) :
    program.Inside dialect (program.enterState state) state :=
  ⟨rfl, rfl⟩

/-! ## The same runs as the block level -/

/-- From a point, the instructions left in its block run to what the block's transfer from that
point gives: the entry of the next state's block, or the program's output. -/
theorem Program.instr_block
    {outcome : Outcome Value Store Label signature results}
    (h : (state.point.cursor.finish dialect).next dialect state.stack = outcome) :
    (∀ next, outcome = .next next →
        (program.instrSem counts dialect).Reaches state (program.enterState next)) ∧
      (∀ output, outcome = .done output →
        (program.instrSem counts dialect).Exec state output) := by
  generalize hm : (counts state.point.label).length - state.point.index = m
  induction m generalizing state with
  | zero =>
    have hlast : ¬ state.point.index + 1 < (counts state.point.label).length := by omega
    have hstep := Program.instrStep_last (program := program) (dialect := dialect) hlast
    rw [h] at hstep
    refine ⟨?_, ?_⟩
    · rintro next rfl
      exact .single hstep
    · rintro output rfl
      exact .ret hstep
  | succ m ih =>
    by_cases hlt : state.point.index + 1 < (counts state.point.label).length
    · rcases Program.instrStep_inside_cases (program := program) (dialect := dialect) hlt with
        ⟨cursor, hadvance, hstep⟩ | ⟨hstuck, -⟩
      · have hfinish := congrArg (Transfer.next dialect state.stack)
          (Cursor.finish_of_advance hadvance)
        have hrest := ih
          (state := ⟨⟨state.point.label, state.point.index + 1, cursor⟩, state.stack⟩)
          (hfinish.trans h)
          (by show (counts state.point.label).length - (state.point.index + 1) = m; omega)
        exact ⟨fun next hnext => .step hstep (hrest.1 next hnext),
          fun output hdone => .step hstep (hrest.2 output hdone)⟩
      · rw [hstuck] at h
        obtain rfl : outcome = .stuck := h.symm
        exact ⟨fun _ hnext => (nomatch hnext), fun _ hdone => (nomatch hdone)⟩
    · have hstep := Program.instrStep_last (program := program) (dialect := dialect) hlt
      rw [h] at hstep
      refine ⟨?_, ?_⟩
      · rintro next rfl
        exact .single hstep
      · rintro output rfl
        exact .ret hstep

/-- The instruction level implements the block level: from a block's entry, a block step is its
instructions' steps in order, to the entry of the block it goes to, and a block that returns the
program's output is its instructions' execution with that output. -/
theorem Program.instrSem_simulates (program : Program Op Label signature results)
    (counts : Label → List Nat) (dialect : Dialect Op Value Store) :
    Simulation (program.instrSem counts dialect) (program.sem dialect)
      (fun state point => point = program.enterState state) Eq where
  step := by
    rintro x y a rfl hstep
    exact ⟨program.enterState y,
      (Program.instr_block (state := program.enterState x) hstep).1 y rfl, rfl⟩
  ret := by
    rintro x output a rfl hret
    exact ⟨output,
      (Program.instr_block (state := program.enterState x) hret).2 output rfl, rfl⟩

/-- A block's step from a state a point is inside, at the block's last instruction: the transfer
from the point, applied to the point's stack. -/
theorem Program.Inside.step {point : PointState Op Value Store Label signature results}
    {state : State Value Store Label signature results}
    (h : program.Inside dialect point state) :
    program.step dialect state = (point.point.cursor.finish dialect).next dialect point.stack := by
  rw [Program.step, h.1, h.2]

/-- The block level implements the instruction level: an instruction before its block's last is
matched by no block step, the point staying inside the block (`Program.Inside`), and a block's
last instruction by the block's step. So an execution by instructions from a block's entry is an
execution by blocks, with the same output. -/
theorem Program.sem_simulates_instr (program : Program Op Label signature results)
    (counts : Label → List Nat) (dialect : Dialect Op Value Store) :
    Simulation (program.sem dialect) (program.instrSem counts dialect)
      (fun point state => program.Inside dialect point state) Eq where
  step := by
    intro x y a hinside hstep
    replace hstep : program.instrStep counts dialect x = .next y := hstep
    by_cases hlt : x.point.index + 1 < (counts x.point.label).length
    · rcases Program.instrStep_inside_cases (program := program) (dialect := dialect) hlt with
        ⟨cursor, hadvance, hnext⟩ | ⟨-, hstuck⟩
      · obtain rfl := PointOutcome.next.inj (hnext.symm.trans hstep)
        exact ⟨a, .refl a, hinside.1, (Cursor.finish_of_advance hadvance).trans hinside.2⟩
      · exact nomatch hstuck.symm.trans hstep
    · rw [Program.instrStep_last hlt, ← hinside.step] at hstep
      cases hout : program.step dialect a with
      | next next =>
        rw [hout] at hstep
        obtain rfl := PointOutcome.next.inj hstep
        exact ⟨next, .single hout, program.inside_enterState next⟩
      | done output => rw [hout] at hstep; exact nomatch hstep
      | stuck => rw [hout] at hstep; exact nomatch hstep
  ret := by
    intro x output a hinside hret
    replace hret : program.instrStep counts dialect x = .done output := hret
    by_cases hlt : x.point.index + 1 < (counts x.point.label).length
    · rcases Program.instrStep_inside_cases (program := program) (dialect := dialect) hlt with
        ⟨cursor, -, hnext⟩ | ⟨-, hstuck⟩
      · exact nomatch hnext.symm.trans hret
      · exact nomatch hstuck.symm.trans hret
    · rw [Program.instrStep_last hlt, ← hinside.step] at hret
      cases hout : program.step dialect a with
      | next next => rw [hout] at hret; exact nomatch hret
      | done result =>
        rw [hout] at hret
        obtain rfl := PointOutcome.done.inj hret
        exact ⟨result, .ret hout, rfl⟩
      | stuck => rw [hout] at hret; exact nomatch hret

end Lemmas

end X86Proofs.CFG
