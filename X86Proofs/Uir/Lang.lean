import X86Proofs.CFG.Lemma.IR
import X86Proofs.Uir.Expr
import X86Proofs.Uir.Mem

/-!
# UIR: the language and its interpreter

The fixed upper level of a refinement proof, at the level of the source
program: values, objects and references, functions that take and return values. It has no
registers, flags, stack, addresses or calling convention; those are the layout's.

* **Operations** (`Op`): a pure expression of the operands (`Uir/Expr.lean`), the four that
  touch the memory (`Uir/Mem.lean`): `load` and `store` through a reference, `alloc`, `free`; and
  a function given by its specification (`Spec`, `Op.spec`): a Lean function of the operands and
  the memory, with no body in the program.
* **Calls by specification.** A function outside the program (a library's `memcpy`, a callee
  proved on its own) is a label whose block is the one operation `Op.spec f` on its arguments,
  returning its value: `call` passes it values and references to any of the caller's objects, as
  to any function. `Spec.ofBody` gives a specification by a block of UIR operations (a callee's own
  UIR block).
* **Control**: the CFG IR's (`CFG.Program`): blocks with arguments, `br`, `condBr`, `call`, `ret`.
  A **function** is an entry label: its block's arguments are the parameters, a `call` passes
  values to it and names the block that receives its result, a `ret` returns one value
  (`Program`: `results = 1`; several values are a tuple, none the unit).
* **The dialect** (`dialect`) makes a UIR program a `CFG.Program` with `CFG.Program.run` and
  `CFG.Program.Exec`, the ones `Layout.BlockSimulation` is stated with. There a trap and stuck are
  both stuck (`none`): an `Exec` is a run that returns, so it neither traps nor is stuck.
* **The interpreter** (`run`) tells them apart: it returns, traps (`Outcome.trapped`), is stuck, or
  runs out of fuel. `run_returned`: what it returns, `CFG.Program.Exec` returns.

Everything is structural recursion and computable: a program runs (`#eval`, `#guard`), and a
block of a literal program evaluates by `rfl`.
-/

namespace X86Proofs.Uir

open X86Proofs.CFG

/-- A function given by its specification: what it does, a Lean function of its `n` arguments and
the memory (its value and the memory after, a trap, or stuck), and its type for the checker
(`Uir/Check.lean`: the result's type from the arguments', `none` where they do not fit). A program
calls it by the operation `Op.spec` (usually the one operation of the block of a label of its own,
which a `call` calls). Its references reach the caller's objects: it may read and write any place
they are to, and allocate. -/
structure Spec (n : Nat) where
  /-- Its name, for messages. -/
  name : String
  /-- What it does. -/
  run : Values Val n → Mem → Res (Val × Mem)
  /-- Its type: the result's, from the arguments'. -/
  check : Vector Ty n → Option Ty := fun _ => none

/-- A block's operations. -/
inductive Op : Nat → Type where
  /-- The expression's value, its environment the operands (`var i` is operand `i`). -/
  | pure {n : Nat} (e : Expr) : Op n
  /-- The value of the place the operand, a reference, is to. -/
  | load : Op 1
  /-- The place the first operand is to holds the second; the value is the unit. -/
  | store : Op 2
  /-- A new object holding the operand: the reference to it. -/
  | alloc : Op 1
  /-- The object the operand is to is freed; the value is the unit. -/
  | free : Op 1
  /-- The function `f`, given by its specification, on the operands: its value, and the memory
  after it. -/
  | spec {n : Nat} (f : Spec n) : Op n

/-- What an operation does: its value and the memory after it, a trap, or stuck. -/
def Op.exec : {n : Nat} → Op n → Values Val n → Mem → Res (Val × Mem)
  | _, .pure e, args, m => (e.eval args.toList).bind fun v => .ok (v, m)
  | _, .load, args, m =>
      match args[0] with
      | .ref r => (m.read r).bind fun v => .ok (v, m)
      | _ => .stuck
  | _, .store, args, m =>
      match args[0] with
      | .ref r => (m.write r args[1]).bind fun m' => .ok (.unit, m')
      | _ => .stuck
  | _, .alloc, args, m => .ok (.ref (m.alloc args[0]).1, (m.alloc args[0]).2)
  | _, .free, args, m =>
      match args[0] with
      | .ref r => (m.free r).bind fun m' => .ok (.unit, m')
      | _ => .stuck
  | _, .spec f, args, m => f.run args m

/-- The dialect: an operation that traps or is stuck has no value; a word is true if it is not
0. -/
def dialect : Dialect Op Val Mem where
  eval op args m := (op.exec args m).toOption
  truth := Val.truth

/-- A UIR program: every function returns one value. -/
abbrev Program (Label : Type) (signature : Label → Nat) := CFG.Program Op Label signature 1

/-! ### The interpreter -/

section Run

variable {Label : Type} {signature : Label → Nat} {results : Nat}

/-- Where a block goes, a trap, or stuck. -/
def blockExec {n : Nat} : Block Op Label signature results n → Values Val n → Mem →
    Res (Transfer Val Mem Label signature results)
  | .letOp op operands next, scope, m =>
      (op.exec (scope.select operands) m).bind fun r => blockExec next (scope.push r.1) r.2
  | .terminate terminator, scope, m => .ok (terminator.eval dialect scope m)

/-- The specification of a function given by a block of UIR operations (`body`, of a program with
any labels: a callee's own UIR block): its operations on the arguments, its return's value and
memory; a jump or a call is stuck, and so is a block that does not return its own value. -/
def Spec.ofBody {n : Nat} (name : String) (body : Block Op Label signature 1 n)
    (check : Vector Ty n → Option Ty := fun _ => none) : Spec n where
  name := name
  run args m := (blockExec body args m).bind fun
    | .returned o => .ok (o.values[0], o.store)
    | _ => .stuck
  check := check

/-- How a run ends. -/
inductive Outcome (results : Nat) where
  /-- The outermost function returned. -/
  | returned (output : Output Val Mem results)
  | trapped (t : Trap)
  | stuck
  /-- Still running when the fuel ran out. -/
  | timeout

/-- The value a function returned. -/
def Outcome.value? : Outcome 1 → Option Val
  | .returned output => some output.values[0]
  | _ => none

/-- The memory when the outermost function returned. -/
def Outcome.mem? {results : Nat} : Outcome results → Option Mem
  | .returned output => some output.store
  | _ => none

/-- The trap a run ended with. -/
def Outcome.trap? {results : Nat} : Outcome results → Option Trap
  | .trapped t => some t
  | _ => none

/-- Whether a run was stuck. -/
def Outcome.isStuck {results : Nat} : Outcome results → Bool
  | .stuck => true
  | _ => false

/-- Run from `state`, at most `fuel` blocks. -/
def run (program : CFG.Program Op Label signature results) :
    Nat → State Val Mem Label signature results → Outcome results
  | 0, _ => .timeout
  | fuel + 1, state =>
      match blockExec (program.blocks state.location.label) state.location.arguments
          state.location.store with
      | .ok transfer =>
          match transfer.next dialect state.stack with
          | .done output => .returned output
          | .next state' => run program fuel state'
          | .stuck => .stuck
      | .trap t => .trapped t
      | .stuck => .stuck

/-- Call the function at `entry` with `arguments` in the memory `mem`, at most `fuel` blocks. -/
def call (program : CFG.Program Op Label signature results) (fuel : Nat) (entry : Label)
    (arguments : Values Val (signature entry)) (mem : Mem) : Outcome results :=
  run program fuel ⟨⟨entry, arguments, mem⟩, []⟩

/-- The function at `entry`, called with `arguments` in the memory `mem`, returns `value` and the
memory `mem'`. -/
def Returns (program : Program Label signature) (entry : Label)
    (arguments : Values Val (signature entry)) (mem : Mem) (value : Val) (mem' : Mem) : Prop :=
  program.Exec dialect ⟨⟨entry, arguments, mem⟩, []⟩ ⟨#v[value], none, mem'⟩

/-- The run from `state` traps with `t`. -/
def Traps (program : CFG.Program Op Label signature results)
    (state : State Val Mem Label signature results) (t : Trap) : Prop :=
  ∃ fuel, run program fuel state = .trapped t

theorem dialect_eval_of_exec {n : Nat} {op : Op n} {args : Values Val n} {m : Mem}
    {r : Val × Mem} (h : op.exec args m = .ok r) : dialect.eval op args m = some r := by
  show (op.exec args m).toOption = some r
  rw [h]
  rfl

/-- A block that goes somewhere goes there in the CFG IR's semantics. -/
theorem blockExec_ok {n : Nat} {block : Block Op Label signature results n}
    {scope : Values Val n} {m : Mem} {transfer : Transfer Val Mem Label signature results}
    (h : blockExec block scope m = .ok transfer) : block.eval dialect scope m = transfer := by
  induction block generalizing m with
  | letOp op operands next ih =>
      obtain ⟨r, hr, hnext⟩ := Res.bind_eq_ok.mp h
      rw [Block.eval, dialect_eval_of_exec hr]
      exact ih hnext
  | terminate terminator => exact Res.ok.inj h

/-- What the interpreter returns, the CFG IR's run returns. -/
theorem run_returned {program : CFG.Program Op Label signature results} {fuel : Nat}
    {state : State Val Mem Label signature results} {output : Output Val Mem results}
    (h : run program fuel state = .returned output) :
    program.run dialect fuel state = some output := by
  induction fuel generalizing state with
  | zero => cases h
  | succ fuel ih =>
      unfold run at h
      split at h
      · rename_i transfer ht
        have hstep : program.step dialect state = transfer.next dialect state.stack := by
          rw [Program.step, Program.runBlock, blockExec_ok ht]
        split at h
        · rename_i o ho
          cases h
          simp only [Program.run, hstep, ho]
        · rename_i s' hs
          simp only [Program.run, hstep, hs]
          exact ih h
        · cases h
      · cases h
      · cases h

/-- A CFG IR run that returns is an execution. -/
theorem exec_of_run {program : CFG.Program Op Label signature results} {fuel : Nat}
    {state : State Val Mem Label signature results} {output : Output Val Mem results}
    (h : program.run dialect fuel state = some output) : program.Exec dialect state output := by
  induction fuel generalizing state with
  | zero => cases h
  | succ fuel ih =>
      unfold Program.run at h
      split at h
      · rename_i o ho
        cases h
        exact .done ho
      · rename_i s' hs
        exact .next hs (ih h)
      · cases h

/-- What the interpreter returns is an execution: a test that returns is a proof that the program
does. -/
theorem exec_of_run_returned {program : CFG.Program Op Label signature results} {fuel : Nat}
    {state : State Val Mem Label signature results} {output : Output Val Mem results}
    (h : run program fuel state = .returned output) : program.Exec dialect state output :=
  exec_of_run (run_returned h)

end Run

end X86Proofs.Uir
