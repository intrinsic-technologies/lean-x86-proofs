import Lean.Elab.Term
import Lean.Elab.Tactic
import Std.Data.HashMap

/-!
# The CFG IR: an SSA control-flow-graph language with calls

A level of the refinement chain written as a program: basic blocks
with arguments, straight-line operations, and a terminator per block. Nothing here is about x86;
each level picks its operations, its values and its store through a **dialect**.

- **Program.** `Program Op Label signature results` has a block per label, and block `l` takes
  `signature l` arguments. A block is a sequence of operations (`Block.letOp`), each an `Op arity`
  applied to values in scope and binding one new value (SSA values, as MLIR calls them), ended by
  a terminator:
  - `br`: a jump, passing values as the target's arguments;
  - `condBr`: a jump to one of two targets on a value's truth (`Dialect.truth`);
  - `call`: a jump to the callee's block that also pushes a frame (`Cont`): the block to resume
    when the callee returns, the caller's values it keeps, and optionally a guard;
  - `ret`: return `results` values, and optionally a tag, to the frame on top of the stack, or
    end the program if the stack is empty.

  The values in scope are numbered in order of definition, the block's arguments first (`Fin n`;
  `%k` writes value `k`), and held in a `Values` vector. A program's functions share its labels, so
  a function calls itself, or a function that calls it back, by its label: recursion needs nothing
  more than `call`.
- **Dialect.** `Dialect Op Value Store` says what each operation does (`eval`), when a value counts
  as true (`truth`), and when a return may resume a guarded frame (`accepts`). An operation reads
  its operands and the store and returns its value and the new store, or `none`: an effectful
  operation (a load, a store) is partial, and `none` means the block is stuck. A pure operation is
  `Dialect.pureOp f`, which keeps the store; `Dialect.ofPure` makes a dialect of pure operations
  only. `Value` and `Store` are any types, so each level chooses its own.
- **Semantics.** A `Location` is a label, its arguments and the store; a `State` is a location and a
  stack of `StackFrame`s. `Program.runBlock` runs the block at a location to a `Transfer`: a jump, a
  call (the callee's location and the frame to push), a return with an `Output`, or stuck.
  `Program.step`, the program's transition, applies it to a state (`Transfer.next`): a call pushes
  its frame, a return pops the top frame and resumes it (`StackFrame.resume`: its block, with the
  returned values followed by the kept values), or, with no frame left, is the program's output. A
  guarded frame resumes only on a return whose tag the dialect accepts (`StackFrame.Accepts`); the
  lifted IR guards each call with its return address, so a callee that returns elsewhere is stuck,
  as the machine would not return there. `Program.run` runs with fuel, and
  `Program.Exec state output` is the inductive execution that returns. An `Exec` never gets stuck
  and is finite by construction (however deep its recursion), so a proof of one is a proof of both
  safety and termination.
-/

namespace X86Proofs.CFG

/-- The bound of an operand literal `%k` among `n` values in scope, by one comparison of two
numerals. The arguments are atoms (`k` and `n` raw literals, `h` the constant
`Operand.true_eq_true`), so that the elaborator keeps the proof where it is: a proof that is an
application of non-atoms becomes an auxiliary theorem of the definition it is in, one per operand,
and each costs the kernel a fresh check of the scope's size (`signature l + 1 + … + 1`). -/
theorem Operand.lt (k n : Nat) (h : Nat.blt k n = true) :
    @OfNat.ofNat Nat k (instOfNatNat k) < n :=
  Nat.le_of_ble_eq_true h

/-- `rfl`, as a constant (an atom: see `Operand.lt`). -/
theorem Operand.true_eq_true : true = true := rfl

namespace Operand

open Lean Meta Elab Term

/-- How a size of a scope is written, for the sizes `%k` has met: `(base, offset)` for
`base + 1 + … + 1`, so that the size at each operation of a block is read off the one before, not
by a walk down to the block's signature. Only how a term is written is kept here, never what a
constant evaluates to: the table is right in any environment. -/
initialize sizes : IO.Ref (Std.HashMap Expr (Expr × Nat)) ← IO.mkRef {}

/-- `n` if `e` is the numeral `n : Nat` with `Nat`'s own instance (`instOfNatNat n`), or the raw
literal `n`: a numeral with another `OfNat` instance may denote another number. -/
private def natNumeral? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | .app (.app (.app (.const ``OfNat.ofNat _) (.const ``Nat _)) (.lit (.natVal n))) inst =>
    if inst.isAppOfArity ``instOfNatNat 1 && inst.appArg! == .lit (.natVal n) then some n
    else none
  | _ => none

/-- `e` as `m + j` or `m.succ`, `j` a numeral (`natNumeral?`). Only `Nat`'s own addition
(`instHAdd Nat instAddNat`) is read as one: another `HAdd Nat Nat Nat` instance may not add. -/
private def peel? (e : Expr) : Option (Expr × Nat) :=
  match_expr e with
  | HAdd.hAdd α β γ inst m j =>
    if α.isConstOf ``Nat && β.isConstOf ``Nat && γ.isConstOf ``Nat
        && inst.isAppOfArity ``instHAdd 2 && (inst.getArg! 0).isConstOf ``Nat
        && (inst.getArg! 1).isConstOf ``instAddNat then
      (natNumeral? j).map (m, ·)
    else none
  | Nat.succ m => some (m, 1)
  | _ => none

/-- `e` as a base and an offset (`sizes`). -/
def split (e : Expr) : IO (Expr × Nat) := do
  -- the table is taken out of the reference while it is updated, so that it is updated in place
  let mut table ← sizes.swap {}
  let mut path : Array (Expr × Nat) := #[]
  let mut cur := e
  let mut result : Expr × Nat := (e, 0)
  repeat
    if let some r := table[cur]? then
      result := r
      break
    match peel? cur with
    | some (m, j) =>
      path := path.push (cur, j)
      cur := m
    | none =>
      result := (cur, 0)
      break
  let (base, offset) := result
  let mut offset := offset
  for (x, j) in path.reverse do
    offset := offset + j
    table := table.insert x (base, offset)
  sizes.set table
  return (base, offset)

/-- The value of `n`, a closed size of a scope, if it evaluates to a numeral. -/
def size? (n : Expr) : MetaM (Option Nat) := do
  let (base, offset) ← split n
  if let some b := natNumeral? base then return some (b + offset)
  let base ← whnf base
  if let some b := natNumeral? base then return some (b + offset)
  return none

/-- `⟨k, Operand.lt k size Operand.true_eq_true⟩ : Fin n`, for `n` a closed size of a scope that
evaluates to the numeral `size`, more than `k`. -/
def literal? (n : Expr) (k : Nat) : MetaM (Option Expr) := do
  if n.hasExprMVar || n.hasFVar then return none
  let some size ← size? n | return none
  unless k < size do return none
  return some <| mkApp3 (mkConst ``Fin.mk) n (mkNatLit k)
    (mkApp3 (mkConst ``Operand.lt) (mkRawNatLit k) (mkRawNatLit size)
      (mkConst ``Operand.true_eq_true))

end Operand

/-- Value `k` in scope in a block, as a `Fin` literal: `%3`. With a closed number `n` of values in
scope (a block of a literal program), the bound is `Operand.lt k n Operand.true_eq_true`, a
comparison of two numerals for the kernel, built without running a tactic; otherwise it is
proved by `decide` or `omega`. -/
scoped syntax:max (name := operandLiteral) "%" num : term

@[inherit_doc operandLiteral]
elab_rules : term <= expected
  | `(operandLiteral| % $k) => do
  let fallback := do
    Lean.Elab.Term.elabTerm (← `(Fin.mk $k (by first | decide | omega))) expected
  let ty ← Lean.Meta.whnfR expected
  let_expr Fin n := ty | fallback
  let n ← Lean.instantiateMVars n
  if n.hasExprMVar then Lean.Elab.Term.tryPostpone
  let some e ← Operand.literal? n k.getNat | fallback
  return e

/-- `#v[%i, %j, …]`, a vector of operands, elaborated at once (`Operand.elabVector`). -/
syntax (name := operandVector) "operands%[" num,* "]" : term

open Lean Meta Elab Term in
/-- A vector of operand literals where a `Vector (Fin n) m` is expected, `n` a closed size of a
scope: the term `#v[%i, %j, …]` elaborates to, built directly, with the size of the array proved
by `Eq.refl` of a raw numeral. That proof is an application of atoms, which stays in the
definition; `#v[…]`'s own `rfl` (`@Eq.refl Nat (OfNat.ofNat …)`) becomes an auxiliary theorem per
vector. Anywhere else, `#v[%i, %j, …]` as the core library elaborates it. -/
@[term_elab operandVector] def Operand.elabVector : TermElab := fun stx expected? => do
  let `(operands%[$ks,*]) := stx | throwUnsupportedSyntax
  let ks := ks.getElems
  let fallback : TermElabM Expr := do
    let elems : Array Term := ks.map fun k =>
      ⟨Syntax.node (.fromRef k) ``operandLiteral #[mkAtomFrom k "%", k]⟩
    elabTerm (← `(Vector.mk (n := $(quote ks.size)) #[$elems,*] rfl)) expected?
  tryPostponeIfNoneOrMVar expected?
  let some expected := expected? | fallback
  let_expr Vector α m := ← whnfR (← instantiateMVars expected) | fallback
  let_expr Fin n := ← whnfR α | fallback
  let n ← instantiateMVars n
  if n.hasExprMVar then tryPostpone
  let mut elems := #[]
  for k in ks do
    let some e ← Operand.literal? n k.getNat | return ← fallback
    elems := elems.push e
  unless ← isDefEq m (mkNatLit ks.size) do return ← fallback
  let fin := mkApp (mkConst ``Fin) n
  let list := elems.foldr (fun e l => mkApp3 (mkConst ``List.cons [Level.zero]) fin e l)
    (mkApp (mkConst ``List.nil [Level.zero]) fin)
  -- the size is the numeral, as `#v[…]` writes it (not `m`, which may be `signature target`)
  return mkApp4 (mkConst ``Vector.mk [Level.zero]) fin (mkNatLit ks.size)
    (mkApp2 (mkConst ``List.toArray [Level.zero]) fin list)
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkRawNatLit ks.size))

/-- A vector of operand literals only (not a pattern: `%k` is not one) goes to
`Operand.elabVector`. -/
scoped macro_rules
  | `(#v[$elems,*]) => do
    let elems := elems.getElems
    if elems.isEmpty then Lean.Macro.throwUnsupported
    let ks ← elems.mapM fun e =>
      if e.raw.isOfKind ``operandLiteral then pure (⟨e.raw[1]⟩ : Lean.TSyntax `num)
      else Lean.Macro.throwUnsupported
    `(operands%[$ks,*])

/-- `n` values in scope (MLIR's SSA values; a block's arguments come first). -/
abbrev Values (Value : Type) (n : Nat) := Vector Value n

/-- A jump to block `target`, passing values `arguments` of the `n` in scope, one per argument
of the target. -/
structure Edge (Label : Type) (signature : Label → Nat) (n : Nat) where
  target : Label
  arguments : Vector (Fin n) (signature target)

/-- Where a call returns, with `n` values in scope at the call: block `target`, whose arguments
are the callee's `results` values followed by the values `kept`, and optionally a value
`guard` that the callee's return tag must match (`Dialect.accepts`). -/
structure Cont (Label : Type) (signature : Label → Nat) (results n : Nat) where
  {size : Nat}
  target : Label
  kept : Vector (Fin n) size
  arity : results + size = signature target := by decide
  guard : Option (Fin n) := none

/-- How a block with `n` values in scope ends. -/
inductive Terminator (Label : Type) (signature : Label → Nat) (results n : Nat) where
  /-- Jump. -/
  | br (edge : Edge Label signature n)
  /-- Jump to `onTrue` if value `condition` is true (`Dialect.truth`), else to `onFalse`. -/
  | condBr (condition : Fin n) (onTrue onFalse : Edge Label signature n)
  /-- Dispatch on a value to a listed edge. An unlisted key leaves the VM stuck. -/
  | switchBr (key : Fin n) (cases : List (Nat × Edge Label signature n))
  /-- Call the edge selected by the key, with the same guarded continuation for every case. -/
  | switchCall (key : Fin n) (cases : List (Nat × Edge Label signature n))
      (cont : Cont Label signature results n)
  /-- Jump along the first of `cases` whose key holds a value equal to value `value`
  (`Dialect.equal`): a jump table's jump, its keys its cases' addresses. Stuck if none. -/
  | switch (value : Fin n) (cases : List (Fin n × Edge Label signature n))
  /-- Jump to the callee, pushing a frame that resumes at `cont`. -/
  | call (callee : Edge Label signature n) (cont : Cont Label signature results n)
  /-- Return the values `values`, with value `tag` if given, to the frame on top of the stack. -/
  | ret (values : Vector (Fin n) results) (tag : Option (Fin n) := none)

/-- A block's body with `n` values in scope: operations, then a terminator. -/
inductive Block (Op : Nat → Type) (Label : Type) (signature : Label → Nat) (results : Nat) :
    Nat → Type where
  /-- Apply `op` to values `operands`, binding the result as value `n`. -/
  | letOp {n arity : Nat} (op : Op arity) (operands : Vector (Fin n) arity)
      (next : Block Op Label signature results (n + 1)) : Block Op Label signature results n
  /-- End the block. -/
  | terminate {n : Nat} (terminator : Terminator Label signature results n) :
      Block Op Label signature results n

/-- What operations do on values of type `Value` and a store of type `Store`, which values count
as true, and which return tags resume a frame with a given guard. An operation returns its value
and the new store, or `none` if it is stuck. -/
structure Dialect (Op : Nat → Type) (Value Store : Type) where
  eval : {arity : Nat} → Op arity → Values Value arity → Store → Option (Value × Store)
  truth : Value → Bool
  /-- Whether two values are equal, for a `switch` (none, by default). -/
  equal : Value → Value → Bool := fun _ _ => false
  /-- The unsigned dispatch key represented by a value. -/
  key : Value → Nat := fun _ => 0
  /-- `accepts guard tag`: a return tagged `tag` resumes a frame guarded by `guard`. -/
  accepts : Value → Value → Bool := fun _ _ => true

/-- A pure operation: its value from its operands, the store unchanged. -/
def Dialect.pureOp {Value Store : Type} {arity : Nat} (f : Values Value arity → Value) :
    Values Value arity → Store → Option (Value × Store) :=
  fun args store => some (f args, store)

/-- A dialect of pure operations only. -/
def Dialect.ofPure {Op : Nat → Type} {Value Store : Type}
    (eval : {arity : Nat} → Op arity → Values Value arity → Value) (truth : Value → Bool) :
    Dialect Op Value Store where
  eval op := Dialect.pureOp (eval op)
  truth := truth
  equal := fun _ _ => false

/-- A point of a run inside a block's caller chain: a block, its arguments and the store. -/
structure Location (Value Store Label : Type) (signature : Label → Nat) where
  label : Label
  arguments : Values Value (signature label)
  store : Store

/-- What a block returns: its result values, its tag if it gave one, and the store. -/
structure Output (Value Store : Type) (results : Nat) where
  values : Values Value results
  tag : Option Value := none
  store : Store

/-- A pushed call frame: the block to resume, the caller's kept values, and the guard a return's tag
must match. -/
structure StackFrame (Value Label : Type) (signature : Label → Nat) (results : Nat) where
  {size : Nat}
  target : Label
  kept : Values Value size
  arity : results + size = signature target
  guard : Option Value

/-- A point of a run: a location and the frames of the calls it is inside, innermost first. -/
structure State (Value Store Label : Type) (signature : Label → Nat) (results : Nat) where
  location : Location Value Store Label signature
  stack : List (StackFrame Value Label signature results) := []

/-- Where a block goes: a jump to a location, a call (the callee's location and the frame to
push), a return, or stuck (an operation returned `none`). -/
inductive Transfer (Value Store Label : Type) (signature : Label → Nat) (results : Nat) where
  | jump (location : Location Value Store Label signature)
  | call (location : Location Value Store Label signature)
      (frame : StackFrame Value Label signature results)
  | returned (output : Output Value Store results)
  | stuck

/-- Where a state goes: on to the next state, done with the program's output (a return with no
frame left), or stuck. -/
inductive Outcome (Value Store Label : Type) (signature : Label → Nat) (results : Nat) where
  | next (state : State Value Store Label signature results)
  | done (output : Output Value Store results)
  | stuck

/-- A program: a block per label, block `label` taking `signature label` arguments and returning
`results` values. -/
structure Program (Op : Nat → Type) (Label : Type) (signature : Label → Nat) (results : Nat) where
  blocks : (label : Label) → Block Op Label signature results (signature label)

section Semantics

variable {Op : Nat → Type} {Label Value Store : Type} {signature : Label → Nat} {results : Nat}

/-- The values `operands` of `scope`, in order. Defined by `List.map` on the operands'
list (structural recursion), not `Vector.map` (`Array.mapM`, well-founded recursion), so that a
block of a literal program evaluates by `rfl` and by `cfg_eval` (`CFG/Eval.lean`). -/
def Values.select {n arity : Nat} (scope : Values Value n)
    (operands : Vector (Fin n) arity) : Values Value arity :=
  ⟨(operands.toList.map fun i => scope[i]).toArray, by simp⟩

/-- The location an edge jumps to, with the store. -/
def Edge.eval {n : Nat} (edge : Edge Label signature n) (scope : Values Value n)
    (store : Store) : Location Value Store Label signature :=
  ⟨edge.target, scope.select edge.arguments, store⟩

/-- The frame a call pushes: its continuation, the kept values and the guard's. -/
def Cont.eval {n : Nat} (cont : Cont Label signature results n) (scope : Values Value n) :
    StackFrame Value Label signature results :=
  ⟨cont.target, scope.select cont.kept, cont.arity, cont.guard.map (scope[·])⟩

theorem mem_of_lookup_edge {α : Type} {cases : List (Nat × α)} {k : Nat} {v : α}
    (h : cases.lookup k = some v) : (k, v) ∈ cases := by
  obtain ⟨a, b, rfl, _⟩ := List.lookup_eq_some_iff.mp h
  simp

/-- Where a terminator goes. -/
def Terminator.eval {n : Nat} (dialect : Dialect Op Value Store)
    (terminator : Terminator Label signature results n) (scope : Values Value n)
    (store : Store) : Transfer Value Store Label signature results :=
  match terminator with
  | .br edge => .jump (edge.eval scope store)
  | .condBr condition onTrue onFalse =>
      if dialect.truth scope[condition] then .jump (onTrue.eval scope store)
      else .jump (onFalse.eval scope store)
  | .switchBr i cases =>
      match cases.lookup (dialect.key scope[i]) with
      | some edge => .jump (edge.eval scope store)
      | none => .stuck
  | .switchCall i cases cont =>
      match cases.lookup (dialect.key scope[i]) with
      | some edge => .call (edge.eval scope store) (cont.eval scope)
      | none => .stuck
  | .switch value cases =>
      match cases.find? (fun c => dialect.equal scope[c.1] scope[value]) with
      | some (_, edge) => .jump (edge.eval scope store)
      | none => .stuck
  | .call callee cont => .call (callee.eval scope store) (cont.eval scope)
  | .ret returned tag => .returned ⟨scope.select returned, tag.map (scope[·]), store⟩

/-- Run a block's body from its values in scope and the store. -/
def Block.eval (dialect : Dialect Op Value Store) {n : Nat} :
    Block Op Label signature results n → Values Value n → Store →
      Transfer Value Store Label signature results
  | .letOp op operands next, scope, store =>
      match dialect.eval op (scope.select operands) store with
      | some (value, store') => next.eval dialect (scope.push value) store'
      | none => .stuck
  | .terminate terminator, scope, store => terminator.eval dialect scope store

/-- Run the block at `location`: where it goes. (A step of a state is `Program.step`, which
applies this to the state's stack.) -/
def Program.runBlock (program : Program Op Label signature results)
    (dialect : Dialect Op Value Store) (location : Location Value Store Label signature) :
    Transfer Value Store Label signature results :=
  (program.blocks location.label).eval dialect location.arguments location.store

/-- A return with `tag` may resume `frame`: the frame has no guard, or the dialect accepts the tag
for it. -/
def StackFrame.Accepts (dialect : Dialect Op Value Store)
    (frame : StackFrame Value Label signature results) (tag : Option Value) : Bool :=
  match frame.guard, tag with
  | none, _ => true
  | some guard, some tag => dialect.accepts guard tag
  | some _, none => false

/-- Where a return resumes `frame`: its block, with the returned values followed by the kept
ones. -/
def StackFrame.resume (frame : StackFrame Value Label signature results)
    (output : Output Value Store results) : Location Value Store Label signature :=
  ⟨frame.target, (output.values ++ frame.kept).cast frame.arity, output.store⟩

/-- A block's transfer applied to the stack: a call pushes its frame; a return pops the top frame
and resumes it if it accepts the return's tag (else it is stuck), or with no frame left is the
program's output. -/
def Transfer.next (dialect : Dialect Op Value Store)
    (stack : List (StackFrame Value Label signature results)) :
    Transfer Value Store Label signature results → Outcome Value Store Label signature results
  | .jump location => .next ⟨location, stack⟩
  | .call location frame => .next ⟨location, frame :: stack⟩
  | .returned output =>
      match stack with
      | [] => .done output
      | frame :: rest =>
          if frame.Accepts dialect output.tag then .next ⟨frame.resume output, rest⟩ else .stuck
  | .stuck => .stuck

/-- One step of a state, the transition of the program's level (`Program.sem`): the block at its
location, applied to its stack. -/
def Program.step (program : Program Op Label signature results) (dialect : Dialect Op Value Store)
    (state : State Value Store Label signature results) :
    Outcome Value Store Label signature results :=
  (program.runBlock dialect state.location).next dialect state.stack

/-- Run with fuel: at most `fuel` blocks, `some` of the output if the program returns within
them, `none` if it runs out of fuel or gets stuck. -/
def Program.run (program : Program Op Label signature results)
    (dialect : Dialect Op Value Store) :
    Nat → State Value Store Label signature results → Option (Output Value Store results)
  | 0, _ => none
  | fuel + 1, state =>
      match program.step dialect state with
      | .done output => some output
      | .next state' => program.run dialect fuel state'
      | .stuck => none

/-- `program.Exec dialect state output`: run from `state`, the program returns `output` from its
outermost frame after finitely many blocks, never stuck. -/
inductive Program.Exec (program : Program Op Label signature results)
    (dialect : Dialect Op Value Store) :
    State Value Store Label signature results → Output Value Store results → Prop where
  /-- The block returns with no frame left. -/
  | done {state output} (h : program.step dialect state = .done output) :
      program.Exec dialect state output
  /-- The block goes on to `next`, and the program returns from there. -/
  | next {state next output} (h : program.step dialect state = .next next)
      (tail : program.Exec dialect next output) : program.Exec dialect state output

end Semantics

end X86Proofs.CFG
