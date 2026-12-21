import X86Proofs.Uir.Lang
import X86Proofs.Lift.Literal

/-!
# Reasoning about UIR programs

A function's specification is an execution: `Returns program entry arguments mem value mem'`, for
all arguments and memories its precondition allows. These are the rules that build one without
unfolding the run.

* **Runs.** `exec_of_run_returned`: a run of the interpreter that returns is an execution. On
  literals the run is an equation the kernel checks by evaluation: close it with `kernel_rfl`
  (`Lift/Literal.lean`: `Eq.refl`, checked by the kernel alone). Plain `rfl` asks the elaborator's
  `isDefEq` first, which does not finish on a run of more than a few blocks.
* **Blocks.** A block's transfer (`program.runBlock dialect location`) is computed, by `rfl` or
  `simp`, on symbolic arguments. `Program.Exec.jump`, `.ret`, `.call` then extend an execution by
  it: a jump goes on from its target; a return with no frame ends; a call uses the callee's own
  execution with no frame (its specification), and goes on from the continuation. A recursive
  function is proved by induction with `.call`; a loop of blocks by induction with `.jump`.
  `runBlock_of_blockExec` and `blockExec_step` take a block one operation at a time, when an
  operation's value needs a proof (a load from a memory known by what its references read, a loop):
  `Op.exec_pure`, `Op.exec_load`, `Op.exec_store`.
* **Frames.** `Program.Exec.under`: an execution with frames runs the same above any others, and
  returns into them. It is what `.call` rests on.
* **Loops in expressions.** `iterate_inv` (an invariant of `Expr.rep`'s steps), `iterate_eq`
  (steps that never trap: a fold), `tabulate_eq`.

The first two groups hold of any dialect's program and are stated so.
-/

namespace X86Proofs.CFG

variable {Op : Nat → Type} {Label Value Store : Type} {signature : Label → Nat} {results : Nat}
  {program : Program Op Label signature results} {dialect : Dialect Op Value Store}

/-- A transfer that goes on, goes on the same above more frames. -/
theorem Transfer.next_append {transfer : Transfer Value Store Label signature results}
    {stack : List (StackFrame Value Label signature results)}
    {next : State Value Store Label signature results}
    (h : transfer.next dialect stack = .next next)
    (more : List (StackFrame Value Label signature results)) :
    transfer.next dialect (stack ++ more) = .next ⟨next.location, next.stack ++ more⟩ := by
  cases transfer with
  | jump location => cases h; rfl
  | call location frame => cases h; rfl
  | returned output =>
      cases stack with
      | nil => cases h
      | cons frame rest =>
          simp only [Transfer.next, List.cons_append] at h ⊢
          split at h
          · rename_i hacc
            cases h
            simp [hacc]
          · cases h
  | stuck => cases h

/-- A transfer that ends the program is a return with no frame. -/
theorem Transfer.next_done {transfer : Transfer Value Store Label signature results}
    {stack : List (StackFrame Value Label signature results)}
    {output : Output Value Store results} (h : transfer.next dialect stack = .done output) :
    transfer = .returned output ∧ stack = [] := by
  cases transfer with
  | jump location => cases h
  | call location frame => cases h
  | returned o =>
      cases stack with
      | nil => cases h; exact ⟨rfl, rfl⟩
      | cons frame rest =>
          simp only [Transfer.next] at h
          split at h <;> cases h
  | stuck => cases h

/-- An execution runs the same above more frames, and returns into them: if the frame `frame`
accepts its return and the program returns `final` from there, it returns `final` from the
start. -/
theorem Program.Exec.under {state : State Value Store Label signature results}
    {output final : Output Value Store results} (h : program.Exec dialect state output)
    {frame : StackFrame Value Label signature results}
    {rest : List (StackFrame Value Label signature results)}
    (haccepts : frame.Accepts dialect output.tag = true)
    (hrest : program.Exec dialect ⟨frame.resume output, rest⟩ final) :
    program.Exec dialect ⟨state.location, state.stack ++ frame :: rest⟩ final := by
  induction h with
  | @done state output h =>
      obtain ⟨ht, hs⟩ := Transfer.next_done h
      refine .next ?_ hrest
      show (program.runBlock dialect state.location).next dialect _ = _
      rw [ht, hs]
      simp [Transfer.next, haccepts]
  | @next state next output h _ ih =>
      exact .next (Transfer.next_append h _) (ih haccepts hrest)

variable {location location' : Location Value Store Label signature}
  {stack : List (StackFrame Value Label signature results)}
  {output output' : Output Value Store results}

/-- A block that jumps: the execution goes on from its target. -/
theorem Program.Exec.jump (h : program.runBlock dialect location = .jump location')
    (htail : program.Exec dialect ⟨location', stack⟩ output) :
    program.Exec dialect ⟨location, stack⟩ output :=
  .next (by rw [Program.step, h]; rfl) htail

/-- A block that returns with no frame: the execution ends. -/
theorem Program.Exec.ret (h : program.runBlock dialect location = .returned output) :
    program.Exec dialect ⟨location, []⟩ output :=
  .done (by rw [Program.step, h]; rfl)

/-- A block that calls: the callee returns `output'` (its execution with no frame), the frame
accepts it, and the execution goes on from the continuation. -/
theorem Program.Exec.call {frame : StackFrame Value Label signature results}
    (h : program.runBlock dialect location = .call location' frame)
    (hcallee : program.Exec dialect ⟨location', []⟩ output')
    (haccepts : frame.Accepts dialect output'.tag = true)
    (htail : program.Exec dialect ⟨frame.resume output', stack⟩ output) :
    program.Exec dialect ⟨location, stack⟩ output :=
  .next (by rw [Program.step, h]; rfl) (hcallee.under haccepts htail)

end X86Proofs.CFG

namespace X86Proofs.Uir

open X86Proofs.CFG

/-! ### A block, one operation at a time -/

section Block

variable {Label : Type} {signature : Label → Nat} {results : Nat}

/-- A block's transfer, from the interpreter's. -/
theorem runBlock_of_blockExec {program : CFG.Program Op Label signature results}
    {location : Location Val Mem Label signature}
    {transfer : Transfer Val Mem Label signature results}
    (h : blockExec (program.blocks location.label) location.arguments location.store
      = .ok transfer) :
    program.runBlock dialect location = transfer :=
  blockExec_ok h

/-- An operation with a value: the block goes on with the value in scope and the memory after. -/
theorem blockExec_step {n arity : Nat} {op : Op arity} {operands : Vector (Fin n) arity}
    {next : Block Op Label signature results (n + 1)} {scope : Values Val n} {m : Mem}
    {r : Val × Mem} (h : op.exec (scope.select operands) m = .ok r) :
    blockExec (.letOp op operands next) scope m = blockExec next (scope.push r.1) r.2 := by
  rw [blockExec, h]
  rfl

/-- An operation that traps: the block traps. -/
theorem blockExec_trap {n arity : Nat} {op : Op arity} {operands : Vector (Fin n) arity}
    {next : Block Op Label signature results (n + 1)} {scope : Values Val n} {m : Mem}
    {t : Trap} (h : op.exec (scope.select operands) m = .trap t) :
    blockExec (.letOp op operands next) scope m = .trap t := by
  rw [blockExec, h]
  rfl

theorem Op.exec_pure {n : Nat} {e : Expr} {args : Values Val n} {v : Val} (m : Mem)
    (h : e.eval args.toList = .ok v) : (Op.pure e).exec args m = .ok (v, m) := by
  rw [Op.exec, h]
  rfl

theorem Op.exec_load {r : Ref} {m : Mem} {v : Val} (h : m.read r = .ok v) :
    Op.load.exec #v[.ref r] m = .ok (v, m) := by
  show (m.read r).bind _ = _
  rw [h]
  rfl

theorem Op.exec_store {r : Ref} {m m' : Mem} {v : Val} (h : m.write r v = .ok m') :
    Op.store.exec #v[.ref r, v] m = .ok (.unit, m') := by
  show (m.write r v).bind _ = _
  rw [h]
  rfl

/-- A function given by its specification does what the specification says. -/
theorem Op.exec_spec {k : Nat} (f : Spec k) (args : Values Val k) (m : Mem) :
    (Op.spec f).exec args m = f.run args m := rfl

end Block

/-! ### Calls by specification -/

section Spec

variable {Label : Type} {signature : Label → Nat}

/-- **A call of a function given by its specification.** A label whose block is the operation
`Op.spec f` on some of its arguments, returning its value: from where `f` returns `v` and the
memory `m'`, the function returns them (`Returns`), which `Program.Exec.call` takes at a call. -/
theorem exec_spec_block {program : Uir.Program Label signature} {l : Label} {k : Nat}
    {f : Spec k} {operands : Vector (Fin (signature l)) k} {i : Fin (signature l + 1)}
    (hb : program.blocks l = .letOp (.spec f) operands (.terminate (.ret #v[i])))
    {args : Values Val (signature l)} {m m' : Mem} {v : Val}
    (hf : f.run (args.select operands) m = .ok (v, m')) (hi : (args.push v)[i] = v) :
    program.Exec dialect ⟨⟨l, args, m⟩, []⟩ ⟨#v[v], none, m'⟩ := by
  refine Program.Exec.ret (runBlock_of_blockExec ?_)
  show blockExec (program.blocks l) args m = _
  rw [hb, blockExec_step (r := (v, m')) ((Op.exec_spec f _ _).trans hf)]
  show Res.ok (Transfer.returned ⟨Values.select (args.push v) #v[i], none, m'⟩) = _
  congr
  apply Vector.ext
  intro j hj
  have : j = 0 := by omega
  subst this
  simpa [Values.select] using hi

/-- A specification given by a block (`Spec.ofBody`) returns what the block returns. -/
theorem Spec.run_ofBody {n : Nat} {name : String} {body : Block Op Label signature 1 n}
    {check : Vector Ty n → Option Ty} {args : Values Val n} {m : Mem} {o : Output Val Mem 1}
    (h : blockExec body args m = .ok (.returned o)) :
    (Spec.ofBody name body check).run args m = .ok (o.values[0], o.store) := by
  show (blockExec body args m).bind _ = _
  rw [h]
  rfl

/-- **A function's own block as its specification**: where the specification of a label's block
(`Spec.ofBody`) returns `v` and `m'`, the function returns them, with the tag its `ret` gives:
a caller's call by specification of a callee proved over its own UIR, and the callee's run. -/
theorem Spec.exec_of_run_ofBody {program : Uir.Program Label signature} {l : Label}
    {name : String} {check : Vector Ty (signature l) → Option Ty}
    {args : Values Val (signature l)} {m m' : Mem} {v : Val}
    (h : (Spec.ofBody name (program.blocks l) check).run args m = .ok (v, m')) :
    ∃ tag, program.Exec dialect ⟨⟨l, args, m⟩, []⟩ ⟨#v[v], tag, m'⟩ := by
  obtain ⟨t, ht, hr⟩ := Res.bind_eq_ok.mp h
  match t, hr with
  | .returned o, hr =>
    obtain ⟨vs, tag, store⟩ := o
    cases hr
    refine ⟨tag, Program.Exec.ret (runBlock_of_blockExec ?_)⟩
    rw [ht]
    congr
    apply Vector.ext
    intro j hj
    have : j = 0 := by omega
    subst this
    rfl

end Spec

variable {α : Type}

@[simp] theorem iterate_zero (f : Nat → α → Res α) (init : α) :
    iterate 0 f init = .ok init := rfl

theorem iterate_succ (n : Nat) (f : Nat → α → Res α) (init : α) :
    iterate (n + 1) f init = (iterate n f init).bind (f n) := rfl

/-- A loop's invariant: it holds of the accumulator before step 0, and each step below `n` keeps
it without a trap; then the loop has a value, and it holds after step `n - 1`. -/
theorem iterate_inv {n : Nat} {f : Nat → α → Res α} {init : α} (I : Nat → α → Prop)
    (hinit : I 0 init)
    (hstep : ∀ i acc, i < n → I i acc → ∃ acc', f i acc = .ok acc' ∧ I (i + 1) acc') :
    ∃ r, iterate n f init = .ok r ∧ I n r := by
  induction n with
  | zero => exact ⟨init, rfl, hinit⟩
  | succ n ih =>
      obtain ⟨r, hr, hI⟩ := ih fun i acc hi => hstep i acc (Nat.lt_succ_of_lt hi)
      obtain ⟨r', hr', hI'⟩ := hstep n r (Nat.lt_succ_self n) hI
      exact ⟨r', by rw [iterate_succ, hr]; exact hr', hI'⟩

/-- A loop whose steps are a total function `g`: the fold of `g` over the indices. -/
theorem iterate_eq {n : Nat} {f : Nat → α → Res α} {init : α} (g : Nat → α → α)
    (h : ∀ i acc, i < n → f i acc = .ok (g i acc)) :
    iterate n f init = .ok ((List.range n).foldl (fun acc i => g i acc) init) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [iterate_succ, ih fun i acc hi => h i acc (Nat.lt_succ_of_lt hi), Res.bind_ok,
        h n _ (Nat.lt_succ_self n), List.range_succ, List.foldl_append]
      rfl

/-- An array of a total function `g` of the index. -/
theorem tabulate_eq {n : Nat} {f : Nat → Res α} (g : Nat → α)
    (h : ∀ i, i < n → f i = .ok (g i)) :
    tabulate n f = .ok ((List.range n).map g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [tabulate, ih fun i hi => h i (Nat.lt_succ_of_lt hi), Res.bind_ok,
        h n (Nat.lt_succ_self n), Res.bind_ok, List.range_succ, List.map_append]
      rfl

end X86Proofs.Uir
