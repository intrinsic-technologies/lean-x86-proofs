import X86Proofs.CFG.Lemma.IR

/-!
# Lemmas for the native block evaluator

The lemmas the native tactic `uir_eval` applies to prove
`program.runBlock dialect ⟨label, arguments, store⟩ = t` for the transfer `t` it computed. As in
`Lemma/Native.lean`, every argument is explicit and no universe is a parameter.

The proof is linear in the block, and the kernel never reads a value through the pushes of the
values in scope. With `R₀` the block's arguments and `Rₖ₊₁ = Rₖ.push vₖ`, and `R` the values in
scope at the terminator:

- `Pre Rₖ R` (`Rₖ` is a prefix of `R`) for every `k`, each from the next (`pre_step`), starting
  at `pre_refl R`;
- `At R i v` (value `i` of `R` is `v`): for a value an operation defined, `at_step` from the
  prefix fact of the scope it was pushed onto; for an argument, `at_arg` from a read of the
  literal `R₀`;
- an operation of up to three operands is one application of `step0` … `step3`, which reads the
  operands at scope `Rₖ` from `Pre Rₖ R` and the `At` facts of `R`; one of more operands is
  `letOp` with `select_eq` on a `Sel` fact built an operand at a time (`sel_cons`; the size of the
  vector of the operands' values by `sel_size`, not by evaluating it);
- what an operation computes (`hop`) is an instance of a fact the proof states once per distinct
  operation of the block, for any operands, store and proof of the operand vector's size
  (`∀ x y store h, dialect.eval op ⟨#[x, y], h⟩ store = some (f x y, store)`, by `Eq.refl`): the
  kernel runs the dialect's `eval` once per distinct operation, not once per use;
- the terminator is `br`, `condBr`, `ret_none`, `ret_some`, `call_none` or `call_some`, and the
  block's lookup in the program is `run` (`unfold`: a block behind a definition).

The binders are `Vector Value n` where the IR writes `Values Value n`: that is the type the kernel
infers for a literal vector or a push, and an argument whose type is the binder's only up to
unfolding is a reduction for the kernel at each application.
-/

namespace X86Proofs.Refine.NativeUir

open X86Proofs.CFG

/-- Value `i` of `R` is `a`. -/
def At (Value : Type) (n : Nat) (R : Vector Value n) (i : Nat) (a : Value) : Prop :=
  R[i]? = some a

/-- Every value of `R` is that value of `R'`. -/
def Pre (Value : Type) (m n : Nat) (R : Vector Value m) (R' : Vector Value n) : Prop :=
  ∀ i a, At Value m R i a → At Value n R' i a

theorem pre_refl (Value : Type) (n : Nat) (R : Vector Value n) : Pre Value n n R R :=
  fun _ _ h => h

theorem pre_of_push (Value : Type) (m n : Nat) (R : Vector Value m) (v : Value)
    (R' : Vector Value n) (h : Pre Value (m + 1) n (R.push v) R') : Pre Value m n R R' := by
  intro i a hi
  apply h
  unfold At at hi ⊢
  have hlt : i < m := by
    rcases Nat.lt_or_ge i m with h | h
    · exact h
    · rw [Vector.getElem?_eq_none h] at hi; cases hi
  rw [Vector.getElem?_eq_getElem hlt] at hi
  rw [Vector.getElem?_eq_getElem (Nat.lt_succ_of_lt hlt), Vector.getElem_push_lt hlt]
  exact hi

theorem at_last (Value : Type) (m n : Nat) (R : Vector Value m) (v : Value)
    (R' : Vector Value n) (h : Pre Value (m + 1) n (R.push v) R') : At Value n R' m v := by
  apply h
  unfold At
  rw [Vector.getElem?_eq_getElem (Nat.lt_succ_self m), Vector.getElem_push_last]

theorem at_arg (Value : Type) (m n : Nat) (R : Vector Value m) (R' : Vector Value n)
    (i : Nat) (a : Value) (h : Pre Value m n R R') (h0 : At Value m R i a) : At Value n R' i a :=
  h i a h0

/-- A read of scope `R` at `⟨i, hi⟩`, from the fact about the final scope `R'`. -/
theorem read (Value : Type) (m n : Nat) (R : Vector Value m) (R' : Vector Value n)
    (h : Pre Value m n R R') (i : Nat) (hi : i < m) (a : Value) (g : At Value n R' i a) :
    R[(⟨i, hi⟩ : Fin m)] = a := by
  have h1 : At Value n R' i R[i] := h i _ (by unfold At; rw [Vector.getElem?_eq_getElem hi])
  unfold At at h1 g
  rw [h1] at g
  exact Option.some.inj g

/-- The values `as` are those of `R` at `is`. -/
def Sel (Value : Type) (n : Nat) (R : Vector Value n) (is : List (Fin n)) (as : List Value) :
    Prop :=
  is.map (fun i => R[i]) = as

theorem sel_nil (Value : Type) (n : Nat) (R : Vector Value n) : Sel Value n R [] [] := rfl

theorem sel_cons (Value : Type) (m n : Nat) (R : Vector Value m) (R' : Vector Value n)
    (h : Pre Value m n R R') (i : Nat) (hi : i < m) (a : Value) (g : At Value n R' i a)
    (is : List (Fin m)) (as : List Value) (hs : Sel Value m R is as) :
    Sel Value m R (⟨i, hi⟩ :: is) (a :: as) := by
  unfold Sel at hs ⊢
  rw [List.map_cons, hs, read Value m n R R' h i hi a g]

/-- The size of the selected values, from the operands' (no evaluation of either list). -/
theorem sel_size (Value : Type) (n arity : Nat) (R : Vector Value n) (is : List (Fin n))
    (as : List Value) (h1 : is.toArray.size = arity) (h : Sel Value n R is as) :
    as.toArray.size = arity := by
  unfold Sel at h
  subst h
  simpa using h1

theorem select_eq (Value : Type) (n arity : Nat) (R : Vector Value n) (is : List (Fin n))
    (as : List Value) (h1 : is.toArray.size = arity) (h2 : as.toArray.size = arity)
    (h : Sel Value n R is as) :
    Values.select R ⟨is.toArray, h1⟩ = ⟨as.toArray, h2⟩ := by
  unfold Sel at h
  subst h
  rfl

section Block

variable (Op : Nat → Type) (Label Value Store : Type) (signature : Label → Nat) (results : Nat)
  (D : Dialect Op Value Store)

theorem run (P : Program Op Label signature results) (label : Label)
    (arguments : Vector Value (signature label)) (store : Store)
    (block : Block Op Label signature results (signature label))
    (t : Transfer Value Store Label signature results)
    (hb : P.blocks label = block) (h : block.eval D arguments store = t) :
    P.runBlock D ⟨label, arguments, store⟩ = t := by
  subst hb
  exact h

/-- A block reached through a definition: `block'` is what the definition unfolds to. -/
theorem unfold (n : Nat) (block block' : Block Op Label signature results n)
    (scope : Vector Value n) (store : Store) (t : Transfer Value Store Label signature results)
    (hb : block = block') (h : block'.eval D scope store = t) : block.eval D scope store = t := by
  subst hb
  exact h

theorem letOp (n arity : Nat) (op : Op arity) (operands : Vector (Fin n) arity)
    (next : Block Op Label signature results (n + 1)) (scope : Vector Value n)
    (store store' : Store) (sel : Vector Value arity) (v : Value)
    (t : Transfer Value Store Label signature results)
    (hsel : Values.select scope operands = sel) (hop : D.eval op sel store = some (v, store'))
    (hnext : next.eval D (scope.push v) store' = t) :
    (Block.letOp op operands next).eval D scope store = t := by
  rw [Block.eval_letOp_some hsel hop]
  exact hnext

theorem br (n : Nat) (target : Label) (arguments : Vector (Fin n) (signature target))
    (scope : Vector Value n) (store : Store) (sel : Vector Value (signature target))
    (hsel : Values.select scope arguments = sel) :
    (Block.terminate (results := results) (Op := Op) (Terminator.br ⟨target, arguments⟩)).eval D
        scope store = Transfer.jump ⟨target, sel, store⟩ := by
  subst hsel
  rfl

theorem condBr (n : Nat) (i : Nat) (hi : i < n) (target₁ : Label)
    (arguments₁ : Vector (Fin n) (signature target₁)) (target₂ : Label)
    (arguments₂ : Vector (Fin n) (signature target₂)) (scope : Vector Value n) (store : Store)
    (c : Value) (truth : Bool) (sel₁ : Vector Value (signature target₁))
    (sel₂ : Vector Value (signature target₂)) (hc : scope[(⟨i, hi⟩ : Fin n)] = c)
    (htruth : D.truth c = truth) (hsel₁ : Values.select scope arguments₁ = sel₁)
    (hsel₂ : Values.select scope arguments₂ = sel₂) :
    (Block.terminate (results := results) (Op := Op)
        (Terminator.condBr ⟨i, hi⟩ ⟨target₁, arguments₁⟩ ⟨target₂, arguments₂⟩)).eval D scope store =
      if truth = true then Transfer.jump ⟨target₁, sel₁, store⟩
      else Transfer.jump ⟨target₂, sel₂, store⟩ := by
  subst hsel₁ hsel₂ hc htruth
  rfl

theorem ret_none (n : Nat) (values : Vector (Fin n) results) (scope : Vector Value n)
    (store : Store) (sel : Vector Value results) (hsel : Values.select scope values = sel) :
    (Block.terminate (Op := Op) (Label := Label) (signature := signature)
        (Terminator.ret values none)).eval D scope store = Transfer.returned ⟨sel, none, store⟩ := by
  subst hsel
  rfl

theorem ret_some (n : Nat) (values : Vector (Fin n) results) (i : Nat) (hi : i < n)
    (scope : Vector Value n) (store : Store) (sel : Vector Value results) (tag : Value)
    (hsel : Values.select scope values = sel) (htag : scope[(⟨i, hi⟩ : Fin n)] = tag) :
    (Block.terminate (Op := Op) (Label := Label) (signature := signature)
        (Terminator.ret values (some ⟨i, hi⟩))).eval D scope store =
      Transfer.returned ⟨sel, some tag, store⟩ := by
  subst hsel htag
  rfl

theorem call_none (n size : Nat) (target : Label) (arguments : Vector (Fin n) (signature target))
    (cont : Label) (kept : Vector (Fin n) size) (arity : results + size = signature cont)
    (scope : Vector Value n) (store : Store) (sel : Vector Value (signature target))
    (selKept : Vector Value size) (hsel : Values.select scope arguments = sel)
    (hkept : Values.select scope kept = selKept) :
    (Block.terminate (Op := Op)
        (Terminator.call ⟨target, arguments⟩ ⟨cont, kept, arity, none⟩)).eval D scope store =
      Transfer.call ⟨target, sel, store⟩ ⟨cont, selKept, arity, none⟩ := by
  subst hsel hkept
  rfl

theorem call_some (n size : Nat) (target : Label) (arguments : Vector (Fin n) (signature target))
    (cont : Label) (kept : Vector (Fin n) size) (arity : results + size = signature cont)
    (i : Nat) (hi : i < n) (scope : Vector Value n) (store : Store)
    (sel : Vector Value (signature target)) (selKept : Vector Value size) (guard : Value)
    (hsel : Values.select scope arguments = sel) (hkept : Values.select scope kept = selKept)
    (hguard : scope[(⟨i, hi⟩ : Fin n)] = guard) :
    (Block.terminate (Op := Op)
        (Terminator.call ⟨target, arguments⟩ ⟨cont, kept, arity, some ⟨i, hi⟩⟩)).eval D scope store =
      Transfer.call ⟨target, sel, store⟩ ⟨cont, selKept, arity, some guard⟩ := by
  subst hsel hkept hguard
  rfl

/-! ### An operation in one step

`letOp` with the operands read, for operations of 0 to 3 operands: one application per operation.
The arguments that are the same along a block come first (the dialect, the final scope `R'`, the
transfer `t`), so that the proof binds each lemma applied to them once. What the operation
computes, `hop`, is for any proof of the operand vector's size, so that none is built. -/

theorem step0 (nN : Nat) (_R' : Vector Value nN) (t : Transfer Value Store Label signature results)
    (n : Nat) (op : Op 0) (hsz : (#[] : Array (Fin n)).size = 0)
    (next : Block Op Label signature results (n + 1)) (R : Vector Value n)
    (store store' : Store) (v : Value)
    (hop : ∀ h, D.eval op ⟨#[], h⟩ store = some (v, store'))
    (hnext : next.eval D (R.push v) store' = t) :
    (Block.letOp op ⟨#[], hsz⟩ next).eval D R store = t :=
  letOp Op Label Value Store signature results D n 0 op _ next R store store' ⟨#[], rfl⟩ v t
    (select_eq Value n 0 R [] [] hsz rfl (sel_nil Value n R)) (hop rfl) hnext

theorem step1 (nN : Nat) (R' : Vector Value nN) (t : Transfer Value Store Label signature results)
    (n : Nat) (op : Op 1) (i : Nat) (hi : i < n) (hsz : #[(⟨i, hi⟩ : Fin n)].size = 1)
    (next : Block Op Label signature results (n + 1)) (R : Vector Value n)
    (store store' : Store) (a v : Value) (hpre : Pre Value n nN R R')
    (ga : At Value nN R' i a)
    (hop : ∀ h, D.eval op ⟨#[a], h⟩ store = some (v, store'))
    (hnext : next.eval D (R.push v) store' = t) :
    (Block.letOp op ⟨#[⟨i, hi⟩], hsz⟩ next).eval D R store = t :=
  letOp Op Label Value Store signature results D n 1 op _ next R store store' ⟨#[a], rfl⟩ v t
    (select_eq Value n 1 R [_] [a] hsz rfl
      (sel_cons Value n nN R R' hpre i hi a ga _ _ (sel_nil Value n R)))
    (hop rfl) hnext

theorem step2 (nN : Nat) (R' : Vector Value nN) (t : Transfer Value Store Label signature results)
    (n : Nat) (op : Op 2) (i j : Nat) (hi : i < n) (hj : j < n)
    (hsz : #[(⟨i, hi⟩ : Fin n), ⟨j, hj⟩].size = 2)
    (next : Block Op Label signature results (n + 1)) (R : Vector Value n)
    (store store' : Store) (a b v : Value) (hpre : Pre Value n nN R R')
    (ga : At Value nN R' i a) (gb : At Value nN R' j b)
    (hop : ∀ h, D.eval op ⟨#[a, b], h⟩ store = some (v, store'))
    (hnext : next.eval D (R.push v) store' = t) :
    (Block.letOp op ⟨#[⟨i, hi⟩, ⟨j, hj⟩], hsz⟩ next).eval D R store = t :=
  letOp Op Label Value Store signature results D n 2 op _ next R store store' ⟨#[a, b], rfl⟩ v t
    (select_eq Value n 2 R [_, _] [a, b] hsz rfl
      (sel_cons Value n nN R R' hpre i hi a ga _ _
        (sel_cons Value n nN R R' hpre j hj b gb _ _ (sel_nil Value n R))))
    (hop rfl) hnext

theorem step3 (nN : Nat) (R' : Vector Value nN) (t : Transfer Value Store Label signature results)
    (n : Nat) (op : Op 3) (i j k : Nat) (hi : i < n) (hj : j < n) (hk : k < n)
    (hsz : #[(⟨i, hi⟩ : Fin n), ⟨j, hj⟩, ⟨k, hk⟩].size = 3)
    (next : Block Op Label signature results (n + 1)) (R : Vector Value n)
    (store store' : Store) (a b c v : Value) (hpre : Pre Value n nN R R')
    (ga : At Value nN R' i a) (gb : At Value nN R' j b) (gc : At Value nN R' k c)
    (hop : ∀ h, D.eval op ⟨#[a, b, c], h⟩ store = some (v, store'))
    (hnext : next.eval D (R.push v) store' = t) :
    (Block.letOp op ⟨#[⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩], hsz⟩ next).eval D R store = t :=
  letOp Op Label Value Store signature results D n 3 op _ next R store store' ⟨#[a, b, c], rfl⟩ v t
    (select_eq Value n 3 R [_, _, _] [a, b, c] hsz rfl
      (sel_cons Value n nN R R' hpre i hi a ga _ _
        (sel_cons Value n nN R R' hpre j hj b gb _ _
          (sel_cons Value n nN R R' hpre k hk c gc _ _ (sel_nil Value n R)))))
    (hop rfl) hnext

end Block

/-- `pre_of_push`, the final scope first. -/
theorem pre_step (Value : Type) (n : Nat) (R' : Vector Value n) (m : Nat) (R : Vector Value m)
    (v : Value) (h : Pre Value (m + 1) n (R.push v) R') : Pre Value m n R R' :=
  pre_of_push Value m n R v R' h

/-- `at_last`, the final scope first. -/
theorem at_step (Value : Type) (n : Nat) (R' : Vector Value n) (m : Nat) (R : Vector Value m)
    (v : Value) (h : Pre Value (m + 1) n (R.push v) R') : At Value n R' m v :=
  at_last Value m n R v R' h

end X86Proofs.Refine.NativeUir
