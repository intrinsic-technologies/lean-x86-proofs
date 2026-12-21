import X86Proofs.CFG.EvalAttr
import X86Proofs.CFG.Lemma.IR

/-!
# Evaluating blocks: `cfg_eval` and `cfg_step`

A block of a literal program runs by unfolding: `Program.runBlock` picks the block of the location's
label, `Block.eval` applies each operation to the values it names and pushes the result, and the
terminator selects values for the target; `Program.step` applies the block's transfer to the
state's stack (a call pushes its frame, a return pops and resumes one). With `Values.select`
structural, `rfl` proves a step whose block ends in `br`, `call` or `ret`. These tactics do the
rest:

- `cfg_eval [defs]` (also `at h`): rewrites every `program.runBlock dialect location` and every
  `program.step dialect state` in the goal (or in `h`), and every `Block.eval dialect block scope
  store` of a block definition tagged `@[cfg_block]` (a lifted function's block at a placement,
  `b<k> π`), to what the block does:
  `.jump ⟨label, #v[…], store⟩`, `.call …`, `.returned ⟨#v[…], tag, store⟩` (for `step`:
  `.next ⟨…, stack⟩`, `.done …`, or the resumed frame), or, for a `condBr`,
  `if c = true then .jump … else .jump …` (for `step`: `if c = true then .next … else .next …`),
  where `c` is the condition's value as the dialect computes it (for example
  `below 16 t = true`). An operation that returns only if a condition holds
  (`if c then some … else none`, as the lifted IR's guards are) puts the rest of the block under
  `if c then … else .stuck`. Each `if`'s `Decidable` instance is of its condition as it reads
  (`reduceIteInstance`), so that `split` and `if_pos` match it. It looks the location's block up
  (`reduceRunBlock`), unfolding the program and the location's (or state's) definition, and the
  dialect and the functions it is made of only for a dialect of pure operations
  (`Dialect.ofPure eval truth` unfolds `eval` and `truth`), and `defs`; it rewrites with the simp
  set `cfg_eval`: the semantics, the simprocs that read literal vectors of values
  (`reduceSelect`, `reducePush`, `reduceGetElem`, `reduceGetElemFin`, `reduceToList`, which also
  read appended and cast vectors, as a resumed frame's arguments are),
  what a dialect adds (the lifted IR's, `Lift/Eval.lean`), and those of `simp`'s simprocs that
  decide a condition on literals or extend a literal (`reduceIte`, `reduceCtorEq`,
  `BitVec.reduceEq`, `BitVec.reduceSignExtend`, …, each computed literal a numeral; not
  `BitVec.isValue`, which rewrites the form of a literal that a lemma's pattern names). Nothing else
  is unfolded, so the values stay in terms of the dialect's functions (`roundState working k w`),
  and only the steps are rewritten, not the rest of the goal.
- `cfg_name_stores`: after `cfg_eval`, in `lhs = rhs`, names each store of the evaluated step `lhs`
  by a `let` at its head (`let mem₁ := memStore mem a v; …`), so that a step stating stores of
  words it loaded is of a size linear in its stores.
- `cfg_step [defs]`: closes `program.runBlock dialect location = rhs` (or `program.step … = rhs`):
  `defs` unfold in the whole goal (`rhs` may pick its location with a definition, as a `cursor`
  does), then `cfg_eval`, then `rfl`, or `split` on each condition (of the step and of `rhs`) and
  closes each case by `rfl` or by a contradiction between its conditions (`simp_all [defs]`,
  `omega`). A condition on a dialect function (`below 16 t = true`) and one on a proposition
  (`t < 16`) meet when `defs` unfold the function.
- `cfg_step [defs] at h`, for `h : program.runBlock dialect location = .jump next` (or `.returned`,
  or `program.step … = .next state`): evaluates `h`, splits its conditions, and substitutes in each
  case; cases with a different transfer close.

**A label's block.** `reduceRunBlock` looks the location's label up in the program at the head only
(`Eval.lookupBlock`): it unfolds the program, `match`es and the definitions tagged `@[cfg_block]`
(a group's blocks, `Label.G<k>.block`), and stops at a definition that is a block (`b_<label>`), so
a step costs its own block, never the program's other blocks. A block definition is unfolded only
if it is `@[cfg_block]` (a lifted block, of bounded length), `@[cfg_eval]` or
in `defs`; otherwise the step is left as `Block.eval dialect b_<label> arguments store`. `simp`
itself never unfolds the program or a block definition.

**A block, one operation at a time.** `cfg_eval` is `simp` with the set above, and the simproc
`reduceBlockEval` runs a block whose operations are literal (`Eval.evalBlock`): it simplifies each
operation's result on its own (`some (v, store')`, an `if … then some … else none`, or `none`), its
operands' values read off the values in scope, with their parts below a value's constructor and the
head of its fields, and of the store, as new locals put back after (`Eval.simpOperation`: no pattern
looks deeper, and matching one costs what it assigns), the values marked simplified so that `simp`
does not walk them again, and goes on with the next operation (`Block.eval_letOp_some`, `_ite`,
`_none`); the terminator last, by its case, its edges and continuation reduced to their fields
(`Terminator.eval_br`, …). So elaborating an operation costs the same wherever it is in the block:
its result is simplified once, never under the operations after it. The proof keeps the values in
scope as the block's arguments with each value pushed, and reads each operand from a fact about it
(`Eval.Facts`: a value through the pushes since it was last read, an argument through all of them at
once by `Values.Prefix`, an argument of a literal by `rfl`, once per position), so the kernel's cost
of an operation does not grow along the block either. The arguments need not be literal: a vector of
literal size that is not (a variable, or a part of an append) is read as `v[j]`.

`Values.select`, `Vector.push` and `getElem` read literal vectors off the list literal, or by
reducing the spine of the vector's list of elements with `whnfD`, never the elements themselves.
-/

namespace X86Proofs.CFG

-- `Transfer.next` by its cases, not unfolded: unfolded, it would be a `match` on the step's
-- transfer before `simp` evaluates the transfer, stuck on a `condBr`'s `if`; by its cases, the
-- evaluated transfer's `if` (a `condBr`'s, a guard's) is pushed out (`Transfer.next_ite`) and each
-- branch applied to the stack
attribute [cfg_eval] Program.step Block.eval Terminator.eval Edge.eval Cont.eval
  StackFrame.resume StackFrame.Accepts Dialect.ofPure Dialect.pureOp Option.map Transfer.next_jump
  Transfer.next_call Transfer.next_returned_nil Transfer.next_returned_cons Transfer.next_stuck
  Transfer.next_ite

open Lean Meta Simp Elab Tactic

namespace Eval

/-- Whether `e` is a vector literal `#v[…]`. -/
def isVectorLiteral (e : Expr) : Bool :=
  e.isAppOfArity ``Vector.mk 4 && e.appFn!.appArg!.isAppOfArity ``List.toArray 2

/-- The elements of a list literal `[a, b, …]`, read off the expression. -/
partial def listElements? (l : Expr) (acc : Array Expr := #[]) : Option (Array Expr) :=
  if l.isAppOfArity ``List.cons 3 then listElements? l.appArg! (acc.push l.appFn!.appArg!)
  else if l.isAppOfArity ``List.nil 1 then some acc
  else none

/-- Whether the list of elements of vector `v` is known: a vector literal, pushes onto one, a
`Values.select` with a literal operand vector, two such vectors appended, or one cast to another
size. -/
partial def hasLiteralSpine (v : Expr) : Bool :=
  isVectorLiteral v ||
    (v.isAppOfArity ``Vector.push 4 && hasLiteralSpine v.appFn!.appArg!) ||
    (v.isAppOf ``Values.select && hasLiteralSpine v.appArg!) ||
    (v.isAppOfArity ``HAppend.hAppend 6 && hasLiteralSpine v.appFn!.appArg! &&
      hasLiteralSpine v.appArg!) ||
    (v.isAppOfArity ``Vector.cast 5 && hasLiteralSpine v.appArg!)

/-- The elements of a vector whose list of elements is known (`hasLiteralSpine`): off the list
literals of a vector literal or an append of such, else by `whnfD` on the list's spine. The
elements are not evaluated. -/
partial def vectorElements? (v : Expr) : MetaM (Option (Array Expr)) := do
  if isVectorLiteral v then
    if let some elems := listElements? v.appFn!.appArg!.appArg! then
      return some (elems.map (·.headBeta))
  if v.isAppOfArity ``HAppend.hAppend 6 then
    if let some xs ← vectorElements? v.appFn!.appArg! then
      if let some ys ← vectorElements? v.appArg! then return some (xs ++ ys)
  unless hasLiteralSpine v do return none
  let l ← try mkAppM ``Vector.toList #[v] catch _ => return none
  go l #[]
where
  go (l : Expr) (acc : Array Expr) : MetaM (Option (Array Expr)) := do
    let l ← whnfD l
    match_expr l with
    | List.nil _ => return some acc
    | List.cons _ a t => go t (acc.push a.headBeta)
    | _ => return none

/-- The vector literal `#v[elems]` of type `Vector α n`. -/
def mkVectorLiteral (α n : Expr) (elems : Array Expr) : MetaM Expr := do
  let u ← getDecLevel α
  let list ← mkListLit α elems.toList
  let array := mkApp2 (mkConst ``List.toArray [u]) α list
  let size := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) n
  return mkApp4 (mkConst ``Vector.mk [u]) α n array size

/-- `e`, a vector, as a vector literal, if its list of elements is known. -/
def vectorLiteral? (e : Expr) : MetaM (Option Expr) := do
  if isVectorLiteral e then return none
  let ty ← whnfR (← inferType e)
  let_expr Vector α n ← ty | return none
  let some elems ← vectorElements? e | return none
  return some (← mkVectorLiteral α n elems)

/-- The value of an index into a vector, if it is a closed natural number: `%3` (`⟨3, _⟩`), a
numeral of `Fin n` (`3`, modulo `n`), `Fin.ofNat n 3`, `Fin.last n`, `3`, or arithmetic on
literals (`⟨16 + 3, _⟩`, a value of a block shape that numbers its scope from its parameter; left
unread, each value after it would repeat the vector it is read from). -/
def indexValue? (i : Expr) : MetaM (Option Nat) := do
  let i ← instantiateMVars i
  match_expr i with
  | Fin.mk _ v _ => evalNat v |>.run
  | Fin.last n => evalNat n |>.run
  | Fin.ofNat n _ k =>
    let some n ← (evalNat n).run | return none
    let some k ← (evalNat k).run | return none
    return if n = 0 then none else some (k % n)
  | OfNat.ofNat ty k _ =>
    let some k ← (evalNat k).run | return none
    match_expr ← whnfR ty with
    | Fin m =>
      let some m ← (evalNat (← whnfD m)).run | return none
      return if m = 0 then none else some (k % m)
    | _ => return some k
  | _ => evalNat i |>.run

/-- An element of a vector whose list of elements is known, at a literal index. -/
def getElem? (e : Expr) : MetaM (Option Expr) := do
  let_expr GetElem.getElem _ _ _ _ _ xs i _ ← e | return none
  let ty ← whnfR (← inferType xs)
  unless ty.isAppOfArity ``Vector 2 do return none
  let some k ← indexValue? i | return none
  let some elems ← vectorElements? xs | return none
  return elems[k]?

end Eval

/-- `scope.select operands` for literal `operands`: the vector literal of the selected
values. -/
dsimproc [cfg_eval] reduceSelect (Values.select _ _) := fun e => do
  let some e' ← Eval.vectorLiteral? e | return .continue
  return .visit e'

/-- `xs.push x` for a literal `xs`: a vector literal. -/
dsimproc [cfg_eval] reducePush (Vector.push _ _) := fun e => do
  let some e' ← Eval.vectorLiteral? e | return .continue
  return .visit e'

/-- `xs ++ ys` for literal `xs` and `ys`: a vector literal. -/
dsimproc [cfg_eval] reduceAppend ((_ : Vector _ _) ++ (_ : Vector _ _)) := fun e => do
  let some e' ← Eval.vectorLiteral? e | return .continue
  return .visit e'

/-- `xs.cast h` for a literal `xs`: a vector literal. -/
dsimproc [cfg_eval] reduceCast (Vector.cast _ _) := fun e => do
  let some e' ← Eval.vectorLiteral? e | return .continue
  return .visit e'

/-- `xs.toList` for a literal `xs`: a list literal. -/
dsimproc [cfg_eval] reduceToList (Vector.toList _) := fun e => do
  let_expr Vector.toList α _ xs ← e | return .continue
  let some elems ← Eval.vectorElements? xs | return .continue
  return .visit (← mkListLit α elems.toList)

/-- `xs[i]` for a literal `xs` and a literal natural index: the element. -/
dsimproc [cfg_eval] reduceGetElem ((_ : Vector _ _)[_]) := fun e => do
  let some e' ← Eval.getElem? e | return .continue
  return .visit e'

/-- `xs[i]` for a literal `xs` and a literal `Fin` index (a block's value `%k`): the
element. -/
dsimproc [cfg_eval] reduceGetElemFin ((_ : Vector _ _)[(_ : Fin _)]) := fun e => do
  let some e' ← Eval.getElem? e | return .continue
  return .visit e'

/-- An `if` (or `if h :`) whose `Decidable` instance is of its condition before the condition was
unfolded (a `condBr`'s `dialect.truth v = true`, now `(v != 0) = true` for a pure dialect): the
instance of the condition as it reads, synthesized and the same up to unfolding. `simp` does not
visit an instance, so the old one stays when the condition unfolds, and then `split`, `if_pos` and
`if_neg` do not match the `if` (at reducible transparency the instance's type is not the
condition's). -/
dsimproc [cfg_eval] reduceIteInstance (@ite _ _ _ _ _) := fun e => do
  unless e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5 do return .continue
  if e.hasLooseBVars then return .continue
  let args := e.getAppArgs
  let (c, inst) := (args[1]!, args[2]!)
  let some c' := (← inferType inst).app1? ``Decidable | return .continue
  if c' == c then return .continue
  let .some inst' ← trySynthInstance (mkApp (mkConst ``Decidable) c) | return .continue
  unless ← withDefault (isDefEq inst' inst) do return .continue
  return .done (mkAppN e.getAppFn (args.set! 2 inst'))

/-- `reduceIteInstance` for `if h : c then … else …`. -/
dsimproc [cfg_eval] reduceDIteInstance (@dite _ _ _ _ _) := reduceIteInstance

namespace Eval

/-- `e` reduced at its head, unfolding only reducible definitions, instances, `match`es, the
definitions in the simp set (`@[cfg_eval]`, `defs`, the step's location) and those tagged
`@[cfg_block]` (a lifted block, of bounded length, or a group's blocks). -/
def whnfEval (e : Expr) : SimpM Expr := do
  let thms ← Simp.getSimpTheorems
  let env ← getEnv
  withTransparency .default <| withCanUnfoldPred (fun cfg info => do
      if thms.isDeclToUnfold info.name || isMatcherCore env info.name ||
          cfgBlockAttr.hasTag env info.name then
        return true
      canUnfoldDefault { cfg with transparency := .instances } info) <|
    whnf e

/-- `program.blocks label` (`blocks`) at its head: unfolding the program (`program`, its
definition) and what `whnfEval` unfolds, down to the block, or to a definition that is a block
(`b_<label>`), which it does not unfold: looking a label up never unfolds another label's
block. -/
def lookupBlock (program : Option Name) (blocks : Expr) : SimpM Expr := do
  let thms ← Simp.getSimpTheorems
  let env ← getEnv
  withTransparency .default <| withCanUnfoldPred (fun cfg info => do
      if info.type.isAppOf ``Block then return false
      if program == some info.name || thms.isDeclToUnfold info.name ||
          isMatcherCore env info.name || cfgBlockAttr.hasTag env info.name then
        return true
      canUnfoldDefault { cfg with transparency := .instances } info) <|
    whnf blocks

/-- The definition `e` is an application of, if any. -/
def definitionHead? (e : Expr) : MetaM (Option Name) := do
  let .const name _ := e.getAppFn | return none
  let some (.defnInfo _) := (← getEnv).find? name | return none
  return some name

/-- How an operation ends, from its simplified result. -/
inductive OpResult where
  /-- `some (v, store)`: it returns `v`, and the store becomes `store`. -/
  | ok (v store : Expr)
  /-- `if cond then some (v, store) else none`, decided by `inst`. -/
  | guarded (cond inst v store : Expr)
  /-- `none`: it is stuck. -/
  | stuck

/-- How an operation ends, as its simplified result `r` states it, if it is one of the three. -/
def opResult? (r : Expr) : Option OpResult :=
  let pair? (o : Expr) : Option (Expr × Expr) :=
    if o.isAppOfArity ``Option.some 2 && o.appArg!.isAppOfArity ``Prod.mk 4 then
      some (o.appArg!.appFn!.appArg!, o.appArg!.appArg!)
    else none
  if let some (v, s) := pair? r then some (.ok v s)
  else if r.isAppOfArity ``Option.none 1 then some .stuck
  else if r.isAppOfArity ``ite 5 && r.appArg!.isAppOfArity ``Option.none 1 then
    let args := r.getAppArgs
    (pair? args[3]!).map fun (v, s) => .guarded args[1]! args[2]! v s
  else none

/-- Record `e` and its arguments as simplified, so that `simp` does not visit them again: a value
`evalBlock` pushed (already simplified with the operation that computed it), an argument, a store.
An operation reads its operands' structure (`⟨64, x⟩`) where a lemma's pattern asks for it, but not
their subterms, so its cost does not grow with the values it reads. -/
def markSimplified (e : Expr) : SimpM Unit :=
  modify fun s => (if e.isApp then e.getAppArgs.push e else #[e]).foldl (init := s) fun s x =>
    if s.cache.contains x then s
    else { s with cache := s.cache.insert x { expr := x }, dsimpCache := s.dsimpCache.insert x x }

/-- An operation `evalBlock` ran: its `letOp` (`n` values in scope, `arity`, `op`, `operands`,
`next`), the values in scope and store before it, its operands' values `args` and a proof that the
values in scope select them, a proof that `dialect.eval op args store` is its simplified result, and
the outcome. -/
structure Ran where
  n : Expr
  arity : Expr
  op : Expr
  operands : Expr
  next : Expr
  scope : Expr
  store : Expr
  args : Expr
  hargs : Expr
  proof : Expr
  result : OpResult

/-- A proof of `m ≤ j` on literals. -/
def leProof (m j : Nat) : Expr :=
  mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkNatLit m) (mkNatLit j)
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))

/-- A proof of `j < n` on literals. -/
def ltProof (j n : Nat) : Expr := leProof (j + 1) n

/-- The size of the vector `v`, if it reduces to a literal (as `signature label` does). -/
def vectorSize? (v : Expr) : MetaM (Option Nat) := do
  let_expr Vector _ n := ← whnfR (← inferType v) | return none
  if let some k ← (evalNat n).run then return some k
  (evalNat (← whnfD n)).run

/-- `v[j]`, for `v : Vector α n` of literal size `k`. -/
def elementAt (v : Expr) (j k : Nat) : MetaM Expr := do
  let_expr Vector α n := ← whnfR (← inferType v)
    | throwError "elementAt: not a vector{indentExpr v}"
  let u ← getDecLevel α
  let vector := mkApp2 (mkConst ``Vector [u]) α n
  let nat := mkConst ``Nat
  let valid := mkLambda `xs .default vector <| mkLambda `i .default nat <|
    mkApp4 (mkConst ``LT.lt [0]) nat (mkConst ``instLTNat) (mkBVar 0) n
  return mkAppN (mkConst ``GetElem.getElem [u, 0, u])
    #[vector, nat, α, valid, mkApp2 (mkConst ``Vector.instGetElemNatLt [u]) α n, v, mkNatLit j,
      ltProof j k]

/-- The values a block runs on, as `evalBlock` reads them: the elements of a vector whose list
of elements is known (`vectorElements?`), and, of a vector of literal size that is not (a variable,
or a part of an append), `v[0]`, `v[1]`, …, so that a block runs on arguments only partly known. -/
partial def valueElements? (v : Expr) : MetaM (Option (Array Expr)) := do
  if let some elems ← vectorElements? v then return some elems
  if v.isAppOfArity ``HAppend.hAppend 6 then
    let some xs ← valueElements? v.appFn!.appArg! | return none
    let some ys ← valueElements? v.appArg! | return none
    return some (xs ++ ys)
  let some k ← vectorSize? v | return none
  return some (← (List.range k).toArray.mapM (elementAt v · k))

/-- The values a block runs on and their elements (`valueElements?`): `scope` itself if
its elements are known, else `scope` simplified first (a resumed frame's arguments
`(values ++ kept).cast _` are a literal once the frame's definition unfolds). -/
def valuesOf? (scope : Expr) : SimpM (Option (Expr × Array Expr)) := do
  if let some elems ← vectorElements? scope then return some (scope, elems)
  let scope ← Simp.dsimp scope
  return (← valueElements? scope).map (scope, ·)

/-- A proof of `v[j] = x` for the values `v` a block runs on (`valueElements?`): through an
append by `Vector.getElem_append_left/right`, and for a vector literal or another vector by `rfl`
(the kernel reads a literal's list up to `j`; another vector's element is `v[j]`, or what its list's
spine reduces to). A literal of the step equations' arguments has at most 30 elements, so a read
costs at most that, not a reduction of the whole vector. -/
partial def literalRead (v : Expr) (j : Nat) : MetaM (Option Expr) := do
  let some n ← vectorSize? v | return none
  if v.isAppOfArity ``HAppend.hAppend 6 then
    let α := (← whnfR (← inferType v)).appFn!.appArg!
    let (xs, ys) := (v.appFn!.appArg!, v.appArg!)
    let some m ← vectorSize? xs | return none
    let k := n - m
    if j < m then
      let some h ← literalRead xs j | return none
      return some (← mkEqTrans (mkAppN (mkConst ``Vector.getElem_append_left [0])
        #[α, mkNatLit m, mkNatLit k, mkNatLit j, xs, ys, ltProof j m]) h)
    let some h ← literalRead ys (j - m) | return none
    return some (← mkEqTrans (mkAppN (mkConst ``Vector.getElem_append_right [0])
      #[α, mkNatLit m, mkNatLit k, mkNatLit j, xs, ys, ltProof j n, leProof m j]) h)
  if isVectorLiteral v then
    if let some x := (listElements? v.appFn!.appArg!.appArg!).bind (·[j]?) then
      return some (← mkEqRefl x.headBeta)
  return some (← mkEqRefl (← elementAt v j n))

/-- The values in scope of a block as `evalBlock` runs it, and facts about them: `R₀` (the block's
arguments, `n₀` of them) with each operation's value pushed (`regs[k]`, `sizes[k]` values, of
type `Values Value _`), `R₀.Prefix regs[k]` (`pre[k]`), and for each value read, the last fact
proved about it (`regs[k][j] = values[j]`, extended through later pushes when read again), so that
a read costs the pushes since the last read of the same value, not the number of values in scope. -/
structure Facts where
  Value : Expr
  values : Array Expr
  regs : Array Expr
  sizes : Array Nat
  pre : Array Expr
  args : Std.HashMap Nat Expr := {}
  facts : Std.HashMap Nat (Nat × Expr) := {}

/-- A proof of `regs[k][j] = values[j]`. -/
def Facts.read (F : Facts) (k j : Nat) : MetaM (Facts × Expr) := do
  let n₀ := F.sizes[0]!
  if j < n₀ then
    let (F, base) ← match F.args[j]? with
      | some b => pure (F, b)
      | none =>
        let b ← match ← literalRead F.regs[0]! j with
          | some b => pure b
          | none => mkEqRefl F.values[j]!
        pure ({ F with args := F.args.insert j b }, b)
    return (F, mkAppN (mkConst ``Values.Prefix.read)
      #[F.Value, mkNatLit n₀, mkNatLit F.sizes[k]!, F.regs[0]!, F.regs[k]!, F.pre[k]!, mkNatLit j,
        ltProof j n₀, ltProof j F.sizes[k]!, F.values[j]!, base])
  let (k₀, p₀) := F.facts[j]?.getD (j - n₀ + 1, mkAppN (mkConst ``Values.getElem_push_self)
    #[F.Value, mkNatLit j, F.regs[j - n₀]!, F.values[j]!])
  let mut p := p₀
  for t in [k₀:k] do
    p := mkAppN (mkConst ``Values.getElem_push_of_lt)
      #[F.Value, mkNatLit F.sizes[t]!, F.regs[t]!, F.values[F.sizes[t]!]!, F.values[j]!,
        mkNatLit j, ltProof j F.sizes[t]!, p]
  return ({ F with facts := F.facts.insert j (k, p) }, p)

/-- `regs[k].select operands = #v[values…]` for literal operand indices, from the reads' facts
(`Values.select_eq`): the selected values (a vector of size `size`, as the operation's type
states it, for the lemmas that match its value) and the proof. -/
def Facts.select (F : Facts) (k : Nat) (operands size : Expr) :
    MetaM (Option (Facts × Expr × Expr)) := do
  let some idx ← vectorElements? operands | return none
  let mut F := F
  let mut vals := #[]
  let mut proofs := #[]
  for i in idx do
    let some j ← indexValue? i | return none
    let some x := F.values[j]? | return none
    let (F', p) ← F.read k j
    F := F'
    vals := vals.push x
    proofs := proofs.push p
  let args ← mkVectorLiteral F.Value size vals
  let mut list ← mkEqRefl (mkApp (mkConst ``List.nil [0]) F.Value)
  for p in proofs.reverse do
    list ← mkCongr (← mkCongrArg (mkApp (mkConst ``List.cons [0]) F.Value) p) list
  let n := mkNatLit F.sizes[k]!
  return some (F, args, mkAppN (mkConst ``Values.select_eq)
    #[F.Value, n, size, F.regs[k]!, operands, args, list])

/-- `regs[k].select v = a` for the vector of indices `v` a terminator names (simplified to a literal
first, as an edge's `RegMap.args`), from the reads' facts. -/
def Facts.selectOf (F : Facts) (k : Nat) (v : Expr) : SimpM (Option (Facts × Expr × Expr)) := do
  let_expr Vector _ size := ← whnfR (← inferType v) | return none
  let r ← Simp.simp v
  let some (F, a, h) ← F.select k r.expr size | return none
  match r.proof? with
  | none => return some (F, a, h)
  | some p =>
    let select := mkApp4 (mkConst ``Values.select) F.Value (mkNatLit F.sizes[k]!) size F.regs[k]!
    return some (F, a, ← mkEqTrans (← mkCongrArg select p) h)

/-- `opt.map (regs[k][·]) = g` for an optional value (a call's guard, a return's tag). -/
def Facts.option (F : Facts) (k : Nat) (opt : Expr) : SimpM (Option (Facts × Expr)) := do
  let opt := (← Simp.simp opt).expr
  if opt.isAppOfArity ``Option.none 1 then
    return some (F, ← mkEqRefl (mkApp (mkConst ``Option.none [0]) F.Value))
  unless opt.isAppOfArity ``Option.some 2 do return none
  let some j ← indexValue? opt.appArg! | return none
  let (F, p) ← F.read k j
  return some (F, ← mkCongrArg (mkApp (mkConst ``Option.some [0]) F.Value) p)

/-- An edge's target and arguments, the edge reduced to `⟨target, arguments⟩`. -/
def edgeFields? (edge : Expr) : SimpM (Option (Expr × Expr)) := do
  let_expr Edge.mk _ _ _ target arguments := ← whnfEval edge | return none
  return some (target, arguments)

/-- A proof of a continuation's `arity` (`results + size = signature target`): `rfl` where the
two sides are the same literal (as for every lifted block), so that the frame names no auxiliary
proof of the block's definition, else `arity` itself. -/
def arityProof (arity : Expr) : MetaM Expr := do
  let some (_, lhs, rhs) := (← inferType arity).eq? | return arity
  if ← isDefEq lhs rhs then mkEqRefl lhs else return arity

/-- The parts of `e` `depth` levels down (`depth` 2: a value's constructor and the head of its
fields kept, as `⟨64, setWidth 64 _⟩`) that are applications to an application mentioning a local,
added to `parts` once each. An application only to locals and closed terms (`rsp - 24`) costs a
pattern little to match, and is kept so that it still folds with what the operation adds to it. -/
partial def deepParts (e : Expr) (depth : Nat) (parts : Std.HashMap Expr Nat × Array Expr) :
    Std.HashMap Expr Nat × Array Expr :=
  if !e.hasFVar || !e.isApp then parts
  else if depth = 0 then
    if parts.1.contains e || !e.getAppArgs.any (fun a => a.isApp && a.hasFVar) then parts
    else (parts.1.insert e parts.2.size, parts.2.push e)
  else e.getAppArgs.foldl (fun parts a => deepParts a (depth - 1) parts) parts

/-- `call`, an operation on the values `operands` and a store, simplified with the parts of the
values and the store two levels down (`deepParts`) as new locals, put back in the result and its
proof: no pattern of `cfg_eval` looks deeper into an operand than its constructor and the head of
its fields (`⟨64, setWidth 64 x⟩`, `.ofBool b`, `memStore m a v`), while matching a pattern assigns
its variables at a cost of the operand's size, so an operation costs the same whatever the size of
the values and the store it reads. -/
def simpOperation (call : Expr) (operands : Array Expr) : SimpM Simp.Result := do
  let (index, parts) := operands.foldl (fun parts o => deepParts o 2 parts) ({}, #[])
  if parts.isEmpty then return ← Simp.simp call
  let types ← parts.mapM fun p => inferType p
  withLocalDeclsDND (types.map (`part, ·)) fun fvars => do
    let call := call.replace fun e => index[e]?.map (fvars[·]!)
    let r ← Simp.simp call
    let back (e : Expr) : SimpM Expr := return (← instantiateMVars e).replaceFVars fvars parts
    return { expr := ← back r.expr, proof? := ← r.proof?.mapM back }

/-- The terminator's transfer on `regs[k]`, by its case (`Terminator.eval_br`, …), its edges and
continuation reduced to their fields so that the transfer names the target labels and the
continuation's fields themselves, from the facts of the values it reads, simplified: a proof of
`t.eval dialect regs[k] store = transfer`. -/
def evalTerminator (common : Array Expr) (F : Facts) (k : Nat) (n t store : Expr) :
    SimpM (Option Expr) := do
  let t ← whnfEval t
  let pre := common ++ #[n, F.regs[k]!, store]
  let pf? ← do
    if t.isAppOfArity ``Terminator.br 5 then
      let some (target, arguments) ← edgeFields? t.appArg! | pure none
      let some (_, a, h) ← F.selectOf k arguments | pure none
      pure (some (mkAppN (mkConst ``Terminator.eval_br) (pre ++ #[target, arguments, a, h])))
    else if t.isAppOfArity ``Terminator.condBr 7 then
      let args := t.getAppArgs
      let some j ← indexValue? args[4]! | pure none
      let some (t₁, arguments₁) ← edgeFields? args[5]! | pure none
      let some (t₂, arguments₂) ← edgeFields? args[6]! | pure none
      let (F, hc) ← F.read k j
      let some (F, a₁, h₁) ← F.selectOf k arguments₁ | pure none
      let some (_, a₂, h₂) ← F.selectOf k arguments₂ | pure none
      pure (some (mkAppN (mkConst ``Terminator.eval_condBr) (pre ++
        #[args[4]!, t₁, t₂, arguments₁, arguments₂, F.values[j]!, a₁, a₂, hc, h₁, h₂])))
    else if t.isAppOfArity ``Terminator.switchBr 6 || t.isAppOfArity ``Terminator.switchCall 7 then
      let args := t.getAppArgs
      let some j ← indexValue? args[4]! | pure none
      let (F, hx) ← F.read k j
      let fields := args.extract 4 args.size
      let eqn := if t.isAppOf ``Terminator.switchCall then ``Terminator.eval_switchCall
                 else ``Terminator.eval_switchBr
      pure (some (mkAppN (mkConst eqn) (pre ++ fields ++ #[F.values[j]!, hx])))
    else if t.isAppOfArity ``Terminator.call 6 then
      let args := t.getAppArgs
      let some (target, arguments) ← edgeFields? args[4]! | pure none
      let_expr Cont.mk _ _ _ _ size resume kept arity guard := ← whnfEval args[5]! | pure none
      let some (F, a, h) ← F.selectOf k arguments | pure none
      let some (F, values, hk) ← F.selectOf k kept | pure none
      let some (_, hg) ← F.option k guard | pure none
      let g := (← inferType hg).appArg!
      pure (some (mkAppN (mkConst ``Terminator.eval_call) (pre ++
        #[target, arguments, size, resume, kept, arity, guard, a, values, g, ← arityProof arity, h,
          hk, hg])))
    else if t.isAppOfArity ``Terminator.ret 6 then
      let args := t.getAppArgs
      let some (F, a, h) ← F.selectOf k args[4]! | pure none
      let some (_, hg) ← F.option k args[5]! | pure none
      let g := (← inferType hg).appArg!
      pure (some (mkAppN (mkConst ``Terminator.eval_ret) (pre ++ #[args[4]!, args[5]!, a, g, h, hg])))
    else if t.isAppOfArity ``Terminator.switch 6 then
      -- case by case from the last (`Terminator.switchCases_cons`), each key's value read
      let args := t.getAppArgs
      let some j ← indexValue? args[4]! | pure none
      let (F₀, hx) ← F.read k j
      let x := F.values[j]!
      let mut F := F₀
      let mut cells : Array (Expr × Expr) := #[]
      let mut l ← whnfEval args[5]!
      while l.isAppOfArity ``List.cons 3 do
        let rest ← whnfEval l.appArg!
        cells := cells.push (l.appFn!.appArg!, rest)
        l := rest
      if !l.isAppOfArity ``List.nil 1 then return none
      let mut h := mkAppN (mkConst ``Terminator.switchCases_nil) (pre ++ #[x])
      let mut T := (← inferType h).appArg!
      for (c, rest) in cells.reverse do
        let_expr Prod.mk _ _ key edge := ← whnfEval c | return none
        let some i ← indexValue? key | return none
        let some (target, arguments) ← edgeFields? edge | return none
        let (F', hk) ← F.read k i
        let some (F'', a, ha) ← F'.selectOf k arguments | return none
        F := F''
        h := mkAppN (mkConst ``Terminator.switchCases_cons)
          (pre ++ #[x, F.values[i]!, key, target, arguments, a, rest, T, hk, ha, h])
        let some (_, _, rhs) := (← inferType h).eq? | return none
        T := rhs
      pure (some (mkAppN (mkConst ``Terminator.eval_switch_cases)
        (pre ++ #[args[4]!, args[5]!, x, T, hx, h])))
    else pure none
  let some pf := pf? | return none
  let some (_, _, rhs) := (← inferType pf).eq? | return none
  let r ← Simp.simp rhs
  return some (← mkEqTrans pf (← r.getProof))

/-- `Block.eval dialect block scope store`, one operation at a time: each operation's result
(`dialect.eval op args store`, its operands' values read off the values in scope) simplified on its
own (`simpOperation`), its value pushed, the terminator's transfer last (`evalTerminator`). In the
proof the values in scope are the arguments with each value pushed, and each operand is read from a
fact about it (`Facts`), so that an operation costs the same to check wherever it is in the block.
An operation that returns only if `c` holds puts the rest under `if c then … else .stuck`, or is
`.stuck` with it when the rest is (`Block.eval_letOp_ite_stuck`). `none` unless the block unfolds to
a literal one (`whnfEval`), the arguments' size is literal (`valuesOf?`), and every operation's
operands are literal and its result `some (v, store')`, `if c then some (v, store') else none` or
`none`. -/
def evalBlock (e : Expr) : SimpM (Option Simp.Result) := do
  let_expr Block.eval Op Label Value Store signature results dialect _ block scope store ← e
    | return none
  let transfer ← inferType e
  let some (scope, elems0) ← valuesOf? (← whnfEval scope) | return none
  let store ← whnfEval store
  elems0.forM markSimplified
  markSimplified store
  let common := #[Op, Label, Value, Store, signature, results, dialect]
  let mut F : Facts := { Value, values := elems0, regs := #[scope], sizes := #[elems0.size],
                         pre := #[mkApp3 (mkConst ``Values.Prefix.refl) Value
                           (mkNatLit elems0.size) scope] }
  let mut store := store
  let mut block ← whnfEval block
  let mut ran : Array Ran := #[]
  let mut final? : Option Expr := none
  repeat
    let k := ran.size
    if block.isAppOfArity ``Block.letOp 9 then
      let a := block.getAppArgs
      let (n, arity, op, operands, next) := (a[4]!, a[5]!, a[6]!, a[7]!, a[8]!)
      let some (F', args, hargs) ← F.select k operands arity | return none
      F := F'
      let call := mkAppN (mkConst ``Dialect.eval) #[Op, Value, Store, dialect, arity, op, args, store]
      let r ← simpOperation call ((← vectorElements? args).getD #[] |>.push store)
      let some out := opResult? r.expr | return none
      ran := ran.push { n, arity, op, operands, next, scope := F.regs[k]!, store, args, hargs,
                        result := out, proof := ← r.getProof }
      match out with
      | .stuck => break
      | .ok v s | .guarded _ _ v s =>
        markSimplified v
        markSimplified s
        let size := F.sizes[k]!
        let regs := mkApp4 (mkConst ``Vector.push [0]) Value (mkNatLit size) F.regs[k]! v
        F := { F with values := F.values.push v, regs := F.regs.push regs,
                      sizes := F.sizes.push (size + 1),
                      pre := F.pre.push (mkAppN (mkConst ``Values.Prefix.push)
                        #[Value, mkNatLit elems0.size, mkNatLit size, scope, F.regs[k]!,
                          F.pre[k]!, v]) }
        store := s
        block ← whnfEval next
    else if block.isAppOfArity ``Block.terminate 6 then
      let a := block.getAppArgs
      let some pf ← evalTerminator common F k a[4]! a[5]! store | return none
      final? := some pf
      break
    else
      return none
  let lemmaArgs (x : Ran) : Array Expr :=
    common ++ #[x.n, x.arity, x.op, x.operands, x.next, x.scope, x.store, x.args]
  let stuck := mkAppN (mkConst ``Transfer.stuck) #[Value, Store, Label, signature, results]
  let (t0, proof0) ← match final?, ran.back? with
    | some pf, _ =>
      let some (_, _, t) := (← inferType pf).eq? | return none
      pure (t, pf)
    | none, some x =>
      ran := ran.pop
      pure (stuck, mkAppN (mkConst ``Block.eval_letOp_none) (lemmaArgs x ++ #[x.hargs, x.proof]))
    | none, none => return none
  let mut t := t0
  let mut proof := proof0
  for x in ran.reverse do
    match x.result with
    | .ok v s =>
      proof := mkAppN (mkConst ``Block.eval_letOp_some)
        (lemmaArgs x ++ #[v, s, t, x.hargs, x.proof, proof])
    | .guarded c inst v s =>
      if t.isAppOf ``Transfer.stuck then
        proof := mkAppN (mkConst ``Block.eval_letOp_ite_stuck)
          (lemmaArgs x ++ #[c, inst, v, s, x.hargs, x.proof, proof])
      else
        proof := mkAppN (mkConst ``Block.eval_letOp_ite)
          (lemmaArgs x ++ #[c, inst, v, s, t, x.hargs, x.proof, proof])
        t := mkApp5 (mkConst ``ite [1]) transfer c inst t stuck
    | .stuck => unreachable!
  return some { expr := t, proof? := some proof }

end Eval

/-- `program.runBlock dialect location`: the block of the location's label (`Eval.lookupBlock`,
which unfolds the program only to look the label up) on the location's arguments and store,
`Block.eval dialect block arguments store`. -/
dsimproc ↓ [cfg_eval] reduceRunBlock (Program.runBlock _ _ _) := fun e => do
  let_expr Program.runBlock Op Label Value Store signature results program dialect location ← e
    | return .continue
  let location ← Eval.whnfEval location
  let_expr Location.mk _ _ _ _ label arguments store := location | return .continue
  let blocks := mkAppN (mkConst ``Program.blocks) #[Op, Label, signature, results, program, label]
  let block ← Eval.lookupBlock (← Eval.definitionHead? program) blocks
  return .visit (mkAppN (mkConst ``Block.eval) #[Op, Label, Value, Store, signature, results,
    dialect, mkApp signature label, block, arguments, store])

/-- A block of a literal program, evaluated one operation at a time (`Eval.evalBlock`). -/
simproc ↓ [cfg_eval] reduceBlockEval (Block.eval _ _ _ _) := fun e => do
  let some r ← Eval.evalBlock e | return .continue
  return .done r

namespace Eval

/-- Whether `e` is `program.runBlock dialect location` or `program.step dialect state`. -/
def isProgramStep (e : Expr) : Bool :=
  e.isAppOfArity ``Program.runBlock 9 || e.isAppOfArity ``Program.step 9

/-- Whether `e` is a step `cfg_eval` evaluates: `program.runBlock dialect location`,
`program.step dialect state`, or `Block.eval dialect block scope store` of a block definition tagged
`@[cfg_block]` (a lifted function's block at a placement, `b<k> π`, `VM.Body`), which
`reduceBlockEval` unfolds and runs. -/
def isStep (env : Environment) (e : Expr) : Bool :=
  isProgramStep e ||
    (e.isAppOfArity ``Block.eval 11 && match (e.getArg! 8).getAppFn with
      | .const name _ => cfgBlockAttr.hasTag env name
      | _ => false)

/-- The definitions `cfg_eval` unfolds to run `program.runBlock dialect location` (or
`program.step dialect state`) besides the program, which `reduceRunBlock` unfolds to look the label
up: the location's (or state's) definition and, for a dialect of pure operations, the dialect and
the functions it is made of (`eval` and `truth` of `Dialect.ofPure eval truth`). Another dialect is
left folded: its `cfg_eval` lemmas evaluate its operations (as the lifted IR's, `Lift/Eval.lean`),
and a block left unevaluated reads `Block.eval dialect …`. -/
def stepDefinitions (step : Expr) : MetaM (Array Name) := do
  unless isProgramStep step do return #[]
  let args := step.getAppArgs
  let (dialect, location) := (args[7]!, args[8]!)
  let mut names := #[]
  if let some name ← definitionHead? location then names := names.push name
  let value := (← unfoldDefinition? dialect).getD dialect
  if value.isAppOf ``Dialect.ofPure then
    if let some name ← definitionHead? dialect then names := names.push name
    for arg in value.getAppArgs do
      if let some name ← definitionHead? arg.eta then names := names.push name
  return names

/-- Visit `e`, each subterm once however often it is shared (`seen`, whose lookups compare
expressions by their cached hashes, and a shared one by pointer), collecting the steps that mention
no bound variable (in order in `acc`). -/
partial def collectSteps (env : Environment) (e : Expr) :
    StateM (Std.HashSet Expr × Array Expr) Unit := do
  if (← get).1.contains e then return
  modify fun (seen, acc) => (seen.insert e, acc)
  if isStep env e && !e.hasLooseBVars then
    modify fun (seen, acc) => (seen, acc.push e)
    return
  match e with
  | .app f a => do collectSteps env f; collectSteps env a
  | .lam _ t b _ | .forallE _ t b _ => do collectSteps env t; collectSteps env b
  | .letE _ t v b _ => do collectSteps env t; collectSteps env v; collectSteps env b
  | .mdata _ b | .proj _ _ b => collectSteps env b
  | _ => return

/-- The steps `program.runBlock dialect location` and `program.step dialect state` in `e` that
mention no bound variable, each once. -/
def steps (env : Environment) (e : Expr) : Array Expr :=
  ((collectSteps env e).run ({}, #[])).2.2

/-- `e` with each occurrence of the closed subterm `s` (as it is written, as `steps` finds it)
abstracted as the loose bound variable 0: a traversal that visits each shared subterm once
(`Expr.replace`), where `kabstract` would visit `e` as a tree, which is exponential in the depth of
a term whose values are shared (a user IR's values in a goal that refinement evaluates). -/
def abstractClosed (e s : Expr) : MetaM Expr := do
  withLocalDeclD `x (← inferType s) fun x =>
    return (e.replace fun u => if u == s then some x else none).abstract #[x]

/-- Every step in `e` simplified with `ctx` and `simprocs`, plus the definitions of the step's
location and pure dialect (`stepDefinitions`), and only the steps: `e` rewritten, and a proof of the
rewrite. -/
def evalSteps (ctx : Simp.Context) (simprocs : SimprocsArray) (e : Expr) :
    MetaM (Option Simp.Result) := do
  let e ← instantiateMVars e
  let found := steps (← getEnv) e
  if found.isEmpty then return none
  let mut r : Simp.Result := { expr := e }
  for step in found do
    let mut theorems := ctx.simpTheorems
    let mut first := theorems[0]!
    for name in ← stepDefinitions step do
      first ← first.addDeclToUnfold name
    theorems := theorems.set! 0 first
    let (rs, _) ← Simp.main step (ctx.setSimpTheorems theorems)
      (methods := Simp.mkDefaultMethodsCore simprocs)
    let body ← abstractClosed r.expr step
    unless body.hasLooseBVars do continue
    let motive := mkLambda `x .default (← inferType step) body
    let proof? ← rs.proof?.mapM fun h => Meta.mkCongrArg motive h
    r ← r.mkEqTrans { expr := body.instantiate1 rs.expr, proof? }
  return some r

end Eval


/-- `cfg_eval [defs]` (also `at h`): every `program.runBlock dialect location` and
`program.step dialect state` evaluated to what its block does (`.jump`, `.call`, `.returned`,
`.next`, `.done`, an `if` on a `condBr`'s condition, an `if … then … else .stuck` on a guard),
looking the label's block up in the program, unfolding the location's definition, a pure dialect
and its functions, and `defs`. -/
syntax (name := cfgEval) "cfg_eval" (" [" Lean.Parser.Tactic.simpLemma,* "]")?
  (Lean.Parser.Tactic.location)? : tactic

elab_rules : tactic
  | `(tactic| cfg_eval $[[$ls,*]]? $[$loc]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    let stx ← `(tactic| simp only [cfg_eval, ↓reduceIte, ↓reduceDIte, reduceCtorEq, Nat.reduceDiv,
      Nat.reduceLeDiff, Nat.reduceEqDiff, BitVec.reduceEq, BitVec.reduceNe, BitVec.reduceToNat,
      BitVec.reduceSignExtend, BitVec.reduceSetWidth, $ls,*])
    let { ctx, simprocs, .. } ← mkSimpContext stx (eraseLocal := false)
    -- a lifted block of up to 200 instructions takes more `simp` steps than the default 100,000;
    -- a literal a simproc computes is a numeral (`216`), as literals are written, not `216#64`
    let ctx ← ctx.setConfig { ctx.config with maxSteps := 10000000, bitVecOfNat := false }
    withLocation (expandOptLocation (mkOptionalNode loc))
      (atLocal := fun fvarId => withMainContext do
        let some r ← Eval.evalSteps ctx simprocs (← fvarId.getType)
          | throwError "cfg_eval: no `Program.runBlock` or `Program.step` in the hypothesis"
        match ← applySimpResultToLocalDecl (← getMainGoal) fvarId r (mayCloseGoal := false) with
        | some (_, g) => replaceMainGoal [g]
        | none => replaceMainGoal [])
      (atTarget := withMainContext do
        let some r ← Eval.evalSteps ctx simprocs (← getMainTarget)
          | throwError "cfg_eval: no `Program.runBlock` or `Program.step` in the goal"
        replaceMainGoal [← applySimpResultToTarget (← getMainGoal) (← getMainTarget) r])
      (failed := fun _ =>
        throwError "cfg_eval: no `Program.runBlock` or `Program.step` to evaluate")

namespace Eval

/-- Select stores and fully applied operations named by `heads` in an evaluated transfer.
Visit the shared expression graph once, with operands before the applications using them. -/
partial def sharedTerms (σ : Expr) (heads : Array Name) (e : Expr) : MetaM (Array Expr) := do
  let rec visit (e : Expr) : StateT (Std.HashSet Expr × Array Expr) MetaM Unit := do
    if (← get).1.contains e || e.hasLooseBVars then return
    modify fun (seen, out) => (seen.insert e, out)
    match e with
    | .app f a =>
      visit f
      visit a
      let type ← inferType e
      if type == σ || (e.getAppFn.constName?.any heads.contains && !type.isForall) then
        modify fun (seen, out) => (seen, out.push e)
    | .letE _ t v b _ => visit t; visit v; visit b
    | .mdata _ b | .proj _ _ b => visit b
    | _ => pure ()
  return ((← (visit e).run ({}, #[])).2).2

/-- The stores in an evaluated transfer, in the order in which they were computed. -/
abbrev stores (σ e : Expr) : MetaM (Array Expr) := sharedTerms σ #[] e

/-- Bind each selected store or value once and refer to earlier bindings in every later
definition. This preserves the expression by definitional equality. -/
def nameStores (σ : Expr) (e : Expr) (heads : Array Name := #[]) : MetaM Expr := do
  let e := ShareCommon.shareCommon' e
  let terms ← Eval.sharedTerms σ heads e
  let rec go (i : Nat) (names : Std.HashMap Expr Expr) (xs : Array Expr) : MetaM Expr := do
    if h : i < terms.size then
      let s := terms[i]
      let type ← inferType s
      let stem := if type == σ then "mem" else "fp"
      let value := s.replace fun u => if u == s then none else names[u]?
      withLetDecl (.mkSimple s!"{stem}{(i + 1).toSubscriptString}") type value fun x =>
        go (i + 1) (names.insert s x) (xs.push x)
    else
      mkLetFVars xs (e.replace fun u => names[u]?)
  go 0 {} #[]

end Eval

/-- `cfg_name_stores`: in a goal `lhs = rhs` whose left side is a step's evaluated transfer (after
`cfg_eval`), each store the step computes named by a `let` at the head of `lhs`, inner ones first
(`let mem₁ := memStore mem a v; …`). The same term, so the goal is the same up to `let`s; a block
that stores what it loaded from the store before (`memStore m a (memLoad m b 64)`) would otherwise
double the printed size of its result at each such store.
`cfg_name_stores [addsSpec, addsFlags, mxOr]` also binds applications of those operations,
so the numerical destination and the sticky exception flags can share their inputs. -/
syntax "cfg_name_stores" (" [" ident,* "]")? : tactic

elab_rules : tactic
  | `(tactic| cfg_name_stores $[[$heads:ident,*]]?) => withMainContext do
    let ids := heads.map (·.getElems) |>.getD #[]
    let names ← ids.mapM fun id => realizeGlobalConstNoOverloadWithInfo id
    let g ← getMainGoal
    let some (_, lhs, rhs) := (← instantiateMVars (← g.getType)).eq?
      | throwError "cfg_name_stores: the goal is not an equation"
    let_expr Transfer _ σ _ _ _ := ← whnfR (← inferType lhs)
      | throwError "cfg_name_stores: the left side is not a transfer"
    replaceMainGoal [← g.replaceTargetDefEq (← mkEq (← Eval.nameStores σ lhs names) rhs)]

/-- Close a goal whose steps are evaluated: `rfl`, or split a condition and close each case
(recursively), or a contradiction between the conditions (`simp_all [defs]`, `omega`). -/
syntax "cfg_close" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| cfg_close $[[$ls,*]]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    `(tactic| first
      | rfl
      | (split <;> cfg_close [$ls,*])
      | (exfalso; simp_all [$ls,*]; done)
      | (exfalso; omega))

/-- `cfg_step [defs]`: close `program.runBlock dialect location = rhs` or `program.step dialect
state = rhs` (`defs` also unfold in `rhs`). `cfg_step [defs] at h`: evaluate `h : program.runBlock
dialect location = .jump next` (or `.returned output`, `program.step … = .next state`, …), split its
conditions and substitute in each case. -/
syntax "cfg_step" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (" at " ident)? : tactic

/-- Split `h : t = .jump next` (or `.returned`, `.next`, `.done`) on the conditions of `t` and
substitute. -/
syntax "cfg_invert " ident : tactic

macro_rules
  | `(tactic| cfg_invert $h) => `(tactic| first
      | cases $h:ident
      | (split at $h:ident <;> cfg_invert $h))

macro_rules
  | `(tactic| cfg_step $[[$ls,*]]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    `(tactic| (
      try dsimp only [$ls,*]
      cfg_eval [$ls,*]
      cfg_close [$ls,*]))
  | `(tactic| cfg_step $[[$ls,*]]? at $h) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    `(tactic| (
      cfg_eval [$ls,*] at $h:ident
      cfg_invert $h))

end X86Proofs.CFG
