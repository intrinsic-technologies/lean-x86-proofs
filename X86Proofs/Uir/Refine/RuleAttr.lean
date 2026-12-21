import Lean

/-!
# The rules of `uir_align`: `@[uir_norm]`, `@[uir_align]`, `@[uir_rank]`

The native alignment (`Uir/Refine/Align.lean`) is driven by
lemmas. This module holds their registry and checks a lemma when it is tagged; the engine that
matches them and builds the proofs is in the native library only.

* **`@[uir_norm]`**, a *normalization rule*: `∀ xs, side conditions → lhs = rhs`, applied left to
  right wherever `lhs` matches, on both sides of an equation, before they are compared. It must be
  a first-order pattern (no variable applied to arguments, none under a binder), every variable
  must occur in `lhs`, and the rule must *lower the rank*: `lhs` must be greater than `rhs` in the
  lexicographic path order over every argument but an instance, the explicit ones first
  (`seenArgs`: those the normalizer rewrites, and those it reads only), by the ranks of the head
  symbols (`rankOf`: the core vocabulary lowest, the evaluator's forms above it, anything else, a
  machine's flag, on top). So no set of rules that is accepted rewrites for ever. The order is
  the ranks', which can change after a rule is tagged: a rank given in the module is refused if
  a rule tagged before it would no longer lower the rank, and two modules imported together can
  each be consistent and not together (one's rule, the other's rank), so the native alignment
  checks the whole set under the ranks in effect before it uses it (`checkSet`).
* **`@[uir_align]`**, a *pair rule*: `∀ xs, premises → f … = g …`, tried on a pair of terms of
  one value whose heads are `f` and `g` (either way round). A premise that is an equation between
  subterms is aligned in its turn, and the rule is applied only if the fingerprints say each
  holds: nothing is searched.
* **`attribute [uir_rank n] c`** gives the constant `c` the rank `n`, unless a normalization rule
  in scope would then no longer lower the rank.

A side condition, or a premise that is not an equation to align, is one of `a = b` between closed
terms, `a < b` and `a ≤ b` on natural numbers, and `IsLit n`: what the kernel evaluates. Lemmas
are stated without universe parameters, between values of a type in `Type`.
-/

namespace X86Proofs.UirRefine

/-- `n` is a numeral: as a rule's side condition, the rule applies only where the term matched
for `n` is a literal. It holds of anything. -/
def IsLit (_n : Nat) : Prop := True

namespace Rules

open Lean Meta

inductive Entry where
  | norm (decl : Name)
  | pair (decl : Name)
  | rank (c : Name) (r : Nat)
  deriving Inhabited

/-- The rules in scope, in the order they were tagged, and the ranks given by `@[uir_rank]`. -/
structure RuleSet where
  norm : Array Name := #[]
  pair : Array Name := #[]
  ranks : NameMap Nat := {}
  deriving Inhabited

def RuleSet.add (s : RuleSet) : Entry → RuleSet
  | .norm d => { s with norm := s.norm.push d }
  | .pair d => { s with pair := s.pair.push d }
  | .rank c r => { s with ranks := s.ranks.insert c r }

initialize ruleExt : SimplePersistentEnvExtension Entry RuleSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := RuleSet.add
    addImportedFn := fun ess => ess.foldl (fun s es => es.foldl RuleSet.add s) {}
  }

/-- The rank of a head symbol that has none given. -/
def defaultRank : Nat := 1000

/-- The ranks of the core vocabulary and of the evaluator's forms. Types and numerals are lowest;
then truth values, the vocabulary's words, arithmetic and logic on words, widths, subtraction,
shifts; then the evaluator's conversions between words, numbers and truth values. -/
def builtinRanks : List (Name × Nat) := [
  (``Nat, 0), (``Int, 0), (``Bool, 0), (``BitVec, 0), (``Bool.true, 1), (``Bool.false, 1), (``BitVec.allOnes, 2),
  (``and, 10), (``or, 11), (``not, 12), (``Bool.xor, 13), (``bne, 14), (``BEq.beq, 15),
  (`X86Proofs.UirRefine.bit, 20),
  (``Neg.neg, 30), (``HAdd.hAdd, 31), (``HMul.hMul, 32), (``Complement.complement, 33),
  (``HAnd.hAnd, 34), (``HOr.hOr, 35), (``HXor.hXor, 36),
  (``BitVec.msb, 40), (`X86Proofs.UirRefine.carry, 41), (`X86Proofs.UirRefine.borrow, 42),
  (`X86Proofs.UirRefine.mulHi, 43), (`X86Proofs.UirRefine.smulHi, 44),
  (``BitVec.setWidth, 50), (``BitVec.signExtend, 51), (``BitVec.zeroExtend, 52),
  (``BitVec.truncate, 53), (``HAppend.hAppend, 55), (``BitVec.ofNat, 58),
  (``HSub.hSub, 60),
  (``BitVec.rotateLeft, 70), (``BitVec.rotateRight, 71), (``HShiftLeft.hShiftLeft, 72),
  (``HShiftRight.hShiftRight, 73), (``BitVec.sshiftRight, 74), (``BitVec.extractLsb', 75),
  (``HDiv.hDiv, 76), (``HMod.hMod, 77), (``HPow.hPow, 5),
  (``BitVec.toNat, 81), (``BitVec.ofBool, 82), (``BitVec.ofInt, 83),
  (``Bool.toNat, 79), (``BitVec.toInt, 85), (``Nat.cast, 86), (``IntCast.intCast, 86),
  (``LE.le, 88), (``LT.lt, 88), (``Eq, 88), (``Ne, 88),
  (``Decidable.decide, 90), (``ite, 91), (``cond, 92)]

def builtinRankMap : NameMap Nat := builtinRanks.foldl (fun m (n, r) => m.insert n r) {}

def RuleSet.rankOf (s : RuleSet) (c : Name) : Nat :=
  (s.ranks.find? c).getD ((builtinRankMap.find? c).getD defaultRank)

/-- The binder infos of `type`'s binders, as written. -/
def binderInfos : Expr → Array BinderInfo → Array BinderInfo
  | .forallE _ _ b bi, bis => binderInfos b (bis.push bi)
  | _, bis => bis

/-- The arguments of an application of a constant of type `type` that the rules see, by position:
each binder of `type` as written (an argument past them is not seen) but an instance
(`[inst : C]`). In the order the path order compares them: the explicit ones, then the implicit
ones (a width or a type, which the explicit ones mostly fix). The path order reads exactly these
(`view`), and the native normalizer, which reads the same off the type, rewrites these only:
those that no later binder's type and not the result's type depends on. Another (a width, the
proposition of a `decide`) cannot be rewritten in place, and only a rule at the root reads it. -/
def seenArgs (type : Expr) : Array Nat :=
  let bis := binderInfos type #[]
  let ixs := Array.range bis.size
  ixs.filter (bis[·]!.isExplicit) ++
    ixs.filter fun i => !bis[i]!.isExplicit && !bis[i]!.isInstImplicit

/-- A term as the path order reads it: a pattern variable, or a head symbol and the arguments the
rules see (`seenArgs`). A numeral is a symbol of rank 0 with no argument. -/
inductive View where
  | var
  | sym (name : Name) (rank : Nat) (args : Array Expr)

def view (s : RuleSet) (vars : Array Expr) (e : Expr) : MetaM View := do
  let e := e.consumeMData
  if vars.contains e then return .var
  if e.isRawNatLit || e.nat?.isSome || e.isAppOfArity ``OfNat.ofNat 3 then return .sym `numeral 0 #[]
  match e with
  | .proj n i x => return .sym (n ++ Name.mkSimple s!"proj{i}") defaultRank #[x]
  | _ =>
    let some c := e.getAppFn.constName? | return .sym `opaque 0 #[]
    let seen := ((← getEnv).find? c).map (seenArgs ·.type) |>.getD #[]
    let args := e.getAppArgs
    return .sym c (s.rankOf c) (seen.filterMap (args[·]?))

/-- Whether the pattern variable `x` is `e` or occurs in an argument of `e` that the path order
reads (`view`): not in an instance, which the normalizer does not rewrite either. -/
partial def occursSeen (rs : RuleSet) (vars : Array Expr) (x e : Expr) : MetaM Bool := do
  match ← view rs vars e with
  | .var => return e.consumeMData == x
  | .sym _ _ args => args.anyM (occursSeen rs vars x)

/-- `s > t` in the lexicographic path order. -/
partial def lpoGt (rs : RuleSet) (vars : Array Expr) (s t : Expr) : MetaM Bool := do
  if s == t then return false
  match ← view rs vars t with
  | .var => occursSeen rs vars t s
  | .sym g rg ts =>
    match ← view rs vars s with
    | .var => return false
    | .sym f rf ss =>
      -- an argument of `s` that is `t` or above it
      for si in ss do
        if si == t || (← lpoGt rs vars si t) then return true
      if rf > rg then
        ts.allM (lpoGt rs vars s ·)
      else if f == g then
        unless ← ts.allM (lpoGt rs vars s ·) do return false
        -- the arguments, lexicographically
        for i in [0:min ss.size ts.size] do
          if ss[i]! == ts[i]! then continue
          return ← lpoGt rs vars ss[i]! ts[i]!
        return ss.size > ts.size
      else return false

/-- A rule's statement, read: its pattern variables, its premises, and the equation. -/
structure Parsed where
  vars : Array Expr
  premises : Array Expr
  ty : Expr
  lhs : Expr
  rhs : Expr

/-- Whether a premise is one the engine decides itself (not an equation to align): the kinds the
module's doc lists. -/
def sidePremise? (p : Expr) : Bool :=
  p.isAppOfArity ``IsLit 1 ||
  ((p.isAppOfArity ``LT.lt 4 || p.isAppOfArity ``LE.le 4) && (p.getArg! 0).isConstOf ``Nat) ||
  p.isAppOfArity ``Eq 3

def headName? (e : Expr) : Option Name :=
  match e.consumeMData with
  | .proj n i _ => some (n ++ Name.mkSimple s!"proj{i}")
  | e => e.getAppFn.constName?

/-- Read and check the statement of `decl` as a rule, and run `k` on it. -/
def withRule (decl : Name) (what : String) (k : Parsed → MetaM α) : MetaM α := do
  let info ← getConstInfo decl
  unless info.levelParams.isEmpty do
    throwError "{what}: `{decl}` has universe parameters; state the rule for types in `Type`"
  forallTelescope info.type fun xs body => do
    let some (ty, lhs, rhs) := body.eq?
      | throwError "{what}: the conclusion of `{decl}` is not an equation{indentExpr body}"
    unless (← whnf (← inferType ty)) == mkSort Level.one do
      throwError "{what}: `{decl}` is an equation between values of{indentExpr ty}\nwhich is not a type in `Type`"
    let mut vars := #[]
    let mut premises := #[]
    for x in xs do
      let t ← instantiateMVars (← inferType x)
      if ← isProp t then
        unless sidePremise? t do
          throwError "{what}: `{decl}` has a premise that is not an equation, `a < b` or `a ≤ b` on natural numbers, or `IsLit n`:{indentExpr t}"
        premises := premises.push t
      else vars := vars.push x
    -- first order: no variable applied, none under a binder
    for e in #[lhs, rhs] ++ premises do
      if let some bad := e.find? fun s => s.isApp && vars.contains s.getAppFn then
        throwError "{what}: `{decl}` is not a first-order pattern: a variable is applied to arguments in{indentExpr bad}"
      if let some bad := e.find? fun s => s.isBinding && (s.find? (vars.contains ·)).isSome then
        throwError "{what}: `{decl}` is not a first-order pattern: a variable occurs under a binder in{indentExpr bad}"
    k { vars, premises, ty, lhs, rhs }

/-- Whether the normalization rule `r` lowers the rank under the ranks of `rs`: `none` if it
does, else why not: what its two heads' ranks are, or which argument of its right-hand side is
not below its left-hand side. (It names constants, numbers and printed terms only: it is kept
across goals, `checkSet`.) -/
def orientation (rs : RuleSet) (r : Parsed) : MetaM (Option MessageData) := do
  if ← lpoGt rs r.vars r.lhs r.rhs then return none
  let rank (e : Expr) : MessageData := match headName? e with
    | some n => m!"`{n}` (rank {rs.rankOf n})"
    | none => m!"a variable or a numeral"
  let heads := m!"its left-hand side's head is {rank r.lhs} and its right-hand side's is {rank r.rhs}"
  -- the right-hand side's head is below the left-hand side's, and one of its arguments is not
  let (.sym _ rf _, .sym _ rg ts) := (← view rs r.vars r.lhs, ← view rs r.vars r.rhs)
    | return some heads
  unless rf > rg do return some heads
  for t in ts do
    unless ← lpoGt rs r.vars r.lhs t do
      return some m!"its right-hand side's head {rank r.rhs} is below its left-hand side's \
        {rank r.lhs}, but its argument `{(← ppExpr t).pretty 10000}` is not below the left-hand \
        side (the order reads every argument but an instance, an implicit one too)"
  return some heads

/-- What a normalization rule must do, said where one does not. -/
def towardsCore : MessageData :=
  m!"A normalization rule must rewrite towards the core vocabulary (every symbol of the \
    right-hand side of a lower rank than the left-hand side's head, or the same symbol on \
    smaller arguments); `attribute [uir_rank n] c` gives a constant its rank."

/-- The normalization rules among `rules` that do not lower the rank under the ranks of `rs`, each
with its line of the message (`orientation`). -/
def misoriented (rs : RuleSet) (rules : Array Name) : MetaM (Array (Name × MessageData)) := do
  let mut bad := #[]
  for decl in rules do
    if let some why ← withRule decl "uir_norm" (orientation rs) then bad := bad.push (decl, why)
  return bad

/-- The lines of a message, one rule each. -/
def ruleLines (bad : Array (Name × MessageData)) : MessageData :=
  MessageData.joinSep (bad.toList.map fun (d, why) => m!"`{d}`: {why}") Format.line

/-- Check `decl` as a normalization rule. -/
def checkNorm (decl : Name) : MetaM Unit :=
  withRule decl "uir_norm" fun r => do
    if (headName? r.lhs).isNone || vars_contains r then
      throwError "uir_norm: the left-hand side of `{decl}` must be an application of a constant:{indentExpr r.lhs}"
    for x in r.vars do
      unless (r.lhs.find? (· == x)).isSome do
        throwError "uir_norm: the variable `{x}` of `{decl}` does not occur in its left-hand side{indentExpr r.lhs}"
    if let some why ← orientation (ruleExt.getState (← getEnv)) r then
      throwError "uir_norm: `{decl}` does not lower the rank, so rewriting with it might not end: \
        {why}. {towardsCore}"
where
  vars_contains (r : Parsed) : Bool := r.vars.contains r.lhs

/-- Check the rank `n` of `c`: every normalization rule in scope that mentions `c` (the others do
not read its rank) still lowers the rank under it. -/
def checkRank (c : Name) (n : Nat) : MetaM Unit := do
  let env ← getEnv
  let rs := (ruleExt.getState env).add (.rank c n)
  let reads (d : Name) : Bool :=
    (env.find? d).any fun info => (info.type.find? (·.isConstOf c)).isSome
  let bad ← misoriented rs (rs.norm.filter reads)
  unless bad.isEmpty do
    throwError "uir_rank: with `{c}` at rank {n}, {if bad.size == 1 then m!"a normalization rule" else m!"normalization rules"} \
      would no longer lower the rank, and rewriting with {if bad.size == 1 then m!"it" else m!"them"} might not end:\
      {indentD (ruleLines bad)}\n{towardsCore}"

/-- Check `decl` as a pair rule. -/
def checkPair (decl : Name) : MetaM Unit :=
  withRule decl "uir_align" fun r => do
    if (headName? r.lhs).isNone || (headName? r.rhs).isNone || r.vars.contains r.lhs
        || r.vars.contains r.rhs then
      throwError "uir_align: both sides of `{decl}` must be applications of a constant (a pair rule is found by the two heads); a rule onto a variable or a numeral is a `@[uir_norm]` rule"
    for x in r.vars do
      unless (r.lhs.find? (· == x)).isSome || (r.rhs.find? (· == x)).isSome do
        throwError "uir_align: the variable `{x}` of `{decl}` occurs in neither side of its conclusion"

syntax (name := uir_norm) "uir_norm" : attr
syntax (name := uir_align) "uir_align" : attr
syntax (name := uir_rank) "uir_rank " num : attr

initialize registerBuiltinAttribute {
  name := `uir_norm
  descr := "a normalization rule of uir_align: `lhs = rhs`, applied left to right"
  applicationTime := .afterTypeChecking
  add := fun decl _ kind => do
    unless kind == .global do throwError "uir_norm: only as a global attribute"
    discard <| (checkNorm decl).run {} {}
    modifyEnv (ruleExt.addEntry · (.norm decl))
}

initialize registerBuiltinAttribute {
  name := `uir_align
  descr := "a pair rule of uir_align: `premises → f … = g …`, for two terms of one value"
  applicationTime := .afterTypeChecking
  add := fun decl _ kind => do
    unless kind == .global do throwError "uir_align: only as a global attribute"
    discard <| (checkPair decl).run {} {}
    modifyEnv (ruleExt.addEntry · (.pair decl))
}

initialize registerBuiltinAttribute {
  name := `uir_rank
  descr := "the rank of a constant in uir_align's normal form (the core vocabulary lowest)"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do throwError "uir_rank: only as a global attribute"
    let `(attr| uir_rank $n:num) := stx | throwError "uir_rank: expected a number"
    discard <| (checkRank decl n.getNat).run {} {}
    modifyEnv (ruleExt.addEntry · (.rank decl n.getNat))
}

/-- What the native alignment is given: a number that changes with the rule set (its rules and
the ranks they are ordered by), the number of normalization rules, and every rule as a constant
and its statement (the normalization rules first). -/
def tableFor (env : Environment) : Nat × Nat × Array Expr × Array Expr := Id.run do
  let rs := ruleExt.getState env
  let mut consts := #[]
  let mut types := #[]
  let mut h : UInt64 := 7
  for n in rs.norm ++ rs.pair do
    if let some info := env.find? n then
      consts := consts.push (mkConst n)
      types := types.push info.type
      h := mixHash h (mixHash (hash n) info.type.hash)
  h := mixHash h (hash rs.norm.size)
  for (c, r) in rs.ranks do
    h := mixHash h (mixHash (hash c) (hash r))
  return (h.toNat, rs.norm.size, consts, types)

/-- The rule sets checked (`checkSet`), by `tableFor`'s number: the message of those found wrong. -/
initialize checkedSets : IO.Ref (Std.HashMap Nat (Option MessageData)) ← IO.mkRef {}

/-- Check the rule set in scope, numbered `set` by `tableFor`, before the native alignment uses it:
every normalization rule lowers the rank under the ranks in effect. Each rule did when it was
tagged, and a rank given after it in its module is refused if it would not (`checkRank`); but a
rank and a rule from two modules that do not import each other are first together in a module
that imports both. Checked once a rule set. -/
def checkSet (set : Nat) : MetaM Unit := do
  let found ← match (← checkedSets.get)[set]? with
    | some found => pure found
    | none =>
      let rs := ruleExt.getState (← getEnv)
      let bad ← misoriented rs rs.norm
      let found := if bad.isEmpty then none else some m!"uir_align: \
        {if bad.size == 1 then m!"a normalization rule does" else m!"normalization rules do"} not \
        lower the rank under the ranks in effect, and normalizing with the rules might not end:\
        {indentD (ruleLines bad)}\nA rank given in one module and a rule tagged in another that \
        does not import it meet in a module that imports both. Give the constants ranks under \
        which every `@[uir_norm]` rule in scope rewrites towards the core vocabulary."
      checkedSets.modify (·.insert set found)
      pure found
  if let some msg := found then throwError msg

end Rules

end X86Proofs.UirRefine
