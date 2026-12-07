import X86Proofs.Core.BvKernel.Circuit
import Lean.Util.FoldConsts
import Lean.Elab.Tactic.BVDecide
import Lean.Meta.Tactic.BVDecide.Main
import Lean.Meta.Tactic.BVDecide.LRAT.Cert
import Lean.Meta.Tactic.BVDecide.External
import Lean.Meta.Tactic.BVDecide.Reflect.Basic
import Std.Sat.CNF.Dimacs

/-!
# `bv_kernel`: `bv_decide` with a proof the kernel checks

`bv_kernel` closes goals `bv_decide` closes (bit-vector and Boolean goals of fixed width, with
the hypotheses in the context): those over the operations `BvKernel/Circuit.lean` bit-blasts,
which are `bv_decide`'s but a shift by a variable, a division or a remainder that is not by a
literal power of two, `reverse`, `clz` and `cpop` (the tactic's docstring lists them). Its proof
uses only `propext`, `Classical.choice` and `Quot.sound`. The compiled certificate check in
`bv_decide` generates a `_native.bv_decide.ax_…` axiom. Here the certificate supplies the steps
of a proof term.

If the solver finds a satisfying assignment, the tactic reports the values of the reflected
input words as a possible counterexample, unverified against the goal. It also lists unknown
operations and terms and any hypotheses it left out.

It runs `bv_decide`'s own preprocessing and reflection (`bv_normalize`, then the goal as a
`BVLogicalExpr` to refute), then:

1. builds the expression's circuit as a `Bool` term `t` over the unknown bits, the one the kernel
   gets by evaluating `circuit assign e` (`circuit_eq`: it is `e.eval assign`);
2. gives each gate of `t` a name (a `let`) and a SAT variable, with the clauses of its truth table,
   each proved by `gate_clause` or `not_clause`;
3. asks the SAT solver (CaDiCaL, as `bv_decide`) to refute those clauses and `t = true`, and
   replays its LRAT certificate: each learned clause is a `let` whose proof follows the
   certificate's unit propagations (`unit`), the last one a proof of `False`.

The proof term binds each gate once, and each learned clause once, its proof one application per
literal of each clause its propagations use (`replay`): a clause of `k` literals used by `m`
steps is `m × k` applications, though the certificate names it `m` times. So the term's size is
the gates plus the literals the replay visits, not the certificate's length. Kernel checking time
also depends on how often evaluation reuses a gate reached through different shifts. This
eight-bit carry check prints the gate, clause and certificate step counts.

```lean
set_option trace.bv_kernel true in
example (x y : BitVec 8) : (x + y < x) = ((x.setWidth 9 + y.setWidth 9).msb = true) := by
  bv_kernel
```

The kernel checks a fresh theorem for the completed proof. `checked` audits its transitive
dependencies for unsafe or partial declarations and for axioms outside the three above.
For example, the kernel rejects a proof when preprocessing mistakes the addition of a local
instance for `BitVec` addition.
-/

namespace X86Proofs.BvKernel

open Lean Meta Elab Tactic

initialize registerTraceClass `bv_kernel
open Std.Tactic.BVDecide
open Lean.Meta.Tactic.BVDecide

/-! ### The circuit as an expression -/

/-- The builder of `Bool` terms under the assignment `assign`: what `evalBuilder assign` gives,
unfolded. -/
def exprBuilder (assign : Expr) : Builder Expr where
  atom p := mkApp2 (mkConst ``BVPred.eval) assign (toExpr p)
  const := toExpr
  not := mkApp (mkConst ``Bool.not)
  gate g x y := mkApp3 (mkConst ``Gate.eval) (toExpr g) x y

/-- The inputs of one full adder. Its carry is needed only if the next column is requested. -/
structure FullAdder where
  x : Wire Expr
  y : Wire Expr
  carry : Wire Expr

def FullAdder.sum (a : FullAdder) (o : Builder Expr) : Wire Expr :=
  Wire.gate o .xor a.x (Wire.gate o .xor a.y a.carry)

def FullAdder.carryOut (a : FullAdder) (o : Builder Expr) : Wire Expr :=
  Wire.gate o .or (Wire.gate o .and a.x a.y) (Wire.gate o .and (Wire.gate o .xor a.x a.y) a.carry)

/-- Most operations can be read at arbitrary indices. For a sum or product, `bits` is a
contiguous low prefix and `column` holds the adders at its highest bit, in partial-row order. -/
structure WordWires where
  bits : Std.TreeMap Nat (Wire Expr) := {}
  column : Array FullAdder := #[]

/-- The bits and quoted terms computed so far, the compiled formula nodes, and the operations
met that are not bit-blasted. -/
structure CompileState where
  words : Std.HashMap BVExpr.Cache.Key WordWires := {}
  quoted : Std.HashMap BVExpr.Cache.Key Expr := {}
  formulas : Std.HashMap Expr (Wire Expr) := {}
  atoms : Array String := #[]

abbrev CompileM := StateM CompileState

/-- The name reported for an operation whose bits are atoms. -/
private def atomName? {w : Nat} : BVExpr w → Option String
  | .bin _ .udiv _ => some "/"
  | .bin _ .umod _ => some "%"
  | .un .reverse _ => some "reverse"
  | .un .clz _ => some "clz"
  | .un .cpop _ => some "cpop"
  | .shiftLeft _ (.const _) | .shiftRight _ (.const _) => none
  | .shiftLeft .. => some "<<< by a variable"
  | .shiftRight .. => some ">>> by a variable"
  | .arithShiftRight .. => some "sshiftRight by a variable"
  | _ => none

/-- The term of a word's expression, as `toExpr` writes it, each word written once. `toExpr` goes
into both operands of every operation, so where an expression's words are shared (`s + s.rotateLeft
1`, taken again and again) it takes time exponential in the depth, and an atom's term has the
whole expression of the word it is a bit of. -/
partial def quote {w : Nat} (e : BVExpr w) : CompileM Expr := do
  let key : BVExpr.Cache.Key := ⟨w, e⟩
  if let some term := (← get).quoted[key]? then
    return term
  let nat := toExpr (α := Nat)
  let refl (n : Nat) := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (nat n)
  let term ← match w, e with
    | w, .var idx => pure <| mkApp2 (mkConst ``BVExpr.var) (nat w) (nat idx)
    | w, .const val => pure <| mkApp2 (mkConst ``BVExpr.const) (nat w) (toExpr val)
    | w, .bin lhs op rhs => do
      let lhs ← quote lhs
      let rhs ← quote rhs
      pure <| mkApp4 (mkConst ``BVExpr.bin) (nat w) lhs (toExpr op) rhs
    | w, .un op operand => do
      pure <| mkApp3 (mkConst ``BVExpr.un) (nat w) (toExpr op) (← quote operand)
    | w, .append (l := l) (r := r) lhs rhs _ => do
      let lhs ← quote lhs
      let rhs ← quote rhs
      pure <| mkApp6 (mkConst ``BVExpr.append) (nat l) (nat r) (nat w) lhs rhs (refl w)
    | w, .replicate (w := old) n inner _ => do
      pure <| mkApp5 (mkConst ``BVExpr.replicate) (nat old) (nat w) (nat n) (← quote inner)
        (refl w)
    | _, .extract (w := old) start len inner => do
      pure <| mkApp4 (mkConst ``BVExpr.extract) (nat old) (nat start) (nat len) (← quote inner)
    | _, .shiftLeft (m := m) (n := n) lhs rhs => do
      let lhs ← quote lhs
      let rhs ← quote rhs
      pure <| mkApp4 (mkConst ``BVExpr.shiftLeft) (nat m) (nat n) lhs rhs
    | _, .shiftRight (m := m) (n := n) lhs rhs => do
      let lhs ← quote lhs
      let rhs ← quote rhs
      pure <| mkApp4 (mkConst ``BVExpr.shiftRight) (nat m) (nat n) lhs rhs
    | _, .arithShiftRight (m := m) (n := n) lhs rhs => do
      let lhs ← quote lhs
      let rhs ← quote rhs
      pure <| mkApp4 (mkConst ``BVExpr.arithShiftRight) (nat m) (nat n) lhs rhs
  -- Quoting visits even the operands of an atom. Record nested operations here so diagnostics
  -- include them without compiling their circuits.
  if let some name := atomName? e then
    modify fun s => if s.atoms.contains name then s else { s with atoms := s.atoms.push name }
  modify fun s => { s with quoted := s.quoted.insert key term }
  return term

section Compile

variable (o : Builder Expr) (assign : Expr)

/-- Extend the low bits of a sum or product through `i`, reusing every column already built.
In product column `j` only rows 0 through `j` contribute. Each row adds one partial-product
bit and the carry from its adder in the previous column (zero for a new row). -/
private def arithmeticBit (key : BVExpr.Cache.Key) (cached : WordWires) (mul : Bool)
    (x y : Nat → CompileM (Wire Expr)) (i : Nat) : CompileM (Wire Expr) := do
  let mut wires := cached
  for j in [wires.bits.size:i + 1] do
    let carry (row : Nat) := (wires.column[row]?).elim (.const false) (·.carryOut o)
    let (v, column) ← if mul then do
        let mut v := Wire.gate o .and (← y 0) (← x j)
        let mut column := #[]
        for s in [1:j + 1] do
          let a : FullAdder := ⟨v, Wire.gate o .and (← y s) (← x (j - s)), carry (s - 1)⟩
          v := a.sum o
          column := column.push a
        pure (v, column)
      else do
        let a : FullAdder := ⟨← x j, ← y j, carry 0⟩
        pure (a.sum o, #[a])
    wires := { bits := wires.bits.insert j v, column }
  modify fun st => { st with words := st.words.insert key wires }
  return wires.bits[i]!

/-- Compile one bit, following wiring operations to the exact source index. Arithmetic also
requests the lower columns that supply its carries. Each word caches the bits already visited. -/
partial def bitWire {w : Nat} (e : BVExpr w) (i : Nat) : CompileM (Wire Expr) := do
  if i ≥ w then return .const false
  let key : BVExpr.Cache.Key := ⟨w, e⟩
  let cached := (← get).words.getD key {}
  if let some v := cached.bits[i]? then return v
  let save (v : Wire Expr) : CompileM (Wire Expr) := do
    let updated := { cached with bits := cached.bits.insert i v }
    modify fun st => { st with words := st.words.insert key updated }
    return v
  let atomBit : CompileM (Wire Expr) := do
    let term ← quote e
    save <| .pos <| mkApp2 (mkConst ``BVPred.eval) assign <|
      mkApp3 (mkConst ``BVPred.getLsbD) (toExpr w) term (toExpr i)
  match e with
  | .var _ => atomBit
  | .const v => save <| .const (v.getLsbD i)
  | .extract start _ x => save (← bitWire x (start + i))
  | .append (r := r) x y _ =>
    if i < r then save (← bitWire y i) else save (← bitWire x (i - r))
  | .replicate (w := n) _ x _ => save (← bitWire x (i % n))
  | .bin x op y =>
    let gate g := do save (Wire.gate o g (← bitWire x i) (← bitWire y i))
    match op with
    | .and => if absorbsBit false x y i then save (.const false) else gate .and
    | .or => if absorbsBit true x y i then save (.const true) else gate .or
    | .xor => gate .xor
    | .add | .mul => arithmeticBit o key cached (op == .mul) (bitWire x) (bitWire y) i
    | .udiv | .umod => atomBit
  | .un op x =>
    match op with
    | .not => save (← bitWire x i).flip
    | .rotateLeft n => save (← bitWire x ((w - n % w + i) % w))
    | .rotateRight n => save (← bitWire x ((n + i) % w))
    | .arithShiftRightConst s => save (← bitWire x (min (s + i) (w - 1)))
    | .reverse | .clz | .cpop => atomBit
  | .shiftLeft x (.const c) =>
    if i < c.toNat then save (.const false) else save (← bitWire x (i - c.toNat))
  | .shiftRight x (.const c) => save (← bitWire x (c.toNat + i))
  | .shiftLeft .. | .shiftRight .. | .arithShiftRight .. => atomBit

/-- Compile every bit of a word, from least to most significant. -/
def word {w : Nat} (e : BVExpr w) : CompileM (Array (Wire Expr)) :=
  (Array.range w).mapM (bitWire o assign e)

/-- A predicate's wire, as `pred` computes it. -/
def predWire : BVPred → CompileM (Wire Expr)
  | .getLsbD x i => bitWire o assign x i
  | .bin (w := w) x .eq y => do
    let mut q : Wire Expr := .const true
    for i in [:w] do
      q := Wire.gate o .and q (Wire.gate o .beq (← bitWire o assign x i) (← bitWire o assign y i))
    return q
  | .bin (w := w) x .ult y => do
    let mut c : Wire Expr := .const true
    for i in [:w] do
      let a : FullAdder := ⟨← bitWire o assign x i, (← bitWire o assign y i).flip, c⟩
      c := a.carryOut o
    return c.flip

/-- Argument `i` of the node `term?` of a formula's term, if it is an application of `node` to
`arity` arguments (`BoolExpr.gate BVPred g x y`, as the reflection writes a formula). -/
def nodeArg (term? : Option Expr) (node : Name) (arity i : Nat) : Option Expr :=
  term?.bind fun t => if t.isAppOfArity node arity then some (t.getArg! i) else none

/-- A formula's wire, as `formula` computes it. A formula is a tree whose nodes the reflection
shares, a node used twice being one object, and a traversal that goes into both uses visits it
twice: in a formula `pᵢ₊₁ = pᵢ ^^ (pᵢ && aᵢ₊₁)` the visits double at every level. So each node is
compiled once, found again by its term (`term?`: the reflection's term for the formula,
`ReflectionResult.expr`, which is built with it node for node, shared the same way, and hashed in
constant time). Without the term (or where it is not the node's) the node is compiled as it is
met. -/
def formulaWire (e : BVLogicalExpr) (term? : Option Expr) : CompileM (Wire Expr) := do
  if let some t := term? then
    if let some wire := (← get).formulas[t]? then
      return wire
  let wire ← match e with
    | .const b => pure (.const b)
    | .literal p => predWire o assign p
    | .not x =>
      let x ← formulaWire x (nodeArg term? ``BoolExpr.not 2 1)
      pure x.flip
    | .gate g x y =>
      let x ← formulaWire x (nodeArg term? ``BoolExpr.gate 4 2)
      let y ← formulaWire y (nodeArg term? ``BoolExpr.gate 4 3)
      pure (Wire.gate o g x y)
    | .ite c x y =>
      let c ← formulaWire c (nodeArg term? ``BoolExpr.ite 4 1)
      let x ← formulaWire x (nodeArg term? ``BoolExpr.ite 4 2)
      let y ← formulaWire y (nodeArg term? ``BoolExpr.ite 4 3)
      pure (Wire.gate o .or (Wire.gate o .and c x) (Wire.gate o .and c.flip y))
  if let some t := term? then
    modify fun s => { s with formulas := s.formulas.insert t wire }
  return wire

end Compile

/-! ### The refutation -/

/-- A clause, as DIMACS literals (variable `v` is `v + 1`, negated if negative), with its proof:
`False` from, for each literal in turn, a proof that it is false (`x = false` for the literal `x`,
`x = true` for its negation). -/
structure Clause where
  lits : Array Int
  proof : Expr
  deriving Inhabited

def mkLit (v : Nat) (positive : Bool) : Int :=
  if positive then ((v + 1 : Nat) : Int) else -((v + 1 : Nat) : Int)

def litVar (l : Int) : Nat := l.natAbs - 1

def litPositive (l : Int) : Bool := decide (0 < l)

def boolEq (x : Expr) (b : Bool) : Expr :=
  mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) x (toExpr b)

/-- A variable the refutation binds: a `let` (a gate, a learned clause) or, with no value, the
hypothesis that the circuit's output is `true`. -/
structure Bound where
  fvarId : FVarId
  name : Name
  type : Expr
  value? : Option Expr
  deriving Inhabited

structure ProofState where
  /-- The variables bound so far, outermost first: the gates, the hypothesis, the learned
  clauses. They are free variables until `bind` closes the proof over them. -/
  binders : Array Bound := #[]
  /-- Each SAT variable's `Bool` term: an atom, or a gate's `let` variable. -/
  vals : Array Expr := #[]
  vars : Std.HashMap Expr Nat := {}
  clauses : Array Clause := #[]

abbrev ProofM := StateRefT ProofState MetaM

def bindVar (name : Name) (type : Expr) (value? : Option Expr) : ProofM Expr := do
  let fvarId ← mkFreshFVarId
  modify fun s => { s with binders := s.binders.push ⟨fvarId, name, type, value?⟩ }
  return mkFVar fvarId

def letVar (name : Name) (type value : Expr) : ProofM Expr := bindVar name type (some value)

/-- `e`, under `depth` of the binders, with each of their variables (`level`: its position) the
bound variable it is there. One pass over `e`, whatever the number of binders. -/
partial def closeOver (level : Std.HashMap FVarId Nat) (depth : Nat) (e : Expr) : Expr :=
  if !e.hasFVar then e else
  match e with
  | .fvar id => match level[id]? with
    | some l => .bvar (depth - l - 1)
    | none => e
  | .app f a => .app (closeOver level depth f) (closeOver level depth a)
  | .lam n t b bi => .lam n (closeOver level depth t) (closeOver level (depth + 1) b) bi
  | .forallE n t b bi => .forallE n (closeOver level depth t) (closeOver level (depth + 1) b) bi
  | .letE n t v b nondep =>
    .letE n (closeOver level depth t) (closeOver level depth v) (closeOver level (depth + 1) b)
      nondep
  | .mdata d b => .mdata d (closeOver level depth b)
  | .proj n i b => .proj n i (closeOver level depth b)
  | _ => e

/-- The proof `body` of `False` closed over the binders: `let`s for the gates, then
`root x fun hroot => …` at the hypothesis, then `let`s for the learned clauses. -/
def bind (x body : Expr) : ProofM Expr := do
  let binders := (← get).binders
  let mut level : Std.HashMap FVarId Nat := Std.HashMap.emptyWithCapacity binders.size
  for h : i in [:binders.size] do
    level := level.insert binders[i].fvarId i
  let mut e := closeOver level binders.size body
  for k in [:binders.size] do
    let i := binders.size - 1 - k
    let b := binders[i]!
    match b.value? with
    | some v => e := .letE b.name (closeOver level i b.type) (closeOver level i v) e false
    | none =>
      e := mkApp2 (mkConst ``root) (closeOver level i x)
        (.lam b.name (closeOver level i b.type) e .default)
  return e

def addClause (lits : Array Int) (proof : Expr) : ProofM Unit :=
  modify fun s => { s with clauses := s.clauses.push ⟨lits, proof⟩ }

def newVar (val : Expr) : ProofM Nat := do
  let v := (← get).vals.size
  modify fun s => { s with vals := s.vals.push val }
  return v

def gateOfExpr (g : Expr) : MetaM Gate :=
  if g.isConstOf ``Gate.and then pure .and
  else if g.isConstOf ``Gate.or then pure .or
  else if g.isConstOf ``Gate.xor then pure .xor
  else if g.isConstOf ``Gate.beq then pure .beq
  else throwError "bv_kernel: unexpected gate {g}"

/-- The SAT variable of the `Bool` term `e` of `exprBuilder`: each distinct gate is named and gets
its truth table's clauses. -/
partial def encode (e : Expr) : ProofM Nat := do
  if let some v := (← get).vars[e]? then
    return v
  let v ← match_expr e with
    | Gate.eval g x y => do
      let i ← encode x
      let j ← encode y
      let a := (← get).vals[i]!
      let b := (← get).vals[j]!
      let gate ← gateOfExpr g
      let out ← letVar `g (mkConst ``Bool) (mkApp3 (mkConst ``Gate.eval) g a b)
      let v ← newVar out
      for l in [false, true] do
        for r in [false, true] do
          let rule := mkApp5 (mkConst ``gate_clause) g a b (toExpr l) (toExpr r)
          if i != j then
            addClause #[mkLit i !l, mkLit j !r, mkLit v (gate.eval l r)] rule
          else if l == r then
            addClause #[mkLit i !l, mkLit v (gate.eval l r)]
              (.lam `h (boolEq a l) (mkApp2 rule (.bvar 0) (.bvar 0)) .default)
      pure v
    | Bool.not x => do
      let i ← encode x
      let a := (← get).vals[i]!
      let out ← letVar `n (mkConst ``Bool) (mkApp (mkConst ``Bool.not) a)
      let v ← newVar out
      for l in [false, true] do
        addClause #[mkLit i !l, mkLit v !l] (mkApp2 (mkConst ``not_clause) a (toExpr l))
      pure v
    | _ => do
      let v ← newVar e
      if e.isConstOf ``Bool.true then
        addClause #[mkLit v true] (mkConst ``true_clause)
      else if e.isConstOf ``Bool.false then
        addClause #[mkLit v false] (mkConst ``false_clause)
      pure v
  modify fun s => { s with vars := s.vars.insert e v }
  return v

/-- The type of a proof of the clause `lits`. -/
def clauseType (vals : Array Expr) (lits : Array Int) : Expr :=
  lits.foldr (fun l t => .forallE `h (boolEq vals[litVar l]! !(litPositive l)) t .default)
    (mkConst ``False)

/-- The proof of a clause the certificate derives by unit propagation: with each literal of
`lits` false, the clauses `hints`, in order, each fix one more variable (`unit`), and the last is
false. -/
def replay (known : Std.HashMap Nat Clause) (lits : Array Int) (hints : Array Nat) :
    ProofM Expr := do
  let vals := (← get).vals
  let mut value : Std.HashMap Nat (Bool × Expr) := {}
  let mut hyps : Array (Expr × Expr) := #[]
  for l in lits do
    let h := mkFVar (← mkFreshFVarId)
    hyps := hyps.push (h, boolEq vals[litVar l]! !(litPositive l))
    value := value.insert (litVar l) (!(litPositive l), h)
  let mut units : Array (Expr × Expr × Expr) := #[]
  for hint in hints do
    let some clause := known[hint]?
      | throwError "bv_kernel: the certificate uses the unknown clause {hint}"
    let mut proof := clause.proof
    let mut free : Option (Nat × Bool × Expr) := none
    for l in clause.lits do
      match value[litVar l]? with
      | some (b, h) =>
        if b == litPositive l then
          throwError "bv_kernel: the certificate propagates the satisfied clause {hint}"
        proof := mkApp proof h
      | none =>
        if free.isSome then
          throwError "bv_kernel: the certificate propagates the clause {hint}, which is not unit"
        let h := mkFVar (← mkFreshFVarId)
        free := some (litVar l, litPositive l, h)
        proof := mkApp proof h
    match free with
    | some (v, b, h) =>
      let x := vals[v]!
      let u := mkFVar (← mkFreshFVarId)
      units := units.push (u, boolEq x b, mkApp3 (mkConst ``unit) x (toExpr b)
        (.lam `h (boolEq x !b) (proof.abstract #[h]) .default))
      value := value.insert v (b, u)
    | none =>
      -- bind the hypotheses, then the units, each term abstracted once over those before it
      let xs := hyps.map (·.1) ++ units.map (·.1)
      proof := proof.abstract xs
      for k in [:units.size] do
        let i := units.size - 1 - k
        let (_, type, val) := units[i]!
        proof := .letE `u type (val.abstractRange (hyps.size + i) xs) proof false
      for k in [:hyps.size] do
        let i := hyps.size - 1 - k
        proof := .lam `h hyps[i]!.2 proof .default
      return proof
  throwError "bv_kernel: a step of the certificate ends without a conflict"

/-- The atom's word and bit a SAT variable's term is, if it is one: `exprBuilder`'s atom of bit `i`
of variable `k`, `BVPred.eval assign (.getLsbD (.var k) i)`. -/
def atomBit? (e : Expr) : Option (Nat × Nat) := do
  guard (e.isAppOfArity ``BVPred.eval 2)
  let p := e.appArg!
  guard (p.isAppOfArity ``BVPred.getLsbD 3)
  let x := p.getArg! 1
  guard (x.isAppOfArity ``BVExpr.var 2)
  let k ← (x.getArg! 1).nat?
  let i ← (p.getArg! 2).nat?
  return (k, i)

/-- Strip the conversion by which reflection reads a Boolean, machine integer or enumeration
value as a word. For enumerations, check that the conversion was registered by preprocessing. -/
private def wordSource (env : Environment) (e : Expr) : Expr :=
  match_expr e with
  | BitVec.ofBool x => x
  | UInt8.toBitVec x => x
  | UInt16.toBitVec x => x
  | UInt32.toBitVec x => x
  | UInt64.toBitVec x => x
  | Int8.toBitVec x => x
  | Int16.toBitVec x => x
  | Int32.toBitVec x => x
  | Int64.toBitVec x => x
  | USize.toBitVec32 x _ => x
  | USize.toBitVec64 x _ => x
  | ISize.toBitVec32 x _ => x
  | ISize.toBitVec64 x _ => x
  | _ => match e with
    | .app (.const fn _) x => if (Normalize.enumToBitVecType? env fn).isSome then x else e
    | _ => e

/-- A variable or one of its fields, as opposed to an application read as an unknown word.
Strip the word conversion only for this classification. The assignment displays the term as read. -/
private def isVariableOrField (env : Environment) (word : Expr) : Bool :=
  go (wordSource env word)
where
  go : Expr → Bool
    | .fvar _ => true
    | .proj _ _ x => go x
    | .app f x =>
      match f.getAppFn.constName? >>= env.getProjectionFnInfo? with
      | some info => f.getAppNumArgs == info.numParams && go x
      | none => false
    | _ => false

/-- Read input words from the DIMACS assignment, filling unconstrained bits with zero. -/
def assignmentLines (words : Std.HashMap Nat (Nat × Expr × Bool))
    (vals : Array Expr) (model : Array (Bool × Nat)) : Array MessageData := Id.run do
  let truth : Std.HashMap Nat Bool := model.foldl (fun m (b, v) => m.insert v b) {}
  let mut values : Std.HashMap Nat Nat := {}
  for h : v in [:vals.size] do
    if let some (k, i) := atomBit? vals[v] then
      let bit := truth.getD (v + 1) false
      values := values.insert k (values.getD k 0 ||| (if bit then 1 <<< i else 0))
  let mut result := #[]
  for (k, value) in values.toArray.qsort (·.1 < ·.1) do
    if let some (w, e, false) := words[k]? then
      result := result.push m!"\n  {e} = {BitVec.ofNat w value}"
  return result

/-- Details of the abstraction for an unverified assignment. -/
structure Omitted where
  /-- The operations met that the circuit does not bit-blast: uninterpreted, each an unknown word
  whatever its operands. -/
  operations : Array String := #[]
  /-- The terms read as unknown words (neither a variable nor an operation `bv_decide` reads). -/
  terms : Array MessageData := #[]
  /-- The hypotheses not used: those `bv_kernel` clears (they quantify over values), and those
  `bv_decide`'s reflection does not read, first the ones that mention a variable of what it read.
  The goal's negation is one of the hypotheses (the goal is proved by refuting it), so a goal
  that is not read is here too. A hypothesis that mentions no variable read counts as well: the
  hypotheses may contradict each other without the words read, and the goal then holds. -/
  hypotheses : Array MessageData := #[]

/-- How many of the hypotheses not used an error lists. -/
def shownHypotheses : Nat := 12

/-- Explain which operations, terms and hypotheses were abstracted or left out. -/
def Omitted.explain (omitted : Omitted) (data : Bool) : MessageData :=
  let lines (xs : Array MessageData) := MessageData.joinSep xs.toList m!""
  let operations := if omitted.operations.isEmpty then m!"" else
    m!"\n- operations `bv_kernel` does not bit-blast, which may compute anything: \
      {", ".intercalate omitted.operations.toList}"
  let terms := if omitted.terms.isEmpty then m!"" else
    m!"\n- terms read as unknown words that may take any value; if the \
      {if data then "hypotheses depend" else "goal depends"} on what they are, unfold or rewrite \
      them first:{lines omitted.terms}"
  let more := omitted.hypotheses.size - shownHypotheses
  let hypotheses := if omitted.hypotheses.isEmpty then m!"" else
    m!"\n- hypotheses not used\
      {if data then "" else " (the goal's negation is one of the hypotheses)"}:\
      {lines (omitted.hypotheses.extract 0 shownHypotheses)}\
      {if more == 0 then m!"" else m!"{indentD m!"and {more} more"}"}"
  m!"{operations}{terms}{hypotheses}"

/-- The SAT solver's answer on the clauses `cnf`: an assignment of them, or the steps of its
certificate that there is none, with the format, the solver's mode and the trimming the
configuration asks for. The certificate's file is read once: `bv_decide`'s `runExternal` reads it
too, to hand it on as text (`LratCert.ofFile`), which the proof term has no use for. -/
def solve (ctx : TacticContext) (cnf : Std.Sat.CNF Nat) :
    MetaM (Except (Array (Bool × Nat)) (Array LRAT.IntAction)) := do
  let config := ctx.config
  let answer ← IO.FS.withTempFile fun handle path => do
    handle.putStr (← IO.lazyPure fun _ => cnf.dimacs)
    handle.flush
    External.satQuery ctx.solver path ctx.lratPath config.timeout config.binaryProofs
      config.solverMode
  match answer with
  | .sat assignment => return .error assignment
  | .unsat => return .ok (← LratCert.load ctx.lratPath config.trimProofs)

/-- Replay a refutation of `t = true` to prove `t = false` for the term built by `exprBuilder`.
On a SAT result, return the reflected input words with their assigned values. -/
def refute (ctx : TacticContext) (t : Expr) (words : Std.HashMap Nat (Nat × Expr × Bool) := {}) :
    ProofM (Except (Array MessageData) Expr) := do
  let root ← encode t
  let x := (← get).vals[root]!
  if x.isConstOf ``Bool.false then
    return .ok <| mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) x
  let hroot ← bindVar `hroot (boolEq x true) none
  addClause #[mkLit root true] (mkApp2 (mkConst ``root_clause) x hroot)
  let clauses := (← get).clauses
  let cnf : Std.Sat.CNF Nat :=
    ⟨clauses.map fun c => .ofLiterals (c.lits.toList.map fun l => (litVar l, litPositive l))⟩
  let certificate ← match ← solve ctx cnf with
    | .ok certificate => pure certificate
    | .error model => return .error (assignmentLines words (← get).vals model)
  trace[bv_kernel] "{(← get).binders.size - 1} gates, {clauses.size} clauses, {certificate.size} steps"
  let vals := (← get).vals
  let mut known : Std.HashMap Nat Clause := {}
  for h : i in [:clauses.size] do
    known := known.insert (i + 1) clauses[i]
  for action in certificate do
    match action with
    | .del _ => pure ()
    | .addRat .. => throwError "bv_kernel: the certificate has a step that is not a unit propagation"
    | .addRup id lits hints =>
      let proof ← replay known lits hints
      let c ← letVar `c (clauseType vals lits) proof
      known := known.insert id ⟨lits, c⟩
    | .addEmpty _ hints =>
      return .ok (← bind x (← replay known #[] hints))
  throwError "bv_kernel: the certificate does not derive the empty clause"

/-! ### The kernel's check, and what was read -/

/-- Audit the logical dependencies of the fresh theorem, including types, opaque bodies and
constructors. Lean gives a recursive `partial def` a safe opaque constant and a companion
definition marked partial. Check that marker on opaque constants as well as kernel safety flags. -/
private def checkDependencies (root : Name) : MetaM Unit := do
  let env := (← getEnv).toKernelEnv
  let mut pending := #[root]
  let mut seen : NameSet := {}
  let mut forbidden : NameSet := {}
  while let some name := pending.back? do
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name | throwError "bv_kernel: unknown proof dependency {name}"
    if info.isUnsafe then
      throwError "bv_kernel: the proof depends on unsafe declaration {.ofConstName name}"
    if info.isPartial || (info matches .opaqueInfo _) &&
        (env.find? (Compiler.mkUnsafeRecName name)).any (·.isPartial) then
      throwError "bv_kernel: the proof depends on partial declaration {.ofConstName name}"
    if info.isAxiom && ![``propext, ``Classical.choice, ``Quot.sound].contains name then
      forbidden := forbidden.insert name
    for dep in info.getUsedConstantsAsSet do
      pending := pending.push dep
  unless forbidden.isEmpty do
    let names := MessageData.andList (forbidden.toList.map MessageData.ofConstName)
    throwError "bv_kernel: the proof depends on forbidden axioms: {names}"

/-- Close over the local context and submit this exact proof as a fresh theorem. Expanding
local definitions avoids a redundant elaborator type check and includes their values in the
audit. A cached theorem for the same statement would bypass the check of this proof. -/
def checked (type value : Expr) (rejected : MessageData := m!"the kernel rejects the proof.") :
    MetaM Expr := do
  -- Sharing equal subterms lets the kernel find terms already checked by their address.
  let shared := ShareCommon.shareCommon' #[type, value]
  let closure ← Closure.mkValueTypeClosure shared[0]! shared[1]! (zetaDelta := true)
  if closure.exprArgs.any (·.hasExprMVar) then
    throwError "bv_kernel: the proof contains an unassigned metavariable"
  let name ← mkAuxDeclName (kind := `_proof)
  try
    withOptions (fun opts => Elab.async.set (debug.skipKernelTC.set opts false) false) do
      addDecl <| .thmDecl {
        name, levelParams := closure.levelParams.toList, type := closure.type, value := closure.value }
  catch e =>
    throwError "bv_kernel: {rejected}{indentD e.toMessageData}"
  checkDependencies name
  return mkAppN (mkConst name closure.levelArgs.toList) closure.exprArgs

/-- What was not read of the goal (`Omitted`), in the goal's context: `atoms` are the reflection's
variables, `unused` the hypotheses it does not read, `cleared` those `bv_kernel` cleared before it
and `operations` those the circuit does not bit-blast. -/
def leftOut (atoms : Std.HashMap Nat (Nat × Expr × Bool)) (unused : Array Normalize.Hyp)
    (cleared : Array MessageData) (operations : Array String) : MetaM Omitted := do
  let env ← getEnv
  let mut terms : Array MessageData := #[]
  let mut read : CollectFVars.State := {}
  for (_, (_, e, synthetic)) in atoms.toArray.qsort (·.1 < ·.1) do
    read := collectFVars read e
    if !synthetic && !isVariableOrField env e then
      terms := terms.push m!"{indentExpr e}"
  -- the hypotheses the reflection does not read: first those that mention one of those
  -- variables (a fact about a word of the goal that the refutation does without), then the others
  let mut hypotheses := cleared
  let unused := unused.qsort (toString ·.name < toString ·.name)
  for about in [true, false] do
    for hyp in unused do
      if hyp.type.hasAnyFVar read.fvarSet.contains == about then
        hypotheses := hypotheses.push m!"{indentD m!"{hyp.type} ({hyp.source})"}"
  return { operations, terms, hypotheses }

/-- Prove `e.Unsat` by replaying a refutation, or report the solver's assignment. -/
private def prover (ctx : TacticContext) (cleared : Array MessageData) (data : Bool)
    (goal : MVarId) (reflection : ReflectionResult) : LemmaM Unit := do
  let atoms ← ReifyM.atomsAssignmentMap
  let sat := reflection.satExpr
  let bool := mkConst ``Bool
  let result ← show MetaM _ from
      withLocalDeclD `assign (mkConst ``BVExpr.Assignment) fun assign => do
    let o := exprBuilder assign
    let (wire, compiled) := (formulaWire o assign sat.bvExpr sat.expr).run {}
    match ← (refute ctx (wire.read o) atoms).run' {} with
    | .error values => return Except.error (compiled.atoms, values)
    | .ok refutation =>
      let value := mkApp2 (mkConst ``BVLogicalExpr.eval) assign sat.expr
      let circuit := mkApp2 (mkConst ``circuit) assign sat.expr
      return .ok <| ← mkLambdaFVars #[assign] <|
        mkApp6 (mkConst ``Eq.trans [1]) bool value circuit (toExpr false)
          (mkApp4 (mkConst ``Eq.symm [1]) bool circuit value
            (mkApp2 (mkConst ``circuit_eq) sat.expr assign))
          refutation
  match result with
  | .ok proof =>
    goal.assign (← sat.proveFalse proof)
  | .error (operations, values) =>
    let omitted ← leftOut atoms reflection.unusedHypotheses.toArray cleared operations
    let assignment := if values.isEmpty then m!"\n  (no input word values)"
      else MessageData.joinSep values.toList m!""
    throwError "bv_kernel: the goal is not proved. SAT assignment (possible counterexample, \
      not verified against the goal):{assignment}{omitted.explain data}"

/-! ### Division by a power of two

The circuit has no divider. For a literal power of two, the tactic rewrites a quotient as a
shift and a remainder as a mask. It does so both on entry and on normalized hypotheses. -/

section Pow2

open Simp

/-- A remainder by a power of two is a mask, `m` the literal `n - 1`. -/
theorem umod_pow2 {w : Nat} (x : BitVec w) (n k m : Nat) (hn : n = 2 ^ k) (hm : m = n - 1)
    (hk : k < w) : x % BitVec.ofNat w n = x &&& BitVec.ofNat w m := by
  subst hn hm
  apply BitVec.eq_of_toNat_eq
  have h2 : 2 ^ k < 2 ^ w := Nat.pow_lt_pow_right (by decide) hk
  have h1 : 2 ^ k - 1 < 2 ^ w := by have := Nat.two_pow_pos k; omega
  rw [BitVec.toNat_umod, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h1, Nat.and_two_pow_sub_one_eq_mod]

/-- A quotient by a power of two is a shift. -/
theorem udiv_pow2 {w : Nat} (x : BitVec w) (n k : Nat) (hn : n = 2 ^ k) (hk : k < w) :
    x / BitVec.ofNat w n = x >>> k := by
  subst hn
  apply BitVec.eq_of_toNat_eq
  have h2 : 2 ^ k < 2 ^ w := Nat.pow_lt_pow_right (by decide) hk
  rw [BitVec.toNat_udiv, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2,
    Nat.shiftRight_eq_div_pow]

/-- The divisor `d`, if it is the literal `2 ^ k` of a width above `k`, with `k`. -/
def pow2Divisor? (d : Expr) : MetaM (Option (Nat × Nat × Nat)) := do
  let some ⟨w, v⟩ ← getBitVecValue? d | return none
  let n := v.toNat
  if n == 0 || n &&& (n - 1) != 0 then return none
  let k := n.log2
  if k < w then return some (w, n, k) else return none

/-- `n = m` at literals, by evaluation (`n` a literal, `m` an operation on literals). -/
def natRefl (n : Nat) : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (toExpr n)

/-- `k < w` at literals, decided. -/
def natLt (k w : Nat) : Expr :=
  mkApp3 (mkConst ``of_decide_eq_true) (mkApp2 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) |>.app (toExpr k) |>.app (toExpr w))
    (mkApp2 (mkConst ``Nat.decLt) (toExpr k) (toExpr w))
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))

/-- The shift or mask equation for this application. Check the instantiated left side as well
as the head and the numeral, since notation and literals can have local instances. -/
private def pow2Rewrite? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let some (isRemainder, x, d) := operands? e | return none
  let some (w, n, k) ← pow2Divisor? d | return none
  let proof := if isRemainder then
    mkAppN (mkConst ``umod_pow2)
      #[toExpr w, x, toExpr n, toExpr k, toExpr (n - 1), natRefl n, natRefl (n - 1), natLt k w]
    else mkAppN (mkConst ``udiv_pow2) #[toExpr w, x, toExpr n, toExpr k, natRefl n, natLt k w]
  let some (_, lhs, rhs) := (← inferType proof).eq? | return none
  unless ← withReducibleAndInstances (isDefEq lhs e) do return none
  return some (rhs, proof)
where
  operands? (e : Expr) : Option (Bool × Expr × Expr) :=
    match_expr e with
    | HMod.hMod _ _ _ _ x d => some (true, x, d)
    | HDiv.hDiv _ _ _ _ x d => some (false, x, d)
    | BitVec.umod _ x d => some (true, x, d)
    | BitVec.udiv _ x d => some (false, x, d)
    | _ => none

private def simpPow2 (e : Expr) : SimpM Step := do
  let some (rhs, proof) ← pow2Rewrite? e | return .continue
  return .visit { expr := rhs, proof? := proof }

/-- `x % d` for a literal power of two `d`: `x &&& (d - 1)`. -/
simproc_decl umodPow2 ((_ : BitVec _) % (_ : BitVec _)) := simpPow2

/-- `x / d` for a literal power of two `d`: `x >>> k`. -/
simproc_decl udivPow2 ((_ : BitVec _) / (_ : BitVec _)) := simpPow2

private def hasDivision (e : Expr) : Bool :=
  (e.find? fun t => t.isAppOf ``HMod.hMod || t.isAppOf ``HDiv.hDiv ||
    t.isAppOf ``BitVec.umod || t.isAppOf ``BitVec.udiv).isSome

/-- Integer conversion, let reduction and other normalization rules can expose either operand.
Work on the normalized hypotheses, including the negated goal. Feed new shifts and masks back
through the standard rewrite rules until neither pass changes a hypothesis. -/
private def normalizePow2 : Normalize.PreProcessM Bool := do
  unless (← Normalize.PreProcessM.getHyps).any (hasDivision ·.type) do return false
  let post : Sym.Simp.Simproc := fun e => do
    let some (rhs, proof) ← pow2Rewrite? e | return .rfl
    return .step (← Sym.share rhs) proof
  let pass : Normalize.Pass := { name := `pow2, run' := do
    let goal ← Normalize.PreProcessM.getTargetMVarId
    let config ← Normalize.PreProcessM.getConfig
    goal.withContext <| Normalize.PreProcessM.mapSimpHyps { post } { maxSteps := config.maxSteps } }
  Normalize.PreProcessM.resetDidChange
  if ← pass.run then return true
  unless ← Normalize.PreProcessM.didChange do return false
  Normalize.Pass.fixpointPipeline [Normalize.rewriteRulesPass, pass]

end Pow2

private def proveGoal (cfg : Lean.Elab.Tactic.BVDecide.BVDecideConfig) : TacticM Unit := do
  liftMetaTactic1 fun g => return (← g.intros).2
  let original ← getMainGoal
  let data ← original.withContext do return !(← Meta.isProp (← original.getType))
  -- The early simp can close a congruence even under a quantifier that reflection would omit.
  -- normalizePow2 handles operations or literal divisors first exposed by preprocessing.
  -- Inspect local definitions too: the divisor or the entire operation can be behind a let.
  let found ← withMainContext do
    if hasDivision (← instantiateMVars (← getMainTarget)) then return true
    for decl in ← getLCtx do
      unless decl.isImplementationDetail do
        if hasDivision (← instantiateMVars decl.type) then return true
        if let some value := decl.value? then
          if hasDivision (← instantiateMVars value) then return true
    return false
  if found then
    evalTactic (← `(tactic| try simp +zetaDelta only [BitVec.umod_eq, BitVec.udiv_eq,
      X86Proofs.BvKernel.umodPow2, X86Proofs.BvKernel.udivPow2] at *))
    if (← getUnsolvedGoals).isEmpty then return
  -- a hypothesis that quantifies over values is no bit-vector fact, and the preprocessing of
  -- `bv_decide` can fail on one: out of the way, and kept for the error if the goal is not
  -- proved (it may be what the goal follows from)
  let goal ← getMainGoal
  let (goal, cleared) ← goal.withContext do
    let mut g := goal
    let mut cleared : Array MessageData := #[]
    for decl in ← getLCtx do
      unless decl.isImplementationDetail do
        let type ← instantiateMVars decl.type
        if let .forallE _ domain _ _ := type.cleanupAnnotations then
          -- a fact, not a variable that is a function (`f : Nat → BitVec 8`)
          if (← Meta.isProp type) && !(← Meta.isProp domain) then
            let g' ← g.tryClear decl.fvarId
            if g' != g then
              cleared := cleared.push <| ← addMessageContext
                m!"{indentD m!"{type} (assumption {decl.userName}, quantified over values)"}"
            g := g'
    return (g, cleared)
  replaceMainGoal [goal]
  IO.FS.withTempFile fun _ lratFile => do
    let ctx ← TacticContext.new lratFile cfg
    liftMetaFinishingTactic fun g => g.withContext do
      -- For a data goal, refute the hypotheses to construct a term by False.elim.
      let main ← if data then g.exfalso else pure g
      let params ← Grind.mkDefaultParams {}
      Grind.GrindM.run (params := params) <|
        Normalize.PreProcessM.run' ctx.preProcessContext (.mvarIdTarget main) do
          unless ← Normalize.bvNormalize <||> normalizePow2 do
            let target ← Normalize.PreProcessM.getTargetMVarId
            let hyps ← Normalize.PreProcessM.getHyps
            if hyps.all (·.type.isConstOf ``True) then
              let omitted : Omitted := { hypotheses := cleared }
              throwError "bv_kernel: the goal is not proved. Normalization left no constraints.\
                {omitted.explain data}"
            ReifyM.run (hypotheses := hyps) (cfg := ctx.config) <| target.withContext do
              let reflection ← prependError m!"bv_kernel: the goal is not proved." <|
                withTraceNode `Meta.Tactic.bv (fun _ => return "Reflecting goal into BVLogicalExpr")
                  (reflectBV target)
              trace[Meta.Tactic.bv] "Reflected bv logical expression: {reflection.satExpr.bvExpr}"
              discard <| (prover ctx cleared data target reflection).run

/--
`bv_kernel` proves goals `bv_decide` proves, about `BitVec`s and `Bool`s of fixed widths (with
the hypotheses in the context), over the operations listed below, with a proof that depends on no
axiom but `propext`, `Classical.choice` and `Quot.sound`. When `bv_decide` checks a certificate
with compiled code, `#print axioms` on Lean 4.36 lists a generated axiom named
`<declaration>._native.bv_decide.ax_…`.

It bit-blasts `&&&`, `|||`, `^^^`, `~~~`, `+`, `-`, `*`, negation, `<<<`, `>>>` and `sshiftRight`
by a literal, `rotateLeft`, `rotateRight`, `extractLsb'`, `setWidth`, `signExtend`, `++`,
`replicate`, `getLsbD`, `=`, `≠`, `<`, `≤` (unsigned and signed) and the Boolean connectives, as
`bv_decide` does, and `/` and `%` by a literal power of two (a shift and a mask). Any other
division or remainder, a shift by a variable, `reverse`, `clz` and `cpop` are left uninterpreted:
the goal is proved only if it holds whatever they compute. The same goes for any term that is none
of these (an application of a function `bv_kernel` does not know, say): it is read as an unknown
word. Hypotheses that quantify over values (`∀ i : Nat, …`) are not used, nor are those
`bv_decide` does not read.

Values of an enumeration type (an inductive type of constants) are read as `bv_decide` reads them
(its option `enums`, on unless turned off): as words, by a conversion `T.enumToBitVec` that it
adds to the module with facts about it. Their names are private to the module, so modules that
each read `T` are imported together.

When the SAT solver finds an assignment, `bv_kernel` reports that the goal is not proved.
It prints the terms the circuit read and their bit-vector values, filling unread bits of a
reported word with zero. These terms include the word conversions of Booleans and fixed-width
integers. The assignment is a possible counterexample, unverified against the goal. An unknown
operation, an omitted hypothesis or a constraint in a variable's type can make it spurious.
The error lists operations and terms treated as unknown and hypotheses left out. If normalization
leaves no constraints, the tactic reports that directly. `bv_kernel` closes the main goal alone.

Taking the local hypotheses as given, the tactic submits the completed term, including
preprocessing, to the kernel as a fresh theorem before closing the goal. For a data goal the
theorem certifies the term as a witness of `Nonempty`, so the original term can still be used
in a computable definition. The theorem's type and proof must have no transitive dependency
on unsafe or partial declarations, and their
only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. A kernel rejection or a
failed dependency check raises a tactic error that `first | bv_kernel | …` can recover from.

Of `bv_decide`'s options, those of its preprocessing apply as they do there (it is run as is),
and so do those of the SAT solver and its certificate: `timeout`, `trimProofs`, `binaryProofs` and
`solverMode`. Two are errors. `graphviz` draws the circuit `bv_decide` builds, which `bv_kernel`
does not build. With `uf`, `bv_decide` asks the SAT solver again and again, each time with the
congruences of the unknown functions that the last assignment broke (`cegarRounds` of them at
most); `bv_kernel` asks it once, so the applications of an unknown function are unknown words with
nothing between them (`f (x + y)` and `f 3` differ even where `x + y = 3`), and `cegarRounds`
bounds nothing. The options are read first, so an option that is not one is an error whatever
closes the goal.

The proof is a term with a step per gate and per propagation of the SAT solver's certificate.
Multiplication of two variables is costly, as for any SAT-based method; keep such goals small or
use the ring lemmas of `BitVec`.

```lean
example (x y : BitVec 64) : (x ^^^ y) ^^^ y = x := by bv_kernel
example (x y : BitVec 32) (h : x < y) : x + 1 ≤ y := by bv_kernel
```
-/
syntax (name := bvKernel) "bv_kernel" Lean.Parser.Tactic.optConfig : tactic

@[tactic bvKernel] def evalBvKernel : Tactic := fun
  -- the main goal alone: once it is closed (by the divisions' rewriting, or at the end) the
  -- goals after it are not this tactic's
  | `(tactic| bv_kernel $cfg:optConfig) => focus do
    -- the options first, so that a wrong one is an error whatever closes the goal
    let cfg ← elabBVDecideConfig cfg
    -- the options of `bv_decide` that are neither its preprocessing's (run as is, below) nor the
    -- SAT solver's (`solve`): an error each, not ignored
    if cfg.graphviz then
      throwError "bv_kernel: `graphviz` draws the circuit `bv_decide` builds (its AIG), which \
        `bv_kernel` does not build"
    if cfg.uf then
      throwError "bv_kernel: with `uf`, `bv_decide` asks the SAT solver again and again, each time \
        with the congruences of the unknown functions that the last assignment broke \
        (`cegarRounds` of them at most), and `bv_kernel` asks it once: it does not replay those \
        rounds"
    let goal ← getMainGoal
    goal.withContext do
      let type ← instantiateMVars (← goal.getType)
      let main ← mkFreshExprSyntheticOpaqueMVar type
      replaceMainGoal [main.mvarId!]
      proveGoal cfg
      let value ← instantiateMVars main
      if ← Meta.isProp type then
        goal.assign (← checked type value)
      else
        -- A theorem can certify a data term as a witness of Nonempty. Keep the original term so
        -- a computable definition can still use it, including its introductions and False.elim.
        withoutModifyingEnv do
          discard <| checked (← mkAppM ``Nonempty #[type]) (← mkAppM ``Nonempty.intro #[value])
        goal.assign value
  | _ => throwUnsupportedSyntax

end X86Proofs.BvKernel
