import X86Proofs.Refine.Tactic
import X86Proofs.Refine.Lemma.Rotate
import X86Proofs.Uir.Refine.AlignLemma
import X86Proofs.Uir.Refine.Rules
import X86Proofs.Uir.Refine.Leaf

/-!
# Aligning a source-level value with a compiled one

An atom of a target relates a register to a UIR value: `machine = uir`, two bit-vector terms that
are equal and written differently. Against a UIR that mirrors the instructions the two sides
differ in a few places; against a **source-level** UIR they differ throughout: the compiler
regroups and reorders every sum and every exclusive or, shares other intermediate values, rotates
left where the source rotates right. `x86_refine`'s alignment (`Refine/Tactic.lean`, `align`; the
native `bv_align`) walks the two terms in step and fails at the first sum grouped another way (the
native one), or flattens whole chains, which on SHA-2's rounds are as long as the rounds are many.

`alignEq` aligns by **value**. Every subterm of both sides gets a fingerprint (`Sample`: its value
on two random assignments of the atoms, an operation the evaluator does not know a random function
of its operands' values), so that equal fingerprints mean equal values, almost surely, whatever the
shapes. Then, for two terms with one fingerprint:

* the same term: `Eq.refl`; two numerals of one value: `Eq.refl`;
* two applications of one associative and commutative operation (`+`, `^^^`, `&&&`, `|||`):
  their operands are matched by fingerprint, and where some have no partner, those that are the
  same operation are opened into their own operands, on either side, until every operand has one
  (`chain`). An operand whose value the other side computes somewhere (a round's working word, a
  word of the message schedule) is left closed while any other can be opened: it will be a
  partner once the other side's chain is opened as far. So a sum is opened exactly as far as the
  two sides group it differently, and no further. Each pair is aligned in turn, and the regrouping is proved once per shape by `ac_rfl` on
  variables (`skeletonProof`, recorded by shape: SHA-512's eighty rounds have a handful);
* two bitwise terms (`&&&`, `|||`, `^^^`, `~~~`; a sum of two conjunctions with no bit in common
  counts as their exclusive or): opened likewise until they have the same operands, and the
  identity between the two shapes proved bit by bit, once per shape (`bitwise`). This is SHA-2's
  `Ch`, which a compiler writes `(x ∧ y) + (¬x ∧ z)` or `((y ⊕ z) ∧ x) ⊕ z`, and `Maj`;
* two applications of one function: argument by argument (congruence);
* a rotate left by `k` against a rotate right by `w - k`.

A pair that no rule proves fails the alignment, and is reported (`trace.uir_align`, and the
tactic's log). Nothing is asked of a solver, and nothing is searched: each step is decided by the
fingerprints. It is registered with `x86_refine` (`Refine.Tactic.valueClosers`) for the goals of a
UIR run (`UirRefine.Active` in context).

**Natively** (`x86_refine.engine "native"`) the alignment is the *rule engine*
(the native tactic `uir_align`, called by
`nativeAlign`), which does more than this module's `align`. Both sides are first put in
a normal form over a small vocabulary (`Uir/Refine/Vocab.lean`: `bit`, `carry`, `borrow`, `msb`,
…) by the lemmas tagged `@[uir_norm]`; then aligned as above, with the lemmas tagged
`@[uir_align]` for two terms of different heads, a chain's regrouping proved by sorting both
sides' operands with the operation's lemmas instead of `ac_rfl`; and what is left goes to bounded
leaves: a truth table (`Uir/Refine/AlignLemma.lean`), a polynomial identity modulo `2 ^ w`, carry
arithmetic stated over its operands and proved here (`Uir/Refine/Leaf.lean`, `uir_leaf`). The
rules are lemmas (`Uir/Refine/RuleAttr.lean` checks one when it is tagged, `Uir/Refine/Rules.lean`
has the library's); the engine that matches them is in the native library only. What it does not
align is left as a goal, with its report in the tactic's log (`X86TAC_DEBUG`): the smallest pair of
equal values that no rule proved, and what was missing.

Without the native engine this module's `align` is the alignment, and the rules are not used
(its message says so where it fails).
-/

namespace X86Proofs.UirRefine

open Lean Meta Elab Tactic
open X86Proofs X86Proofs.Refine

/-- The alignment's steps, and the pair it fails at. -/
initialize registerTraceClass `uir_align

/-- Whether an atom's equation that the alignment does not close is left as a goal at once, the
closers of a whole equation (`bv_omega`, `ac_rfl`, `refine_arith`, `rfl`) not tried: for values
the alignment has no rule for (carries and borrows of multi-limb arithmetic), which the user closes
after `uir_refine`. Those closers do not return on such an equation of a few hundred nodes. -/
register_option uir_refine.leaveUnaligned : Bool := {
  defValue := false
  descr := "leave an atom's equation that uir_align does not close as a goal at once, without \
    trying the closers of a whole equation"
}

/-- A goal of a run of a UIR program under `Uir.dialect`: `uirStep` puts it in the context, and
the closers of this module act only where it is. -/
structure Active : Prop where
  intro ::

namespace Align

/-- A term's values on two random assignments. -/
abbrev Sample := UInt64 × UInt64

structure State where
  samples : Std.HashMap Expr Sample := {}
  memo : Std.HashMap (Expr × Expr) (Option Expr) := {}
  /-- A chain's shape ↦ the proof of its regrouping, closed over its operands. -/
  shapes : Std.HashMap String Expr := {}
  /-- The first pair of equal fingerprints that no rule proved. -/
  stuck : Option (Expr × Expr) := none
  /-- The first chains whose operands could not be matched: the operands of each side that have
  no partner on the other. -/
  unmatched : Option (Array Expr × Array Expr) := none
  /-- The fingerprints of every subterm of the left sides, and of the right sides, seen so far:
  an operand whose value the other side also computes somewhere is not opened while another
  can be (`chain`). -/
  leftFps : Std.HashSet UInt64 := {}
  rightFps : Std.HashSet UInt64 := {}
  seen : Std.HashSet Expr := {}
  chains : Nat := 0
  steps : Nat := 0
  /-- The native alignment's session for this run (`nativeAlign`), 0 before its first call: its
  own samples, pairs and fingerprints are kept in the native library under this number. -/
  native : Nat := 0

instance : Inhabited State := ⟨{}⟩

abbrev M := StateRefT State MetaM

def natLit? (e : Expr) : Option Nat := e.nat? <|> e.rawNatLit?

/-- The width `w` of the type `BitVec w`, a literal. -/
def widthOf? (ty : Expr) : Option Nat :=
  if ty.isAppOfArity ``BitVec 1 then natLit? ty.appArg! else none

def mask (w : Nat) (v : Nat) : UInt64 := (v % 2 ^ (min w 64)).toUInt64

def bvLit? (e : Expr) : Option (Nat × Nat) :=
  match_expr e with
  | OfNat.ofNat ty n _ => do
    let w ← widthOf? ty
    let v ← n.rawNatLit?
    return (w, v)
  | BitVec.ofNat w n => do return (← natLit? w, ← natLit? n)
  | _ => none

/-- The associative and commutative operations a chain is of. -/
def acOp? (e : Expr) : Option Name :=
  let f := e.getAppFn
  if e.getAppNumArgs == 6 && (widthOf? (e.getArg! 0)).isSome then
    match f.constName? with
    | some ``HAdd.hAdd => some ``HAdd.hAdd
    | some ``HXor.hXor => some ``HXor.hXor
    | some ``HAnd.hAnd => some ``HAnd.hAnd
    | some ``HOr.hOr => some ``HOr.hOr
    | _ => none
  else none

def rot (w : Nat) (x : UInt64) (k : Nat) (left : Bool) : UInt64 :=
  if w == 0 || w > 64 then x else
    let k := k % w
    let v := x.toNat
    let r := if left then (v <<< k ||| v >>> (w - k)) else (v >>> k ||| v <<< (w - k))
    mask w r

/-- A term's values on two random assignments of its atoms. Bit-vector arithmetic and logic, shifts
and rotations by numerals, `setWidth`, `extractLsb'`, `toNat` and numbers are computed; any other application is a
random function of its function and its arguments' values, so that two applications with equal
arguments have equal values. -/
partial def sample (e : Expr) : M Sample := do
  if let some s := (← get).samples[e]? then return s
  let s ← compute e
  modify fun st => { st with samples := st.samples.insert e s }
  return s
where
  both (f : UInt64 → UInt64 → UInt64) (a b : Sample) : Sample := (f a.1 b.1, f a.2 b.2)
  compute (e : Expr) : M Sample := do
    if let .mdata _ e' := e then return ← sample e'
    if let some (w, v) := bvLit? e then return (mask w v, mask w v)
    if let some v := natLit? e then return (v.toUInt64, v.toUInt64)
    let f := e.getAppFn
    let args := e.getAppArgs
    let fn := f.constName?.getD .anonymous
    let n := args.size
    if n == 6 && (fn == ``HAdd.hAdd || fn == ``HSub.hSub || fn == ``HMul.hMul || fn == ``HAnd.hAnd
        || fn == ``HOr.hOr || fn == ``HXor.hXor) then
      let w? := widthOf? args[0]!
      let isNat := args[0]!.isConstOf ``Nat
      if w?.isSome || isNat then
        let a ← sample args[4]!
        let b ← sample args[5]!
        let w := w?.getD 64
        let op : UInt64 → UInt64 → UInt64 :=
          if fn == ``HAdd.hAdd then fun x y => mask w (x.toNat + y.toNat)
          else if fn == ``HSub.hSub then fun x y =>
            if isNat then (x.toNat - y.toNat).toUInt64 else mask w (x.toNat + 2 ^ w - y.toNat)
          else if fn == ``HMul.hMul then fun x y => mask w (x.toNat * y.toNat)
          else if fn == ``HAnd.hAnd then fun x y => x &&& y
          else if fn == ``HOr.hOr then fun x y => x ||| y
          else fun x y => x ^^^ y
        return both op a b
      return ← other f args
    if n == 3 && fn == ``Complement.complement then
      let some w := widthOf? args[0]! | return ← other f args
      let a ← sample args[2]!
      let g (x : UInt64) := mask w (2 ^ w - 1 - x.toNat)
      return (g a.1, g a.2)
    if n == 6 && (fn == ``HShiftLeft.hShiftLeft || fn == ``HShiftRight.hShiftRight) then
      let (some w, some k) := (widthOf? args[0]!, natLit? args[5]!) | return ← other f args
      let a ← sample args[4]!
      let left := fn == ``HShiftLeft.hShiftLeft
      let g (x : UInt64) := if left then mask w (x.toNat <<< k) else mask w (x.toNat >>> k)
      return (g a.1, g a.2)
    if n == 3 && (fn == ``BitVec.rotateLeft || fn == ``BitVec.rotateRight) then
      let (some w, some k) := (natLit? args[0]!, natLit? args[2]!) | return ← other f args
      let a ← sample args[1]!
      let left := fn == ``BitVec.rotateLeft
      return (rot w a.1 k left, rot w a.2 k left)
    if n == 3 && fn == ``BitVec.setWidth then
      let some v := natLit? args[1]! | return ← other f args
      let a ← sample args[2]!
      return (mask v a.1.toNat, mask v a.2.toNat)
    if n == 4 && fn == ``BitVec.extractLsb' then
      let (some lo, some len) := (natLit? args[1]!, natLit? args[2]!) | return ← other f args
      let a ← sample args[3]!
      return (mask len (a.1.toNat >>> lo), mask len (a.2.toNat >>> lo))
    if n == 2 && fn == ``BitVec.toNat then return ← sample args[1]!
    other f args
  /-- An application the evaluator does not know, or a variable: within the width of its type
  (a variable of 32 bits against a term that is computed, `~~~(~~~x &&& ~~~y)` against
  `x ||| y`). -/
  other (f : Expr) (args : Array Expr) : M Sample := do
    let s ← otherRaw f args
    let e := mkAppN f args
    if e.isSort || e.isLambda || e.isForall then return s
    let w? ← try pure (widthOf? (← whnfR (← inferType e))) catch _ => pure none
    match w? with
    | some w => return (mask w s.1.toNat, mask w s.2.toNat)
    | none => return s
  /-- A random function of the arguments' values. -/
  otherRaw (f : Expr) (args : Array Expr) : M Sample := do
    let mut s : Sample := (f.hash, f.hash + 77)
    let mix (h : UInt64) (s : Sample) : Sample := (mixHash h s.1, mixHash (h + 1) s.2)
    for a in args do
      -- types, instances and proofs by their terms; values by their values
      let v ← if a.isSort || a.isConst || a.isLambda || a.isForall then pure (a.hash, a.hash)
        else sample a
      s := (mixHash s.1 v.1, mixHash s.2 v.2)
    if args.isEmpty then
      match f with
      | .proj _ i x =>
        let v ← sample x
        s := mix (hash i) v
      | _ => s := (f.hash, mixHash f.hash 5)
    return s

def fp (e : Expr) : M UInt64 := do
  let s ← sample e
  return mixHash s.1 s.2

/-- A chain's shape: its operands, numbered, under its operation. -/
inductive Shape where
  | leaf (i : Nat)
  | node (l r : Shape)
  deriving Inhabited

/-- `r` inside `x` and `s` inside its complement have no bit in common. -/
theorem disjoint_of {w : Nat} {r s : BitVec w} (x : BitVec w) (hr : r &&& x = r)
    (hs : s &&& ~~~x = s) : r &&& s = 0#w := by
  rw [← hr, ← hs]
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
  cases r[i] <;> cases s[i] <;> cases x[i] <;> rfl

theorem and_inside_left {w : Nat} (t y : BitVec w) : (t &&& y) &&& t = t &&& y := by
  ext i hi
  simp only [BitVec.getElem_and]
  cases t[i] <;> cases y[i] <;> rfl

theorem and_inside_right {w : Nat} (y t : BitVec w) : (y &&& t) &&& t = y &&& t := by
  ext i hi
  simp only [BitVec.getElem_and]
  cases t[i] <;> cases y[i] <;> rfl

theorem and_zero_comm {w : Nat} (s r : BitVec w) (h : s &&& r = 0#w) : r &&& s = 0#w := by
  rw [BitVec.and_comm]
  exact h

/-- Two values with no bit in common: their exclusive or is their sum. -/
theorem xor_eq_add_of_disjoint {w : Nat} {r s : BitVec w} (h : r &&& s = 0#w) :
    r ^^^ s = r + s := by
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ h]
  ext i hi
  have hi' := congrArg (fun v => v[i]) h
  simp only [BitVec.getElem_and, BitVec.getElem_zero] at hi'
  simp only [BitVec.getElem_xor, BitVec.getElem_or]
  cases hr : r[i] <;> cases hs : s[i] <;> simp_all

/-- Two values with no bit in common: their disjunction is their sum. -/
theorem or_eq_add_of_disjoint {w : Nat} {r s : BitVec w} (h : r &&& s = 0#w) :
    r ||| s = r + s :=
  (BitVec.add_eq_or_of_and_eq_zero _ _ h).symm

/-- An operation applied to equal operands. -/
theorem congr₂ {α : Type} (f : α → α → α) {x x' y y' : α} (hx : x = x') (hy : y = y') :
    f x y = f x' y' := by
  subst hx hy
  rfl

partial def Shape.toString : Shape → String
  | .leaf i => s!"{i}"
  | .node l r => s!"({l.toString} {r.toString})"

/-- The term of a shape over the operands `xs`, under the operation `op` (applied to its types
and instance). -/
partial def Shape.term (op : Expr) (xs : Array Expr) : Shape → Expr
  | .leaf i => xs[i]!
  | .node l r => mkApp2 op (l.term op xs) (r.term op xs)

/-- A shape's leaves relabelled. -/
partial def Shape.map (f : Nat → Nat) : Shape → Shape
  | .leaf i => .leaf (f i)
  | .node l r => .node (l.map f) (r.map f)

def bitVec (w : Nat) : Expr := mkApp (mkConst ``BitVec) (mkNatLit w)

def mkEqBv (w : Nat) (a b : Expr) : Expr := mkApp3 (mkConst ``Eq [Level.one]) (bitVec w) a b

def mkTrans (ty a b c h₁ h₂ : Expr) : Expr :=
  mkApp6 (mkConst ``Eq.trans [Level.one]) ty a b c h₁ h₂

def mkRefl (ty a : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) ty a

/-- The proof that the shape `sa` over the operands `zs ∘ perm` is the shape `sb` over `zs`, for
all `zs`: by `ac_rfl` on variables, once per shape. -/
def skeletonProof (opName : Name) (op : Expr) (w : Nat) (sa sb : Shape) (n : Nat) :
    M (Option Expr) := do
  let key := s!"{opName} {w} {sa.toString} = {sb.toString}"
  if let some p := (← get).shapes[key]? then return some p
  let ty := bitVec w
  let prove : MetaM (Option Expr) :=
    withLocalDeclsDND ((Array.range n).map fun i => (Name.mkSimple s!"z{i}", ty)) fun zs => do
      let lhs := sa.term op zs
      let rhs := sb.term op zs
      let g ← mkFreshExprSyntheticOpaqueMVar (mkEqBv w lhs rhs)
      let s ← saveState
      try
        let gs ← (Term.withoutErrToSorry (Tactic.run g.mvarId!
          (Tactic.withoutRecover (do evalTactic (← `(tactic| ac_rfl)))))).run'
        unless gs.isEmpty do
          s.restore
          return none
        let pf ← instantiateMVars g
        if pf.hasSorry then return none
        return some (← mkLambdaFVars zs pf)
      catch _ =>
        s.restore
        return none
  let p? ← prove
  if let some p := p? then modify fun st => { st with shapes := st.shapes.insert key p }
  return p?

/-- The operands of the chain `e` of `opName`, opened once: its two operands. -/
def open? (opName : Name) (e : Expr) : Option (Expr × Expr) :=
  if acOp? e == some opName then some (e.getArg! 4, e.getArg! 5) else none

/-! ### Bitwise terms

A term of `&&&`, `|||`, `^^^` and `~~~` over some operands; a sum of two conjunctions with no bit
in common (`(x ∧ y) + (¬x ∧ z)`) counts as their exclusive or. -/

/-- A bitwise term's shape over numbered operands: `op` 0 `&&&`, 1 `|||`, 2 `^^^`, 3 a sum of two
values with no bit in common. -/
inductive BSk where
  | var (k : Nat)
  | not (a : BSk)
  | bin (op : Nat) (l r : BSk)
  deriving Inhabited

partial def BSk.toString : BSk → String
  | .var k => s!"{k}"
  | .not a => s!"~{a.toString}"
  | .bin op l r => s!"({l.toString} {["&", "|", "^", "^"][op]!} {r.toString})"

/-- The operations on `BitVec w`, applied to their types and instances. -/
structure BOps where
  ty : Expr
  and : Expr
  or : Expr
  xor : Expr
  add : Expr
  not : Expr

def mkBOps (w : Nat) : MetaM BOps := do
  let ty := mkApp (mkConst ``BitVec) (mkNatLit w)
  withLocalDeclD `x ty fun x => do
    let bin (n : Name) : MetaM Expr := return (← mkAppM n #[x, x]).appFn!.appFn!
    return { ty, and := ← bin ``HAnd.hAnd, or := ← bin ``HOr.hOr, xor := ← bin ``HXor.hXor,
             add := ← bin ``HAdd.hAdd, not := (← mkAppM ``Complement.complement #[x]).appFn! }

/-- The term of a shape over `zs`, a sum of disjoint values written as a sum (`plus`) or as an
exclusive or. -/
partial def BSk.term (o : BOps) (zs : Array Expr) (plus : Bool) : BSk → Expr
  | .var k => zs[k]!
  | .not a => mkApp o.not (a.term o zs plus)
  | .bin op l r =>
    let f := match op with
      | 0 => o.and | 1 => o.or | 2 => o.xor | _ => if plus then o.add else o.xor
    mkApp2 f (l.term o zs plus) (r.term o zs plus)

/-- `r &&& s = 0` for two conjunctions one of which has a conjunct `x` and the other `~~~x`. -/
def disjoint? (w : Nat) (r s : Expr) : Option Expr := do
  guard (acOp? r == some ``HAnd.hAnd && acOp? s == some ``HAnd.hAnd)
  let wE := mkNatLit w
  let inside (e x : Expr) : Option Expr :=
    -- `e &&& x = e`, for `x` a conjunct of `e`
    if e.getArg! 4 == x then some (mkApp3 (mkConst ``and_inside_left) wE x (e.getArg! 5))
    else if e.getArg! 5 == x then some (mkApp3 (mkConst ``and_inside_right) wE (e.getArg! 4) x)
    else none
  let isNot (e : Expr) : Option Expr :=
    if e.isAppOfArity ``Complement.complement 3 then some e.appArg! else none
  -- a conjunct `~~~x` of `s` with `x` a conjunct of `r`
  for c in [s.getArg! 4, s.getArg! 5] do
    if let some x := isNot c then
      if let (some hr, some hs) := (inside r x, inside s c) then
        return mkApp6 (mkConst ``disjoint_of) wE r s x hr hs
  none

/-- `r &&& s = 0`, or the same of `s` and `r` turned around. -/
def disjointEither? (w : Nat) (r s : Expr) : Option Expr :=
  disjoint? w r s <|> (disjoint? w s r).map fun h =>
    -- `s &&& r = 0` gives `r &&& s = 0`
    mkApp4 (mkConst ``and_zero_comm) (mkNatLit w) s r h

/-- A bitwise node: its kind (0 `&&&`, 1 `|||`, 2 `^^^`, 3 a sum of two disjoint values, 4 `~~~`)
and its operands. -/
def bitNode? (e : Expr) : Option (Nat × Array Expr) :=
  if e.isAppOfArity ``Complement.complement 3 && (widthOf? (e.getArg! 0)).isSome then
    some (4, #[e.appArg!])
  else match acOp? e with
    | some ``HAnd.hAnd => some (0, #[e.getArg! 4, e.getArg! 5])
    | some ``HOr.hOr => some (1, #[e.getArg! 4, e.getArg! 5])
    | some ``HXor.hXor => some (2, #[e.getArg! 4, e.getArg! 5])
    | some ``HAdd.hAdd =>
      match widthOf? (e.getArg! 0) with
      | some w =>
        if (disjointEither? w (e.getArg! 4) (e.getArg! 5)).isSome then
          some (3, #[e.getArg! 4, e.getArg! 5]) else none
      | none => none
    | _ => none

/-- A bitwise term over its operands (`sk` its shape) with each sum of disjoint values as their
exclusive or, and the proof that the term is it (`none`: the same term). -/
partial def xorView (o : BOps) (w : Nat) (sk : BSk) (e : Expr) : Option (Expr × Option Expr) :=
  match sk with
  | .var _ => some (e, none)
  | .not a => do
    let x := e.appArg!
    let (x', h) ← xorView o w a x
    return (mkApp e.appFn! x', h.map fun h =>
      mkApp6 (mkConst ``congrArg [Level.one, Level.one]) o.ty o.ty x x' e.appFn! h)
  | .bin op l r => do
    let (p, q) := (e.getArg! 4, e.getArg! 5)
    let (p', hp) ← xorView o w l p
    let (q', hq) ← xorView o w r q
    let congr (f : Expr) : Option Expr :=
      if hp.isNone && hq.isNone then none
      else some (mkAppN (mkConst ``congr₂) #[o.ty, f, p, p', q, q',
        hp.getD (mkRefl o.ty p), hq.getD (mkRefl o.ty q)])
    if op == 3 then
      -- `p + q = p ^^^ q`, then into the operands
      let hd ← disjointEither? w p q
      let h0 := mkApp4 (mkConst ``Eq.symm [Level.one]) o.ty (mkApp2 o.xor p q) e
        (mkApp4 (mkConst ``xor_eq_add_of_disjoint) (mkNatLit w) p q hd)
      let e' := mkApp2 o.xor p' q'
      match congr o.xor with
      | none => return (e', some h0)
      | some h => return (e', some (mkTrans o.ty e (mkApp2 o.xor p q) e' h0 h))
    else
      let f := e.appFn!.appFn!
      return (mkApp2 f p' q', congr f)

/-- The proof of a bitwise identity `sa = sb` over `n` variables, both sides with every sum of
disjoint values as an exclusive or: bit by bit, by cases on the variables' bits; once per shape. -/
def bitwiseProof (o : BOps) (w : Nat) (sa sb : BSk) (n : Nat) : M (Option Expr) := do
  let key := s!"bits {w} {sa.toString} = {sb.toString}"
  if let some p := (← get).shapes[key]? then return some p
  let prove : MetaM (Option Expr) :=
    withLocalDeclsDND ((Array.range n).map fun i => (Name.mkSimple s!"z{i}", o.ty)) fun zs => do
      let g ← mkFreshExprSyntheticOpaqueMVar (mkEqBv w (sa.term o zs false) (sb.term o zs false))
      let s ← saveState
      try
        let tac : TacticM Unit := do
          evalTactic (← `(tactic| ext i hi))
          evalTactic (← `(tactic| simp only [BitVec.getElem_xor, BitVec.getElem_and,
            BitVec.getElem_or, BitVec.getElem_not]))
          for k in [0:n] do
            let z := mkIdent (Name.mkSimple s!"z{k}")
            evalTactic (← `(tactic| all_goals cases $z:ident[i]))
          evalTactic (← `(tactic| all_goals rfl))
        let gs ← (Term.withoutErrToSorry (Tactic.run g.mvarId! (Tactic.withoutRecover tac))).run'
        unless gs.isEmpty do
          s.restore
          return none
        let pf ← instantiateMVars g
        if pf.hasSorry then return none
        return some (← mkLambdaFVars zs pf)
      catch _ =>
        s.restore
        return none
  let p? ← prove
  if let some p := p? then modify fun st => { st with shapes := st.shapes.insert key p }
  return p?

mutual

/-- A proof of `a = b` (the module doc), or `none`. -/
partial def align (a b : Expr) : M (Option Expr) := do
  if a == b then
    return some (mkRefl (← inferType a) a)
  if let some r := (← get).memo[(a, b)]? then return r
  unless (← fp a) == (← fp b) do return none
  let r ← rules a b
  if r.isNone && (← get).stuck.isNone then modify fun st => { st with stuck := some (a, b) }
  modify fun st => { st with memo := st.memo.insert (a, b) r, steps := st.steps + 1 }
  return r

partial def rules (a b : Expr) : M (Option Expr) := do
  -- two numerals of one value
  if let (some (w, x), some (w', y)) := (bvLit? a, bvLit? b) then
    if w == w' && x % 2 ^ w == y % 2 ^ w then
      return some (mkApp2 (mkConst ``id [Level.zero]) (mkEqBv w a b) (mkRefl (bitVec w) b))
  -- a chain of one associative and commutative operation
  if let (some op, some op') := (acOp? a, acOp? b) then
    if op == op' && a.getArg! 0 == b.getArg! 0 then
      if let some p ← chain op a b then return some p
  -- two bitwise terms: a selection, a majority, in the forms compilers give them
  if let some p ← bitwise a b then return some p
  -- a rotation one way against the other
  if let some p ← rotate a b then return some p
  -- one function: argument by argument
  let fa := a.getAppFn
  let n := a.getAppNumArgs
  if fa.isConst && fa == b.getAppFn && n == b.getAppNumArgs && n > 0 then
    let xs := a.getAppArgs
    let ys := b.getAppArgs
    let mut acc : Option Expr := none
    let mut f := fa
    try
      for i in [0:n] do
        let (x, y) := (xs[i]!, ys[i]!)
        if x == y then
          acc ← acc.mapM (mkCongrFun · x)
        else
          let some q ← align x y | return none
          acc := some (← match acc with
            | none => mkCongrArg f q
            | some h => mkCongr h q)
        f := mkApp f x
      return acc
    catch _ => return none
  return none

/-- Two bitwise terms of one value: each is opened into its operands until the two have the same
operands (by fingerprint), which are aligned in pairs; the identity between the two shapes is
proved bit by bit (`bitwiseProof`). A selection written `(x ∧ y) ⊕ (¬x ∧ z)`, `((y ⊕ z) ∧ x) ⊕ z`
or `(x ∧ y) + (¬x ∧ z)`, a majority in any of its forms. -/
partial def bitwise (a b : Expr) : M (Option Expr) := do
  let some w := widthOf? (← inferType a) | return none
  unless (bitNode? a).isSome && (bitNode? b).isSome do return none
  let o ← mkBOps w
  let mut openL : Std.HashSet Expr := {a}
  let mut openR : Std.HashSet Expr := {b}
  for _ in [0:16] do
    let atomsL := frontier openL a #[]
    let atomsR := frontier openR b #[]
    if atomsL.size > 24 || atomsR.size > 24 then return none
    let fL ← atomsL.mapM fp
    let fR ← atomsR.mapM fp
    let unL := (Array.range atomsL.size).filter fun i => !fR.contains fL[i]!
    let unR := (Array.range atomsR.size).filter fun j => !fL.contains fR[j]!
    if unL.isEmpty && unR.isEmpty then
      -- the same operands on both sides: the identity between the shapes, if it is one
      if let some p ← bitwiseOn o w openL openR atomsR a b then return some p
      -- else an operand is itself a term of others (`x &&& y` beside `x` and `y`): opened
      let oL := atomsL.filter fun x => (bitNode? x).isSome
      let oR := atomsR.filter fun y => (bitNode? y).isSome
      if oL.isEmpty && oR.isEmpty then return none
      openL := oL.foldl (·.insert ·) openL
      openR := oR.foldl (·.insert ·) openR
      continue
    let st ← get
    let pick (anchors : Bool) : Array Expr × Array Expr :=
      (unL.filterMap fun i => if (bitNode? atomsL[i]!).isSome &&
          (anchors || !st.rightFps.contains fL[i]!) then some atomsL[i]! else none,
       unR.filterMap fun j => if (bitNode? atomsR[j]!).isSome &&
          (anchors || !st.leftFps.contains fR[j]!) then some atomsR[j]! else none)
    let (oL, oR) :=
      let (oL, oR) := pick false
      if oL.isEmpty && oR.isEmpty then pick true else (oL, oR)
    if oL.isEmpty && oR.isEmpty then return none
    openL := oL.foldl (·.insert ·) openL
    openR := oR.foldl (·.insert ·) openR
  return none

/-- `bitwise`, once the two sides are opened to the same operands: the proof, if the identity
between the two shapes holds of independent operands. -/
partial def bitwiseOn (o : BOps) (w : Nat) (openL openR : Std.HashSet Expr) (atomsR : Array Expr)
    (a b : Expr) : M (Option Expr) := do
  -- the operands' classes, by fingerprint; each class's term on the right
  let mut cls : Std.HashMap UInt64 Nat := {}
  let mut ys : Array Expr := #[]
  for y in atomsR do
    let f ← fp y
    match cls[f]? with
    | some k => unless ys[k]! == y do return none
    | none =>
      cls := cls.insert f ys.size
      ys := ys.push y
  if ys.size > 6 then return none
  let skA ← skeleton openL cls a
  let skB ← skeleton openR cls b
  let some h3 ← bitwiseProof o w skA skB ys.size | return none
  -- `a` with each operand replaced by its class's term on the right
  let some (m1, h1) ← substAtoms o openL cls ys a | return none
  -- sums of disjoint values as exclusive ors, on both sides
  let some (m1x, h2) := xorView o w skA m1 | return none
  let some (bx, h4) := xorView o w skB b | return none
  let h3 := mkApp2 (mkConst ``id [Level.zero]) (mkEqBv w m1x bx) (h3.beta ys)
  -- `a = m1 = m1x = bx = b`
  let ty := o.ty
  let step (x y z : Expr) (h : Option Expr) (h' : Expr) : Expr := match h with
    | none => h'
    | some h => mkTrans ty x y z h h'
  let h34 : Expr := match h4 with
    | none => h3
    | some h4 => mkTrans ty m1x bx b h3 (mkApp4 (mkConst ``Eq.symm [Level.one]) ty b bx h4)
  let h234 := step m1 m1x b h2 h34
  return some (step a m1 b h1 h234)

/-- The operands of a bitwise term: its maximal subterms that are not opened. -/
partial def frontier (opened : Std.HashSet Expr) (e : Expr) (acc : Array Expr) : Array Expr :=
  if opened.contains e then
    match bitNode? e with
    | some (_, args) => args.foldl (fun acc x => frontier opened x acc) acc
    | none => if acc.contains e then acc else acc.push e
  else if acc.contains e then acc else acc.push e

/-- A bitwise term's shape over its operands' classes. -/
partial def skeleton (opened : Std.HashSet Expr) (cls : Std.HashMap UInt64 Nat) (e : Expr) :
    M BSk := do
  if opened.contains e then
    if let some (kind, args) := bitNode? e then
      if kind == 4 then return .not (← skeleton opened cls args[0]!)
      return .bin kind (← skeleton opened cls args[0]!) (← skeleton opened cls args[1]!)
  return .var (cls[← fp e]?.getD 0)

/-- `e` with each operand replaced by its class's term `ys[k]`, and the proof of the equation
(`none`: the same term), each operand aligned with its class's term. -/
partial def substAtoms (o : BOps) (opened : Std.HashSet Expr) (cls : Std.HashMap UInt64 Nat)
    (ys : Array Expr) (e : Expr) : M (Option (Expr × Option Expr)) := do
  if opened.contains e then
    if let some (kind, args) := bitNode? e then
      if kind == 4 then
        let some (x', h) ← substAtoms o opened cls ys args[0]! | return none
        let e' := mkApp e.appFn! x'
        return some (e', h.map fun h =>
          mkApp6 (mkConst ``congrArg [Level.one, Level.one]) o.ty o.ty args[0]! x' e.appFn! h)
      let some (l', hl) ← substAtoms o opened cls ys args[0]! | return none
      let some (r', hr) ← substAtoms o opened cls ys args[1]! | return none
      let op := e.appFn!.appFn!
      let e' := mkApp2 op l' r'
      if hl.isNone && hr.isNone then return some (e', none)
      return some (e', some (mkAppN (mkConst ``congr₂) #[o.ty, op, args[0]!, l', args[1]!, r',
        hl.getD (mkRefl o.ty args[0]!), hr.getD (mkRefl o.ty args[1]!)]))
  let some k := cls[← fp e]? | return none
  let y := ys[k]!
  if e == y then return some (y, none)
  let some h ← align e y | return none
  return some (y, some h)

/-- `x.rotateLeft k = y.rotateRight (w - k)` (or the converse) from `x = y`. -/
partial def rotate (a b : Expr) : M (Option Expr) := do
  unless a.getAppNumArgs == 3 && b.getAppNumArgs == 3 do return none
  let (some fa, some fb) := (a.getAppFn.constName?, b.getAppFn.constName?) | return none
  let lem ← if fa == ``BitVec.rotateLeft && fb == ``BitVec.rotateRight then
      pure ``X86Proofs.Refine.rotateLeft_eq_rotateRight
    else if fa == ``BitVec.rotateRight && fb == ``BitVec.rotateLeft then
      pure ``X86Proofs.Refine.rotateRight_eq_rotateLeft
    else return none
  let (some w, some k, some j) := (natLit? (a.getArg! 0), natLit? (a.getArg! 2), natLit? (b.getArg! 2))
    | return none
  unless a.getArg! 0 == b.getArg! 0 && 0 < k && k < w && k + j == w do return none
  let (x, y) := (a.getArg! 1, b.getArg! 1)
  let some p ← align x y | return none
  let ty := bitVec w
  -- `rot x k = rot y k`, then `rot y k = rot' y (w - k)`
  let h0 ← mkDecideProof (← mkLt (mkNatLit 0) (a.getArg! 2))
  let hk ← mkDecideProof (← mkLt (a.getArg! 2) (a.getArg! 0))
  let mid := mkApp3 a.getAppFn (a.getArg! 0) y (a.getArg! 2)
  let h2 := mkApp2 (mkConst ``id [Level.zero]) (mkEqBv w mid b)
    (mkApp5 (mkConst lem) (a.getArg! 0) y (a.getArg! 2) h0 hk)
  if x == y then return some h2
  let f := mkLambda `x .default ty (mkApp3 a.getAppFn (a.getArg! 0) (.bvar 0) (a.getArg! 2))
  let h1 := mkApp6 (mkConst ``congrArg [Level.one, Level.one]) ty ty x y f p
  return some (mkTrans ty a mid b h1 h2)

/-- Two chains of one operation: their operands matched by fingerprint, opened where they have no
partner, aligned in pairs, and regrouped. -/
partial def chain (opName : Name) (a b : Expr) : M (Option Expr) := do
  let some w := widthOf? (a.getArg! 0) | return none
  let ty := bitVec w
  let op := a.appFn!.appFn!
  unless op == b.appFn!.appFn! do return none
  -- the operands of each side, with its shape; an operand opened is replaced by its two
  let mut xs : Array Expr := #[a.getArg! 4, a.getArg! 5]
  let mut sa : Shape := .node (.leaf 0) (.leaf 1)
  let mut ys : Array Expr := #[b.getArg! 4, b.getArg! 5]
  let mut sb : Shape := .node (.leaf 0) (.leaf 1)
  let mut perm : Array Nat := #[]
  let mut done := false
  for _ in [0:64] do
    -- operands paired by fingerprint
    let fxs ← xs.mapM fp
    let fys ← ys.mapM fp
    let mut used : Array Bool := Array.replicate ys.size false
    let mut pairing : Array (Option Nat) := #[]
    for i in [0:xs.size] do
      let mut found := none
      -- the same term first, then the same value
      for j in [0:ys.size] do
        if !used[j]! && xs[i]! == ys[j]! then
          found := some j
          break
      if found.isNone then
        for j in [0:ys.size] do
          if !used[j]! && fxs[i]! == fys[j]! then
            found := some j
            break
      if let some j := found then used := used.set! j true
      pairing := pairing.push found
    if pairing.all (·.isSome) && used.all id then
      perm := pairing.map (·.getD 0)
      done := true
      break
    let record : M Unit := do
      if (← get).unmatched.isNone then
        let ux := (Array.range xs.size).filterMap fun i => if pairing[i]!.isNone then some xs[i]! else none
        let uy := (Array.range ys.size).filterMap fun j => if used[j]! then none else some ys[j]!
        modify fun st => { st with unmatched := some (ux, uy) }
    if xs.size > 48 || ys.size > 48 then
      record
      return none
    -- open the operands with no partner that are chains of the operation: first those whose
    -- value the other side computes nowhere (they cannot be a partner later); only if there is
    -- none, the others (a value the other side computes elsewhere, and not in this chain)
    let st ← get
    let openable (anchors : Bool) : Array Bool × Array Bool :=
      ((Array.range xs.size).map fun i => pairing[i]!.isNone && (open? opName xs[i]!).isSome &&
          (anchors || !st.rightFps.contains fxs[i]!),
       (Array.range ys.size).map fun j => !used[j]! && (open? opName ys[j]!).isSome &&
          (anchors || !st.leftFps.contains fys[j]!))
    let (ox, oy) :=
      let (ox, oy) := openable false
      if ox.any id || oy.any id then (ox, oy) else openable true
    unless ox.any id || oy.any id do
      record
      return none
    let mut xs' : Array Expr := #[]
    let mut mapX : Array Shape := #[]
    for i in [0:xs.size] do
      match ox[i]!, open? opName xs[i]! with
      | true, some (l, r) =>
        mapX := mapX.push (.node (.leaf xs'.size) (.leaf (xs'.size + 1)))
        xs' := xs'.push l |>.push r
      | _, _ =>
        mapX := mapX.push (.leaf xs'.size)
        xs' := xs'.push xs[i]!
    let mut ys' : Array Expr := #[]
    let mut mapY : Array Shape := #[]
    for j in [0:ys.size] do
      match oy[j]!, open? opName ys[j]! with
      | true, some (l, r) =>
        mapY := mapY.push (.node (.leaf ys'.size) (.leaf (ys'.size + 1)))
        ys' := ys'.push l |>.push r
      | _, _ =>
        mapY := mapY.push (.leaf ys'.size)
        ys' := ys'.push ys[j]!
    sa := subst sa mapX
    sb := subst sb mapY
    xs := xs'
    ys := ys'
  unless done do return none
  modify fun st => { st with chains := st.chains + 1 }
  -- each pair aligned
  let mut proofs : Array (Option Expr) := #[]
  for i in [0:xs.size] do
    let (x, y) := (xs[i]!, ys[perm[i]!]!)
    if x == y then proofs := proofs.push none
    else
      let some p ← align x y | return none
      proofs := proofs.push (some p)
  -- `a = sa[ys ∘ perm]` by congruence along `a`'s shape
  let zs := (Array.range xs.size).map fun i => ys[perm[i]!]!
  let mid := sa.term op zs
  let some h2 ← skeletonProof opName op w (sa.map fun i => perm[i]!) sb ys.size | return none
  let h2 := mkApp2 (mkConst ``id [Level.zero]) (mkEqBv w mid b) (h2.beta ys)
  if proofs.all (·.isNone) then return some h2
  let (_, h1?) := congr ty op xs zs proofs sa
  let some h1 := h1? | return some h2
  return some (mkTrans ty a mid b h1 h2)

/-- A shape with each leaf `i` replaced by the shape `m[i]`. -/
partial def subst (s : Shape) (m : Array Shape) : Shape :=
  match s with
  | .leaf i => m[i]!
  | .node l r => .node (subst l m) (subst r m)

/-- The term of the shape `s` over `xs`, and the proof that it is the shape over `zs` (`none`:
they are the same term), from the proofs of the operands. -/
partial def congr (ty op : Expr) (xs zs : Array Expr) (proofs : Array (Option Expr)) :
    Shape → (Expr × Expr) × Option Expr
  | .leaf i => ((xs[i]!, zs[i]!), proofs[i]!)
  | .node l r =>
    let ((lx, lz), hl) := congr ty op xs zs proofs l
    let ((rx, rz), hr) := congr ty op xs zs proofs r
    let tx := mkApp2 op lx rx
    let tz := mkApp2 op lz rz
    match hl, hr with
    | none, none => ((tx, tz), none)
    | _, _ =>
      let hl := hl.getD (mkRefl ty lx)
      let hr := hr.getD (mkRefl ty rx)
      ((tx, tz), some (mkAppN (mkConst ``congr₂) #[ty, op, lx, lz, rx, rz, hl, hr]))

end

/-- The number of distinct subterms of `e`, up to `cap`. -/
partial def dagSize (e : Expr) (cap : Nat) : Nat :=
  (go e |>.run {}).2.size
where
  go (e : Expr) : StateM (Std.HashSet Expr) Unit := do
    if (← get).size > cap || (← get).contains e then return
    modify (·.insert e)
    match e with
    | .app f a => go f; go a
    | _ => pure ()

/-- The fingerprints of every subterm of `e` (each subterm visited once over the run). -/
partial def collect (e : Expr) (left : Bool) : M Unit := do
  if (← get).seen.contains e then return
  modify fun st => { st with seen := st.seen.insert e }
  match e with
  | .app .. =>
    let f ← fp e
    modify fun st => if left then { st with leftFps := st.leftFps.insert f }
      else { st with rightFps := st.rightFps.insert f }
    for a in e.getAppArgs do
      if a.isApp then collect a left
  | _ => pure ()

/-- The state shared by the atoms of one run: the samples and the pairs proved. -/
initialize shared : IO.Ref State ← IO.mkRef {}

/-! ### The native alignment -/

/-- The number of sessions of the native alignment so far. -/
initialize nativeSessions : IO.Ref Nat ← IO.mkRef 0

/-- A new session of the native alignment: a run's number, never 0. -/
def newNativeSession : IO Nat := nativeSessions.modifyGet fun n => (n + 1, n + 1)

/-- The proofs of the propositions the native alignment left to Lean (its carry-arithmetic leaf's),
by the session they are of: the native side numbers them through a session. -/
initialize nativeObligations : IO.Ref (Nat × Array (Option Expr)) ← IO.mkRef (0, #[])

/-- Whether a rule is tagged that is not the library's own (`Uir/Refine/Rules.lean`). -/
def hasUserRules : CoreM Bool := do
  let rs := Rules.ruleExt.getState (← getEnv)
  return (rs.norm ++ rs.pair).any fun n => !(`X86Proofs.UirRefine.Rules).isPrefixOf n

/-- What to say where the rules are not used: they are the native alignment's. -/
def rulesNote : String :=
  "the rules tagged @[uir_norm] and @[uir_align] are used by the native alignment only \
  (set_option x86_refine.engine \"native\"): this one has its built-in rules"

/-- `lhs = rhs` (of type `α`: `BitVec w`, or `Bool`) aligned natively (the native tactic
`uir_align`): both sides put in normal form by the lemmas
tagged `@[uir_norm]`, then aligned by value, with the lemmas tagged `@[uir_align]` and the bounded
leaves. Its proof and the session's numbers of pairs, chains and shapes, or its message (the
smallest pair no rule proves, and what is missing). The run's state is kept in the native library
between the calls of one `session`. What its carry-arithmetic leaf leaves is proved here
(`proveLeaf`). Under `native.check` the term is type-checked here. An error, before anything is
tried, if a normalization rule in scope does not lower the rank under the ranks in effect
(`Rules.checkSet`). -/
def nativeAlign (session : Nat) (α lhs rhs : Expr) :
    MetaM (Except String (Expr × Nat × Nat × Nat)) := do
  unless ← Rust.load do return .error "the native library is not loaded"
  let eq := mkApp3 (mkConst ``Eq [Level.one]) α lhs rhs
  let services := Native.Services.of (← getEnv) (← instantiateLCtxMVars (← getLCtx))
  -- the rules, and the free variables that are truth values (the evaluator gives them 0 or 1)
  let (set, nNorm, consts, types) := Rules.tableFor (← getEnv)
  -- every normalization rule lowers the rank under the ranks in effect, or none is used (an
  -- error, not a goal left: the rule set is wrong, not the goal)
  Rules.checkSet set
  let mut target := mkAppN (mkRawNatLit session) #[eq, mkRawNatLit set, mkRawNatLit nNorm]
  for d in ← getLCtx do
    if !d.isImplementationDetail && d.type.isConstOf ``Bool then target := mkApp target d.toExpr
  match ← Native.callChecked "uir_align" target consts types services with
  | .error msg => return .error msg
  | .ok (.lit (.strVal msg), out) =>
    -- not aligned: the message, the pair it is about (in normal form), and the operands of each
    -- side that have no partner on the other
    let show' (e : Expr) : MetaM Format :=
      if dagSize e 300 > 300 then
        return f!"(a term of more than 300 nodes, head {e.getAppFn.constName?.getD .anonymous})"
      else ppExpr e
    let mut text := s!"uir_align: {msg}"
    if out.size ≥ 4 then
      text := text ++ s!"{(← show' out[0]!).indentD}\nand{(← show' out[1]!).indentD}"
      let k := out[2]!.rawNatLit?.getD 0
      let m := out[3]!.rawNatLit?.getD 0
      let list (es : Array Expr) : MetaM String := do
        let fs ← es.toList.mapM show'
        return s!"{(Format.joinSep fs Format.line).indentD}"
      let (ls, rs) := (out.extract 4 (4 + k), out.extract (4 + k) (4 + k + m))
      unless ls.isEmpty do text := text ++ s!"\nonly the first has the operands{← list ls}"
      unless rs.isEmpty do text := text ++ s!"\nonly the second has the operands{← list rs}"
      -- a pair of operands that have one value on the sample and were not proved equal
      if out.size ≥ 6 + k + m then
        text := text ++ s!"\nthe smallest pair of operands with equal values on the sample that is \
          not proved (an identity that needs a rule, or a coincidence of the sample):\
          {(← show' out[4 + k + m]!).indentD}\nand{(← show' out[5 + k + m]!).indentD}"
    return .error text
  | .ok (p, out) =>
    let n (i : Nat) : Nat := (out[i]?.bind (·.rawNatLit?)).getD 0
    -- the leaf's propositions (the native side numbers them through a session), and those this
    -- proof uses, which the native side names (a walk of the proof here would compare its
    -- repeated subterms by structure): one is proved when a proof first uses it, and once
    let k := n 4
    let props := out.extract 5 (5 + k)
    let used := (out.extract (5 + k) out.size).filterMap (·.rawNatLit?)
    let (s, done) ← nativeObligations.get
    let mut proofs : Array (Option Expr) := if s == session && session != 0 then done else #[]
    while proofs.size < props.size do proofs := proofs.push none
    let mut holes := #[]
    let mut vals := #[]
    for i in used do
      let some prop := props[i]? | continue
      let h ← match proofs[i]! with
        | some h => pure h
        | none =>
          let some h ← Rust.timed "uir: carry-arithmetic leaf (uir_leaf)" (proveLeaf prop)
            | return .error s!"uir_align: the carry-arithmetic leaf's equation is not proved by uir_leaf (within uir_refine.leafHeartbeats): {← ppExpr prop}"
          proofs := proofs.set! i (some h)
          pure h
      holes := holes.push (mkFVar ⟨Name.mkNum `_uir_ob i⟩)
      vals := vals.push h
    nativeObligations.set (session, proofs)
    let p := if holes.isEmpty then p else p.replaceFVars holes vals
    if Native.native.check.get (← getOptions) then
      Meta.check p
      let pty ← inferType p
      unless ← isDefEq pty eq do
        throwError "native tactic `uir_align`: its term proves{indentExpr pty}\nnot{indentExpr eq}"
    return .ok (p, n 0, n 1, n 2)

/-- `g : lhs = rhs`, two bit-vector values, by `align`. `some true`: closed. `some false`: not
closed and the equation is large (the closers that work on a whole equation are not for it).
`none`: not closed (a small equation), or not a goal of a UIR run. -/
def closer (S : Tactic.Shared) (g : MVarId) : TacticM (Option Bool) := g.withContext do
  -- only in a run of a UIR program
  let active ← (← getLCtx).anyM fun d => return d.type.isConstOf ``Active
  unless active do return none
  let ty ← instantiateMVars (← g.getType)
  let some (α, lhs, rhs) := ty.eq? | return none
  unless (widthOf? α).isSome do return none
  let t0 ← IO.monoMsNow
  let (lhs', rhs') := (ShareCommon.shareCommon' (lhs, rhs) : Expr × Expr)
  let large := dagSize ty 400 > 400
  -- what is not aligned: left at once (a large equation, or the option), else given to
  -- `bv_omega` (a small equation that is not a regrouping: a pointer advanced against an index
  -- incremented, `p + (i <<< 7) + 128 = p + ((i + 1) <<< 7)`)
  let tail : TacticM (Option Bool) := do
    if large || uir_refine.leaveUnaligned.get (← getOptions) then return some false
    let s ← saveState
    let msgs ← Core.getMessageLog
    -- under the native engine within a budget: the native alignment has the arithmetic of
    -- words, and `bv_omega` does not return on what it leaves of carries
    let budget (x : TacticM Bool) : TacticM Bool :=
      if S.native then
        tryCatchRuntimeEx
          (withTheReader Core.Context (fun c => { c with maxHeartbeats := 50000 * 1000 })
            (withCurrHeartbeats x))
          fun _ => pure false
      else x
    let closed ← Rust.timed "uir: small equation by bv_omega" <| budget do
      try
        let gs ← Term.withoutErrToSorry (Tactic.run g
          (Tactic.withoutRecover (do evalTactic (← `(tactic| bv_omega)))))
        pure (gs.isEmpty && !(← instantiateMVars (mkMVar g)).hasSorry)
      catch _ => pure false
    if closed then return some true
    s.restore
    Core.setMessageLog msgs
    -- the two sides the same by computation (an element of a literal vector), within a budget
    let same ← Rust.timed "uir: small equation by rfl" <| budget do
      try
        if ← isDefEq lhs rhs then
          g.assign (← mkEqRefl lhs)
          pure true
        else pure false
      catch _ => pure false
    if same then return some true
    s.restore
    Core.setMessageLog msgs
    -- what the native alignment reported is left as a goal: only a small equation is given to
    -- the closers of a whole equation
    if S.native && dagSize ty 60 > 60 then return some false
    return none
  -- under the native engine the rule engine is the alignment
  if S.native then
    let st ← shared.get
    let session ← if st.native != 0 then pure st.native else newNativeSession
    shared.set { st with native := session }
    match ← nativeAlign session α lhs' rhs' with
    | .ok (p, steps, chains, shapes) =>
      let ms := (← IO.monoMsNow) - t0
      Rust.debug s!"  uir_align (native): closed in {ms} ms ({steps} pairs, {chains} chains, {shapes} shapes so far)"
      trace[uir_align] "closed natively in {ms} ms"
      g.assign (← mkExpectedTypeHint p ty)
      return some true
    | .error msg =>
      Rust.debug s!"  uir_align (native): not closed in {(← IO.monoMsNow) - t0} ms: {msg}"
      trace[uir_align] "not closed natively: {msg}"
      -- two sides of equal values that no rule proves: left as a goal at once, with that
      -- report (`bv_omega` does not return on them). Two sides of different values on the
      -- sample may be equal under the context's facts (a length, a bound): the closers below
      unless (msg.splitOn "different values").length > 1 do
        return some false
      return ← tail
  let st ← shared.get
  let (p?, st) ← (do collect lhs' true; collect rhs' false; align lhs' rhs').run
    { st with stuck := none, unmatched := none }
  shared.set st
  let ms := (← IO.monoMsNow) - t0
  match p? with
  | some p =>
    Rust.debug s!"  uir_align: closed in {ms} ms ({st.steps} pairs, {st.chains} chains, {st.shapes.size} shapes so far)"
    trace[uir_align] "closed in {ms} ms"
    g.assign (← mkExpectedTypeHint p ty)
    return some true
  | none =>
    let msg ← match st.stuck with
      | some (a, b) =>
        let show' (e : Expr) : MetaM Format :=
          if dagSize e 300 > 300 then return f!"(a term of more than 300 nodes, head {e.getAppFn.constName?.getD .anonymous})"
          else ppExpr e
        pure m!"no rule proves this pair of equal values:{indentD (← show' a)}\nand{indentD (← show' b)}"
      | none => pure m!"the two sides have different values on a random sample"
    let show' (e : Expr) : MetaM Format :=
      if dagSize e 120 > 120 then return f!"(a term of more than 120 nodes, head {e.getAppFn.constName?.getD .anonymous})"
      else ppExpr e
    let msg ← match st.unmatched with
      | some (ux, uy) =>
        let fx : List Format ← liftM (m := MetaM) (ux.toList.mapM show')
        let fy : List Format ← liftM (m := MetaM) (uy.toList.mapM show')
        pure (msg ++ m!"; the first chain whose operands do not match: on the left{indentD (Format.joinSep fx Format.line)}" ++
          m!"on the right{indentD (Format.joinSep fy Format.line)}")
      | none => pure msg
    Rust.debug s!"  uir_align: not closed in {ms} ms: {← msg.toString}"
    trace[uir_align] "not closed: {msg}"
    if ← hasUserRules then
      Rust.debug s!"  uir_align: {rulesNote}"
      trace[uir_align] "{rulesNote}"
    tail

initialize Tactic.valueClosers.modify (·.push closer)

end Align

/-- `uir_align`: an equation of two bit-vector values (or of two truth values) aligned by value,
alone: what `uir_refine` closes a target's atoms with. It fails, naming the pair it stops at.

Under the native engine (`x86_refine.engine "native"`) it is the native alignment
(`Align.nativeAlign`): the rule engine, with the lemmas tagged `@[uir_norm]` and `@[uir_align]`
and the bounded leaves. Under the other engines it is the built-in alignment of this module
(`Align.align`), which uses no rule. `uir_align (native)` is the first and `uir_align (lean)` the
second, under any engine. -/
syntax (name := uirAlignTac) "uir_align" (" (" &"native" ")")? : tactic

@[inherit_doc uirAlignTac]
syntax (name := uirAlignLeanTac) "uir_align" " (" &"lean" ")" : tactic

/-- `uir_align`: `some true` the native alignment, `some false` the built-in one, `none` by the
engine. -/
def uirAlign (mode : Option Bool) : TacticM Unit := withMainContext do
  let n : Option Unit := if mode == some true then some () else none
  let l : Option Unit := if mode == some false then some () else none
  let g ← getMainGoal
  -- under the annotations a rewriting leaves
  let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let some (α, lhs, rhs) := ty.eq? | throwError "uir_align: not an equation"
  unless (Align.widthOf? α).isSome || α.isConstOf ``Bool do
    throwError "uir_align: not an equation of bit vectors, or of truth values"
  let (lhs', rhs') := (ShareCommon.shareCommon' (lhs, rhs) : Expr × Expr)
  if n.isSome then Rust.requireLoaded "uir_align (native)"
  if n.isSome || (l.isNone && (← Rust.enabled) && (← Rust.native)) then
    match ← Align.nativeAlign (← Align.newNativeSession) α lhs' rhs' with
    | .ok (p, _) =>
      g.assign (← mkExpectedTypeHint p ty)
      replaceMainGoal []
      return
    | .error msg => throwError "{msg}"
  unless (Align.widthOf? α).isSome do
    throwError "uir_align: the built-in alignment is of bit vectors (an equation of truth values \
      is the native alignment's: uir_align (native))"
  let (p?, st) ← (do Align.collect lhs' true; Align.collect rhs' false; Align.align lhs' rhs').run {}
  match p? with
  | some p =>
    g.assign (← mkExpectedTypeHint p ty)
    replaceMainGoal []
  | none =>
    match st.stuck with
    | some (a, b) => throwError "uir_align: no rule proves this pair of equal values:{indentExpr a}\nand{indentExpr b}\n({Align.rulesNote})"
    | none => throwError "uir_align: the two sides have different values on a random sample\n({Align.rulesNote})"

elab_rules : tactic
  | `(tactic| uir_align $[( native%$n )]?) => uirAlign (n.map fun _ => true)
  | `(tactic| uir_align ( lean )) => uirAlign (some false)

end X86Proofs.UirRefine
