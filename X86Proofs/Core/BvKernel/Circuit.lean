import Std.Tactic.BVDecide
import Init.Data.BitVec.Bitblast

/-!
# Bit circuits of `bv_decide`'s expressions, evaluated by the kernel

`bv_decide` proves a bit-vector goal by reflecting it into a `BVLogicalExpr`, bit-blasting that and
checking a SAT solver's certificate with compiled code. On Lean 4.36, this step generates
an axiom named under `_native.bv_decide.ax_…`. `bv_kernel` (`BvKernel/Tactic.lean`) takes
the same reflected expression but checks the certificate as an ordinary proof term. This file is
its semantic half: the circuit of an expression, a function the kernel evaluates by unfolding, and
the theorem that its output is the expression's value (`circuit_eq`).

The circuit is built through a `Builder`, the gates of some type of wires, so that one definition
(`bit`, `pred`, `formula`) gives both the kernel's term (wires are `Bool`s, `Builder.eval`) and the
tactic's own copy of it (wires are expressions). `Folded` is the builder that folds constants: a
wire is a constant, a wire of the builder under it or the negation of one, so that a constant or a
double negation costs no gate.

Bit-blasted here: variables, constants, `extractLsb'`, `++`, `replicate`, `&&&`, `|||`, `^^^`,
`~~~`, `+`, `*`, shifts by a constant (`<<<`, `>>>`, `sshiftRight`), rotations, `==` and `<` (`ult`).
Any other operation (division, remainder, a shift by a variable, `reverse`, `clz`, `cpop`) is
an *atom*: each of its bits is an unknown, which is sound, and enough when the goal does not
depend on what it computes.
An assignment to these unknown bits can therefore satisfy the circuit even when the original
goal holds. The tactic labels a satisfying assignment as a possible counterexample, unverified
against the goal.
-/

namespace X86Proofs.BvKernel

open Std.Tactic.BVDecide

/-- The gates of a circuit whose wires are `α`. -/
structure Builder (α : Type) where
  /-- An input: a predicate's value (bit `i` of a variable, or of an operation not bit-blasted). -/
  atom : BVPred → α
  const : Bool → α
  not : α → α
  gate : Gate → α → α → α

/-- `R x b`: wire `x` carries `b` under the assignment `assign`, for every gate of `o`. -/
structure Builder.Sound {α : Type} (o : Builder α) (assign : BVExpr.Assignment)
    (R : α → Bool → Prop) : Prop where
  atom (p : BVPred) : R (o.atom p) (p.eval assign)
  const (b : Bool) : R (o.const b) b
  not {x : α} {b : Bool} : R x b → R (o.not x) (!b)
  gate (g : Gate) {x y : α} {b c : Bool} : R x b → R y c → R (o.gate g x y) (g.eval b c)

section Circuit

variable {α : Type} (o : Builder α)

/-- The carry into bit `i` of `x + y + c`. -/
def carry (x y : Nat → α) (c : α) : Nat → α
  | 0 => c
  | i + 1 =>
    o.gate .or (o.gate .and (x i) (y i)) (o.gate .and (o.gate .xor (x i) (y i)) (carry x y c i))

/-- Bit `i` of the sum of two `w`-bit words. -/
def sum (w : Nat) (x y : Nat → α) (i : Nat) : α :=
  if i < w then o.gate .xor (x i) (o.gate .xor (y i) (carry o x y (o.const false) i))
  else o.const false

/-- Bit `i` of the product of two `w`-bit words, from the multiplier's bits `0` to `s`
(`BitVec.mulRec`): a shifted copy of `x` added for each. -/
def product (w : Nat) (x y : Nat → α) : Nat → Nat → α
  | 0, i => o.gate .and (y 0) (x i)
  | s + 1, i =>
    sum o w (product w x y s)
      (fun j =>
        if s + 1 ≤ j ∧ j < w then o.gate .and (y (s + 1)) (x (j - (s + 1))) else o.const false) i

/-- Whether the words agree on their bits below `n`. -/
def agree (x y : Nat → α) : Nat → α
  | 0 => o.const true
  | i + 1 => o.gate .and (agree x y i) (o.gate .beq (x i) (y i))

private def isLiteralBit {w : Nat} (b : Bool) (i : Nat) : BVExpr w → Bool
  | .const v => v.getLsbD i == b
  | _ => false

/-- Whether either word supplies the absorbing literal bit (zero for AND, one for OR).
Inspect the word constructors before forcing either bit circuit, which may be a product column. -/
def absorbsBit {w : Nat} (b : Bool) (x y : BVExpr w) (i : Nat) : Bool :=
  isLiteralBit b i x || isLiteralBit b i y

/-- Word OR (`b = true`) or AND (`b = false`), short-circuiting on a literal mask. -/
def maskedGate {w : Nat} (b : Bool) (x y : BVExpr w) (i : Nat) (lhs rhs : α) : α :=
  bif absorbsBit b x y i then o.const b else o.gate (bif b then .or else .and) lhs rhs

/-- Bit `i` of an expression. -/
def bit : {w : Nat} → BVExpr w → Nat → α
  | w, .var v, i => if i < w then o.atom (.getLsbD (.var (w := w) v) i) else o.const false
  | _, .const v, i => o.const (v.getLsbD i)
  | _, .extract start len e, i => if i < len then bit e (start + i) else o.const false
  | _, .append (r := r) lhs rhs _, i => if i < r then bit rhs i else bit lhs (i - r)
  | _, .replicate (w := w) n e _, i => if i < w * n then bit e (i % w) else o.const false
  | _, .bin x .and y, i => maskedGate o false x y i (bit x i) (bit y i)
  | _, .bin x .or y, i => maskedGate o true x y i (bit x i) (bit y i)
  | _, .bin x .xor y, i => o.gate .xor (bit x i) (bit y i)
  | w, .bin x .add y, i => sum o w (bit x) (bit y) i
  | w, .bin x .mul y, i =>
    if i < w then product o w (bit x) (bit y) i i else o.const false
  | w, .un .not x, i => if i < w then o.not (bit x i) else o.const false
  | w, .un (.rotateLeft n) x, i =>
    if i < n % w then bit x (w - n % w + i) else if i < w then bit x (i - n % w) else o.const false
  | w, .un (.rotateRight n) x, i =>
    if i < w - n % w then bit x (n % w + i)
    else if i < w then bit x (i - (w - n % w)) else o.const false
  | w, .un (.arithShiftRightConst s) x, i =>
    if i < w then bit x (if s + i < w then s + i else w - 1) else o.const false
  | w, .shiftLeft x (.const c), i =>
    if i < w then (if i < c.toNat then o.const false else bit x (i - c.toNat)) else o.const false
  | _, .shiftRight x (.const c), i => bit x (c.toNat + i)
  | w, e, i => if i < w then o.atom (.getLsbD e i) else o.const false

/-- A predicate's value. -/
def pred : BVPred → α
  | .getLsbD x i => bit o x i
  | .bin (w := w) x .eq y => agree o (bit o x) (bit o y) w
  | .bin (w := w) x .ult y =>
    o.not (carry o (bit o x) (fun i => o.not (bit o y i)) (o.const true) w)

/-- A formula's value. -/
def formula : BVLogicalExpr → α
  | .const c => o.const c
  | .literal p => pred o p
  | .not x => o.not (formula x)
  | .gate g x y => o.gate g (formula x) (formula y)
  | .ite c x y =>
    o.gate .or (o.gate .and (formula c) (formula x)) (o.gate .and (o.not (formula c)) (formula y))

end Circuit

/-! ### Soundness -/

section Sound

variable {α : Type} {o : Builder α} {assign : BVExpr.Assignment} {R : α → Bool → Prop}
  (h : o.Sound assign R)

include h

theorem carry_sound {w : Nat} {x y : BitVec w} {f g : Nat → α} {i : Nat} {v : α} {c : Bool}
    (hx : ∀ j < i, R (f j) (x.getLsbD j)) (hy : ∀ j < i, R (g j) (y.getLsbD j)) (hc : R v c) :
    R (carry o f g v i) (BitVec.carry i x y c) := by
  induction i with
  | zero => simpa [carry] using hc
  | succ i ih =>
    have maj (a b c : Bool) : Bool.atLeastTwo a b c = ((a && b) || ((a ^^ b) && c)) := by
      decide +revert
    rw [carry, BitVec.carry_succ, maj]
    exact h.gate .or (h.gate .and (hx i (by omega)) (hy i (by omega)))
      (h.gate .and (h.gate .xor (hx i (by omega)) (hy i (by omega)))
        (ih (fun j hj => hx j (by omega)) (fun j hj => hy j (by omega))))

theorem sum_sound {w : Nat} {x y : BitVec w} {f g : Nat → α}
    (hx : ∀ j, R (f j) (x.getLsbD j)) (hy : ∀ j, R (g j) (y.getLsbD j)) (i : Nat) :
    R (sum o w f g i) ((x + y).getLsbD i) := by
  rw [sum]
  split
  · rename_i hi
    rw [BitVec.getLsbD_add hi]
    exact h.gate .xor (hx i)
      (h.gate .xor (hy i) (carry_sound h (fun j _ => hx j) (fun j _ => hy j) (h.const false)))
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    exact h.const _

theorem product_sound {w : Nat} {x y : BitVec w} {f g : Nat → α}
    (hx : ∀ j, R (f j) (x.getLsbD j)) (hy : ∀ j, R (g j) (y.getLsbD j)) (s i : Nat) :
    R (product o w f g s i) ((x.mulRec y s).getLsbD i) := by
  induction s generalizing i with
  | zero =>
    have e : (x.mulRec y 0).getLsbD i = (y.getLsbD 0 && x.getLsbD i) := by
      rw [BitVec.mulRec_zero_eq]
      cases y.getLsbD 0 <;> simp
    rw [product, e]
    exact h.gate .and (hy 0) (hx i)
  | succ s ih =>
    rw [product, BitVec.mulRec_succ_eq]
    refine sum_sound h ih (fun j => ?_) i
    have e : (if y.getLsbD (s + 1) = true then x <<< (s + 1) else 0).getLsbD j =
        if s + 1 ≤ j ∧ j < w then (y.getLsbD (s + 1) && x.getLsbD (j - (s + 1))) else false := by
      cases hb : y.getLsbD (s + 1) <;> by_cases hj : s + 1 ≤ j <;> by_cases hw : j < w <;>
        simp [hj, hw, BitVec.getLsbD_shiftLeft, Nat.not_lt.mpr, BitVec.getLsbD_eq_getElem,
          show ∀ h : s + 1 ≤ j, j < w → j - (s + 1) < w from fun _ _ => by omega] <;> omega
    rw [e]
    split
    · exact h.gate .and (hy _) (hx _)
    · exact h.const _

theorem agree_sound {w : Nat} {x y : BitVec w} {f g : Nat → α}
    (hx : ∀ i, R (f i) (x.getLsbD i)) (hy : ∀ i, R (g i) (y.getLsbD i)) (n : Nat) :
    R (agree o f g n) (decide (∀ i, i < n → x.getLsbD i = y.getLsbD i)) := by
  induction n with
  | zero => simpa [agree] using h.const true
  | succ n ih =>
    have e : (∀ i, i < n + 1 → x.getLsbD i = y.getLsbD i) ↔
        ((∀ i, i < n → x.getLsbD i = y.getLsbD i) ∧ x.getLsbD n = y.getLsbD n) :=
      ⟨fun p => ⟨fun i hi => p i (by omega), p n (by omega)⟩, fun ⟨p, q⟩ i hi => by
        by_cases hin : i < n
        · exact p i hin
        · exact (show i = n by omega) ▸ q⟩
    simp only [agree, e, Bool.decide_and, ← Bool.beq_eq_decide_eq]
    exact h.gate .and ih (h.gate .beq (hx n) (hy n))

/-- An operation that is not bit-blasted: each bit below its width an atom. -/
theorem atom_sound {w : Nat} (e : BVExpr w) (i : Nat) :
    R (if i < w then o.atom (.getLsbD e i) else o.const false) ((e.eval assign).getLsbD i) := by
  split
  · exact h.atom _
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    exact h.const _

omit h in
/-- Rows above `i` add multiples of `2^(i+1)`, so the first `i+1` rows determine bit `i`. -/
private theorem getLsbD_mulRec_self {w : Nat} (x y : BitVec w) (i : Nat) (hi : i < w) :
    (x.mulRec y i).getLsbD i = (x * y).getLsbD i := by
  have low : (x.mulRec y i).setWidth (i + 1) = (x * y).setWidth (i + 1) := by
    rw [BitVec.mulRec_eq_mul_signExtend_setWidth, BitVec.setWidth_mul _ _ hi,
      BitVec.setWidth_mul _ _ hi, BitVec.setWidth_setWidth_of_le _ hi, BitVec.setWidth_eq]
  simpa using congrArg (fun t : BitVec (i + 1) => t.getLsbD i) low

private theorem maskedGate_sound {w : Nat} (b : Bool) (x y : BVExpr w) (i : Nat) {lhs rhs : α}
    (hx : R lhs ((x.eval assign).getLsbD i)) (hy : R rhs ((y.eval assign).getLsbD i)) :
    R (maskedGate o b x y i lhs rhs)
      ((bif b then Gate.or else Gate.and).eval
        ((x.eval assign).getLsbD i) ((y.eval assign).getLsbD i)) := by
  unfold maskedGate
  cases hm : absorbsBit b x y i
  · exact h.gate _ hx hy
  · have literal (e : BVExpr w) : isLiteralBit b i e = true → (e.eval assign).getLsbD i = b := by
      cases e <;> simp [isLiteralBit, BVExpr.eval_const]
    rcases Bool.or_eq_true_iff.mp hm with hx | hy
    · cases b <;> simpa [Gate.eval, literal x hx] using h.const _
    · cases b <;> simpa [Gate.eval, literal y hy] using h.const _

theorem bit_sound {w : Nat} (e : BVExpr w) (i : Nat) :
    R (bit o e i) ((e.eval assign).getLsbD i) := by
  induction e generalizing i with
  | var v =>
    rw [bit]
    split
    · exact h.atom _
    · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
      exact h.const _
  | const v => exact h.const _
  | extract start len x ih =>
    simp only [bit, BVExpr.eval_extract, BitVec.getLsbD_extractLsb']
    split <;> rename_i hc <;> simp [hc, ih, h.const]
  | append x y hw ihx ihy =>
    subst hw
    simp only [bit, BVExpr.eval_append, BitVec.getLsbD_append]
    split <;> first | apply ihx | apply ihy
  | replicate n x hw ih =>
    subst hw
    simp only [bit, BVExpr.eval_replicate, BitVec.getLsbD_replicate]
    split <;> rename_i hc <;> simp [hc, ih, h.const]
  | bin x op y ihx ihy =>
    cases op
    case and =>
      simpa only [bit, Bool.cond_false, Gate.eval, BVExpr.eval_bin, BVBinOp.eval_and,
        BitVec.getLsbD_and] using maskedGate_sound h false x y i (ihx i) (ihy i)
    case or =>
      simpa only [bit, Bool.cond_true, Gate.eval, BVExpr.eval_bin, BVBinOp.eval_or,
        BitVec.getLsbD_or] using maskedGate_sound h true x y i (ihx i) (ihy i)
    case xor =>
      simpa only [bit, Gate.eval, BVExpr.eval_bin, BVBinOp.eval_xor, BitVec.getLsbD_xor] using
        h.gate .xor (ihx i) (ihy i)
    case add =>
      rw [bit, BVExpr.eval_bin, BVBinOp.eval_add]
      exact sum_sound h ihx ihy i
    case mul =>
      rw [bit, BVExpr.eval_bin, BVBinOp.eval_mul]
      split
      · rw [← getLsbD_mulRec_self _ _ i ‹i < _›]
        exact product_sound h ihx ihy _ i
      · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
        exact h.const _
    all_goals exact atom_sound h _ i
  | un op x ih =>
    cases op
    case not =>
      simp only [bit, BVExpr.eval_un, BVUnOp.eval_not, BitVec.getLsbD_not]
      split <;> rename_i hc <;>
        simp only [hc, decide_true, decide_false, Bool.true_and, Bool.false_and] <;>
        first | exact h.not (ih i) | exact h.const false
    case rotateLeft n =>
      simp only [bit, BVExpr.eval_un, BVUnOp.eval_rotateLeft, BitVec.getLsbD_rotateLeft]
      split
      · exact ih _
      · split <;> rename_i hc <;> simp [hc, ih, h.const]
    case rotateRight n =>
      simp only [bit, BVExpr.eval_un, BVUnOp.eval_rotateRight, BitVec.getLsbD_rotateRight]
      split
      · exact ih _
      · split <;> rename_i hc <;> simp [hc, ih, h.const]
    case arithShiftRightConst s =>
      simp only [bit, BVExpr.eval_un, BVUnOp.eval_arithShiftRightConst,
        BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
      split <;> rename_i hc
      · simp [Nat.not_le.mpr hc]
        split <;> apply ih
      · simp [Nat.le_of_not_gt hc, h.const]
    all_goals exact atom_sound h _ i
  | shiftLeft x y ihx ihy =>
    cases y
    case const c =>
      simp only [bit, BVExpr.eval_shiftLeft, BVExpr.eval_const, BitVec.shiftLeft_eq',
        BitVec.getLsbD_shiftLeft]
      split <;> rename_i hc
      · split <;> rename_i hn <;> simp [hc, hn, ihx, h.const]
      · simp [hc, h.const]
    all_goals exact atom_sound h _ i
  | shiftRight x y ihx ihy =>
    cases y
    case const c =>
      simp only [bit, BVExpr.eval_shiftRight, BVExpr.eval_const, BitVec.ushiftRight_eq',
        BitVec.getLsbD_ushiftRight]
      exact ihx _
    all_goals exact atom_sound h _ i
  | arithShiftRight => exact atom_sound h _ i

theorem pred_sound (p : BVPred) : R (pred o p) (p.eval assign) := by
  cases p with
  | getLsbD x i => exact bit_sound h x i
  | @bin w x op y =>
    cases op with
    | eq =>
      have e : (x.eval assign == y.eval assign) =
          decide (∀ i, i < w → (x.eval assign).getLsbD i = (y.eval assign).getLsbD i) := by
        rw [Bool.beq_eq_decide_eq]
        congr 1
        exact propext ⟨fun hh => by simp [hh], fun hh => BitVec.eq_of_getLsbD_eq hh⟩
      show R _ (x.eval assign == y.eval assign)
      rw [e]
      exact agree_sound h (bit_sound h x) (bit_sound h y) _
    | ult =>
      simp only [BVPred.eval_bin, BVBinPred.eval_ult, BitVec.ult_eq_not_carry]
      refine h.not (carry_sound h (fun i _ => bit_sound h x i) (fun i hi => ?_) (h.const true))
      simpa [BitVec.getLsbD_not, hi] using h.not (bit_sound h y i)

theorem formula_sound (e : BVLogicalExpr) : R (formula o e) (e.eval assign) := by
  induction e with
  | literal p => exact pred_sound h p
  | const b => exact h.const b
  | not x ih => exact h.not ih
  | gate g x y hx hy => exact h.gate g hx hy
  | ite c x y hc hx hy =>
    have e (p q r : Bool) : (bif p then q else r) = ((p && q) || ((!p) && r)) := by decide +revert
    rw [BVLogicalExpr.eval_ite, e]
    exact h.gate .or (h.gate .and hc hx) (h.gate .and (h.not hc) hy)

end Sound

/-! ### Constant folding, and the circuit the kernel evaluates -/

/-- A wire of the folding builder: a constant, a wire of the builder under it, or the negation of
one. -/
inductive Wire (α : Type) where
  | const (b : Bool)
  | pos (x : α)
  | neg (x : α)
  deriving Inhabited

namespace Wire

variable {α : Type}

def flip : Wire α → Wire α
  | .const b => .const (!b)
  | .pos x => .neg x
  | .neg x => .pos x

/-- The wire as one of the builder under it. -/
def read (o : Builder α) : Wire α → α
  | .const b => o.const b
  | .pos x => x
  | .neg x => o.not x

/-- A gate with a constant input: a constant, the other input or its negation. -/
def gateConst (g : Gate) (b : Bool) (x : Wire α) : Wire α :=
  match g with
  | .and => if b then x else .const false
  | .or => if b then .const true else x
  | .xor => if b then x.flip else x
  | .beq => if b then x else x.flip

def gate (o : Builder α) (g : Gate) (x y : Wire α) : Wire α :=
  match x, y with
  | .const b, _ => gateConst g b y
  | _, .const b => gateConst g b x
  | _, _ => .pos (o.gate g (x.read o) (y.read o))

end Wire

/-- The builder that folds constants over `o`. -/
def folded {α : Type} (o : Builder α) : Builder (Wire α) where
  atom p := .pos (o.atom p)
  const := .const
  not := Wire.flip
  gate := Wire.gate o

/-- The builder whose wires are their values. -/
def evalBuilder (assign : BVExpr.Assignment) : Builder Bool where
  atom := BVPred.eval assign
  const := id
  not := Bool.not
  gate := Gate.eval


theorem Wire.read_flip (assign : BVExpr.Assignment) (x : Wire Bool) :
    x.flip.read (evalBuilder assign) = !x.read (evalBuilder assign) := by
  cases x <;> simp [Wire.flip, Wire.read, evalBuilder]

theorem Wire.read_gateConst (assign : BVExpr.Assignment) (g : Gate) (b : Bool) (x : Wire Bool) :
    (Wire.gateConst g b x).read (evalBuilder assign) = g.eval b (x.read (evalBuilder assign)) := by
  cases g <;> cases b <;> simp [Wire.gateConst, Gate.eval, Wire.read_flip] <;>
    simp [Wire.read, evalBuilder]

theorem folded_sound (assign : BVExpr.Assignment) :
    (folded (evalBuilder assign)).Sound assign fun x b => x.read (evalBuilder assign) = b where
  atom _ := rfl
  const _ := rfl
  not := by
    rintro x _ rfl
    exact Wire.read_flip assign x
  gate g := by
    rintro x y _ _ rfl rfl
    have comm (a b : Bool) : g.eval a b = g.eval b a := by cases g <;> decide +revert
    cases x <;> cases y <;>
      first
      | exact Wire.read_gateConst assign g _ _
      | exact (Wire.read_gateConst assign g _ _).trans (comm _ _)
      | rfl

/-! ### The circuit as the kernel evaluates it

The kernel checks a proof by `bv_kernel` by evaluating the circuit of the goal's expression, bit by
bit, to the gate term the tactic built. The definitions above are written for their proofs; the
kernel unfolds them slowly: each structural recursion goes through `brecOn`, each pattern match
through a compiled matcher, each `if i < w` through `Nat.decLt`, and a bit index computed from
another (`c + i` under a shift) stays a term, so the kernel's cache misses each bit of a shared
subexpression that is reached in more than one way, and evaluates it again (exponentially often in
the depth of a circuit of shared shifted subexpressions). The definitions below compute the same
wires with the recursors, `casesOn` and `Nat.blt`, and pass every computed index as a literal
(`lit`). The `reverseBits_twice` benchmark reverses a 32-bit word twice using shifts and masks.
Using literal indices reduced its measured kernel check time from 9.2 s to 0.08 s. Each definition
below is proved equal to its counterpart above, so `circuit_eq` uses the soundness proved there.
-/

namespace Rec

noncomputable section

variable {α : Type} (o : Builder α)

/-- `k n`, with `n` given to `k` as the literal the kernel evaluates it to: the kernel reduces this
`Nat.rec` on `n + 1` by evaluating `n + 1` to a literal and passing on its predecessor, the literal
`n`. A bit index computed from another (`c + i` for a shift) is passed this way, so that each bit of a
subexpression is one term, which the kernel evaluates once and then finds in its cache; passed as
the term `c + i`, it would be evaluated again for each way of reaching it, exponentially often in a
circuit of shared shifted subexpressions. -/
def lit {β : Type} (n : Nat) (k : Nat → β) : β :=
  Nat.rec (motive := fun _ => β) (k 0) (fun m _ => k m) (n + 1)

theorem lit_eq {β : Type} (n : Nat) (k : Nat → β) : lit n k = k n := rfl

/-- `carry`, by `Nat.rec`. -/
def carry (x y : Nat → α) (c : α) (n : Nat) : α :=
  Nat.rec (motive := fun _ => α) c
    (fun i r => o.gate .or (o.gate .and (x i) (y i)) (o.gate .and (o.gate .xor (x i) (y i)) r)) n

/-- `sum`, by `Nat.blt`. -/
def sum (w : Nat) (x y : Nat → α) (i : Nat) : α :=
  bif Nat.blt i w then o.gate .xor (x i) (o.gate .xor (y i) (carry o x y (o.const false) i))
  else o.const false

/-- `product`, by `Nat.rec`. -/
def product (w : Nat) (x y : Nat → α) (s : Nat) : Nat → α :=
  Nat.rec (motive := fun _ => Nat → α) (fun i => o.gate .and (y 0) (x i))
    (fun s r i => sum o w r (fun j =>
      bif Nat.ble (s + 1) j && Nat.blt j w then o.gate .and (lit (s + 1) y) (lit (j - (s + 1)) x)
      else o.const false) i) s

/-- `agree`, by `Nat.rec`. -/
def agree (x y : Nat → α) (n : Nat) : α :=
  Nat.rec (motive := fun _ => α) (o.const true) (fun i r => o.gate .and r (o.gate .beq (x i) (y i))) n

/-- An operation's bit `i` as an atom, below the width `w`. -/
def atom {w : Nat} (e : BVExpr w) (i : Nat) : α :=
  bif Nat.blt i w then o.atom (.getLsbD e i) else o.const false

/-- `bit`, by `BVExpr.rec`. -/
def bit {w : Nat} (e : BVExpr w) : Nat → α :=
  @BVExpr.rec (fun _ _ => Nat → α)
    (fun {w} v i => atom o (.var (w := w) v) i)
    (fun v i => o.const (v.getLsbD i))
    (fun start len _ r i => bif Nat.blt i len then lit (start + i) r else o.const false)
    (fun {w} x op y rx ry i =>
      BVBinOp.casesOn (motive := fun _ => α) op
        (maskedGate o false x y i (rx i) (ry i))
        (maskedGate o true x y i (rx i) (ry i))
        (o.gate .xor (rx i) (ry i))
        (sum o w rx ry i)
        (bif Nat.blt i w then product o w rx ry i i else o.const false)
        (atom o (.bin x .udiv y) i)
        (atom o (.bin x .umod y) i))
    (fun {w} op x rx i =>
      BVUnOp.casesOn (motive := fun _ => α) op
        (bif Nat.blt i w then o.not (rx i) else o.const false)
        (fun n => bif Nat.blt i (n % w) then lit (w - n % w + i) rx
          else bif Nat.blt i w then lit (i - n % w) rx else o.const false)
        (fun n => bif Nat.blt i (w - n % w) then lit (n % w + i) rx
          else bif Nat.blt i w then lit (i - (w - n % w)) rx else o.const false)
        (fun s => bif Nat.blt i w then lit (bif Nat.blt (s + i) w then s + i else w - 1) rx
          else o.const false)
        (atom o (.un .reverse x) i)
        (atom o (.un .clz x) i)
        (atom o (.un .cpop x) i))
    (fun {_ r _} _ _ _ rl rr i => bif Nat.blt i r then rr i else lit (i - r) rl)
    (fun {w _} n _ _ re i => bif Nat.blt i (w * n) then lit (i % w) re else o.const false)
    (fun {m _} x y rx _ i =>
      BVExpr.casesOn (motive := fun _ _ => α) y
        (fun _ => atom o (.shiftLeft x y) i)
        (fun c => bif Nat.blt i m then (bif Nat.blt i c.toNat then o.const false else lit (i - c.toNat) rx)
          else o.const false)
        (fun _ _ _ => atom o (.shiftLeft x y) i)
        (fun _ _ _ => atom o (.shiftLeft x y) i)
        (fun _ _ => atom o (.shiftLeft x y) i)
        (fun _ _ _ => atom o (.shiftLeft x y) i)
        (fun _ _ _ => atom o (.shiftLeft x y) i)
        (fun _ _ => atom o (.shiftLeft x y) i)
        (fun _ _ => atom o (.shiftLeft x y) i)
        (fun _ _ => atom o (.shiftLeft x y) i))
    (fun x y rx _ i =>
      BVExpr.casesOn (motive := fun _ _ => α) y
        (fun _ => atom o (.shiftRight x y) i)
        (fun c => lit (c.toNat + i) rx)
        (fun _ _ _ => atom o (.shiftRight x y) i)
        (fun _ _ _ => atom o (.shiftRight x y) i)
        (fun _ _ => atom o (.shiftRight x y) i)
        (fun _ _ _ => atom o (.shiftRight x y) i)
        (fun _ _ _ => atom o (.shiftRight x y) i)
        (fun _ _ => atom o (.shiftRight x y) i)
        (fun _ _ => atom o (.shiftRight x y) i)
        (fun _ _ => atom o (.shiftRight x y) i))
    (fun x y _ _ i => atom o (.arithShiftRight x y) i)
    w e

/-- `pred`, with `Rec.bit`. -/
def pred (p : BVPred) : α :=
  BVPred.casesOn (motive := fun _ => α) p
    (fun {w} x op y => BVBinPred.casesOn (motive := fun _ => α) op
      (agree o (bit o x) (bit o y) w)
      (o.not (carry o (bit o x) (fun i => o.not (bit o y i)) (o.const true) w)))
    (fun x i => lit i (bit o x))

/-- `formula`, by `BoolExpr.rec`. -/
def formula (e : BVLogicalExpr) : α :=
  @BoolExpr.rec BVPred (fun _ => α)
    (fun p => pred o p)
    (fun c => o.const c)
    (fun _ r => o.not r)
    (fun g _ _ rx ry => o.gate g rx ry)
    (fun _ _ _ rc rx ry =>
      o.gate .or (o.gate .and rc rx) (o.gate .and (o.not rc) ry))
    e

theorem cond_blt {β : Type} (i w : Nat) (a b : β) :
    (bif Nat.blt i w then a else b) = if i < w then a else b := by
  by_cases h : i < w
  · simp [h, Nat.blt_eq.mpr h]
  · have hb : Nat.blt i w = false := by
      cases hb : Nat.blt i w
      · rfl
      · exact absurd (Nat.blt_eq.mp hb) h
    simp [h, hb]

theorem cond_ble_blt {β : Type} (s j w : Nat) (a b : β) :
    (bif Nat.ble s j && Nat.blt j w then a else b) = if s ≤ j ∧ j < w then a else b := by
  by_cases h₁ : s ≤ j <;> by_cases h₂ : j < w <;>
    simp [h₁, h₂, Nat.ble_eq, Nat.blt_eq]

theorem carry_eq (x y : Nat → α) (c : α) (n : Nat) :
    carry o x y c n = BvKernel.carry o x y c n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [carry, BvKernel.carry] at ih ⊢; rw [ih]

theorem sum_eq (w : Nat) (x y : Nat → α) (i : Nat) :
    sum o w x y i = BvKernel.sum o w x y i := by
  simp only [sum, BvKernel.sum, cond_blt, carry_eq]

theorem product_eq (w : Nat) (x y : Nat → α) (s i : Nat) :
    product o w x y s i = BvKernel.product o w x y s i := by
  induction s generalizing i with
  | zero => rfl
  | succ s ih =>
    simp only [product, BvKernel.product, cond_ble_blt] at ih ⊢
    rw [sum_eq]
    exact congrArg (fun f => BvKernel.sum o w f _ i) (funext ih)

theorem agree_eq (x y : Nat → α) (n : Nat) : agree o x y n = BvKernel.agree o x y n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [agree, BvKernel.agree] at ih ⊢; rw [ih]

theorem bit_eq {w : Nat} (e : BVExpr w) (i : Nat) : bit o e i = BvKernel.bit o e i := by
  induction e generalizing i with
  | var v => change atom o _ i = _; simp only [atom, BvKernel.bit, cond_blt]
  | const v => change o.const _ = _; simp only [BvKernel.bit]
  | @extract w start len x ih =>
    change (bif Nat.blt i len then bit o x (start + i) else o.const false) = _
    simp only [BvKernel.bit, cond_blt, ih]
  | @append l r w x y hw ihx ihy =>
    change (bif Nat.blt i r then bit o y i else bit o x (i - r)) = _
    simp only [BvKernel.bit, cond_blt, ihx, ihy]
  | @replicate w w' n x hw ih =>
    change (bif Nat.blt i (w * n) then bit o x (i % w) else o.const false) = _
    simp only [BvKernel.bit, cond_blt, ih]
  | @bin w x op y ihx ihy =>
    have fx : bit o x = BvKernel.bit o x := funext ihx
    have fy : bit o y = BvKernel.bit o y := funext ihy
    cases op
    · change maskedGate o false x y i (bit o x i) (bit o y i) = _
      simp only [BvKernel.bit, ihx, ihy]
    · change maskedGate o true x y i (bit o x i) (bit o y i) = _
      simp only [BvKernel.bit, ihx, ihy]
    · change o.gate .xor (bit o x i) (bit o y i) = _; simp only [BvKernel.bit, ihx, ihy]
    · change sum o w (bit o x) (bit o y) i = _; simp only [BvKernel.bit, sum_eq, fx, fy]
    · change (bif Nat.blt i w then product o w (bit o x) (bit o y) i i else o.const false) = _
      simp only [BvKernel.bit, cond_blt, product_eq, fx, fy]
    all_goals change atom o _ i = _; simp only [atom, BvKernel.bit, cond_blt]
  | @un w op x ih =>
    cases op
    · change (bif Nat.blt i w then o.not (bit o x i) else o.const false) = _
      simp only [BvKernel.bit, cond_blt, ih]
    · rename_i n
      change (bif Nat.blt i (n % w) then bit o x (w - n % w + i)
        else bif Nat.blt i w then bit o x (i - n % w) else o.const false) = _
      simp only [BvKernel.bit, cond_blt, ih]
    · rename_i n
      change (bif Nat.blt i (w - n % w) then bit o x (n % w + i)
        else bif Nat.blt i w then bit o x (i - (w - n % w)) else o.const false) = _
      simp only [BvKernel.bit, cond_blt, ih]
    · rename_i s
      change (bif Nat.blt i w then bit o x (bif Nat.blt (s + i) w then s + i else w - 1)
        else o.const false) = _
      simp only [BvKernel.bit, cond_blt, ih]
    all_goals change atom o _ i = _; simp only [atom, BvKernel.bit, cond_blt]
  | @shiftLeft m n x y ihx ihy =>
    cases y
    case const c =>
      change (bif Nat.blt i m then (bif Nat.blt i c.toNat then o.const false
        else bit o x (i - c.toNat)) else o.const false) = _
      simp only [BvKernel.bit, cond_blt, ihx]
    all_goals change atom o _ i = _; simp only [atom, BvKernel.bit, cond_blt]
  | @shiftRight m n x y ihx ihy =>
    cases y
    case const c =>
      change bit o x (c.toNat + i) = _
      simp only [BvKernel.bit, ihx]
    all_goals change atom o _ i = _; simp only [atom, BvKernel.bit, cond_blt]
  | arithShiftRight x y => change atom o _ i = _; simp only [atom, BvKernel.bit, cond_blt]

theorem pred_eq (p : BVPred) : pred o p = BvKernel.pred o p := by
  have fb {w : Nat} (x : BVExpr w) : (fun j => bit o x j) = BvKernel.bit o x := funext (bit_eq o x)
  cases p with
  | getLsbD x i => exact bit_eq o x i
  | bin x op y =>
    cases op
    · simp only [pred, BvKernel.pred, agree_eq, fb]
    · simp only [pred, BvKernel.pred, carry_eq, fb, bit_eq]

theorem formula_eq (e : BVLogicalExpr) : formula o e = BvKernel.formula o e := by
  induction e with
  | literal p => exact pred_eq o p
  | const b => rfl
  | not x ih => simp only [formula, BvKernel.formula] at ih ⊢; rw [ih]
  | gate g x y hx hy => simp only [formula, BvKernel.formula] at hx hy ⊢; rw [hx, hy]
  | ite c x y hc hx hy =>
    simp only [formula, BvKernel.formula] at hc hx hy ⊢; rw [hc, hx, hy]

/-- `Wire.flip`, by `casesOn`. -/
def flip (x : Wire α) : Wire α :=
  Wire.casesOn (motive := fun _ => Wire α) x (fun b => .const (!b)) .neg .pos

/-- `Wire.read`, by `casesOn`. -/
def read (x : Wire α) : α :=
  Wire.casesOn (motive := fun _ => α) x o.const id o.not

/-- `Wire.gateConst`, by `casesOn`. -/
def gateConst (g : Gate) (b : Bool) (x : Wire α) : Wire α :=
  Gate.casesOn (motive := fun _ => Wire α) g
    (cond b x (.const false)) (cond b (flip x) x) (cond b x (flip x)) (cond b (.const true) x)

/-- `Wire.gate`, by `casesOn`. -/
def gate (g : Gate) (x y : Wire α) : Wire α :=
  Wire.casesOn (motive := fun _ => Wire α) x (fun b => gateConst g b y)
    (fun a => Wire.casesOn (motive := fun _ => Wire α) y (fun b => gateConst g b x)
      (fun c => .pos (o.gate g a c)) (fun c => .pos (o.gate g a (o.not c))))
    (fun a => Wire.casesOn (motive := fun _ => Wire α) y (fun b => gateConst g b x)
      (fun c => .pos (o.gate g (o.not a) c)) (fun c => .pos (o.gate g (o.not a) (o.not c))))

/-- `folded`, with the gates above. -/
def folded : Builder (Wire α) where
  atom p := .pos (o.atom p)
  const := .const
  not := flip
  gate := gate o

theorem flip_eq (x : Wire α) : flip x = x.flip := by cases x <;> rfl

theorem read_eq (x : Wire α) : read o x = x.read o := by cases x <;> rfl

theorem folded_eq : folded o = BvKernel.folded o := by
  have hf : (flip : Wire α → Wire α) = Wire.flip := funext flip_eq
  have hg : gate o = Wire.gate o := by
    funext g x y
    cases x <;> cases y <;> cases g <;>
      simp [gate, gateConst, Wire.gate, Wire.gateConst, Wire.read, flip_eq] <;> rfl
  simp only [folded, BvKernel.folded, hf, hg]

end

end Rec

/-- A formula's circuit with constants folded, as a `Bool`: what the kernel evaluates. -/
noncomputable def circuit (assign : BVExpr.Assignment) (e : BVLogicalExpr) : Bool :=
  Rec.read (evalBuilder assign) (Rec.formula (Rec.folded (evalBuilder assign)) e)

/-- The circuit computes the formula. -/
theorem circuit_eq (e : BVLogicalExpr) (assign : BVExpr.Assignment) :
    circuit assign e = e.eval assign := by
  rw [circuit, Rec.read_eq, Rec.formula_eq, Rec.folded_eq]
  exact formula_sound (folded_sound assign) e

/-! ### The steps of a refutation -/

/-- A gate's clause: its inputs' values `a` and `b` and the other value at its output are
contradictory. -/
theorem gate_clause (g : Gate) (x y a b : Bool) (hx : x = a) (hy : y = b)
    (hn : g.eval x y = !g.eval a b) : False := by
  subst hx hy
  cases h : g.eval x y <;> simp [h] at hn

/-- A negation's clause. -/
theorem not_clause (x a : Bool) (hx : x = a) (hn : (!x) = a) : False := by
  subst hx
  cases x <;> contradiction

/-- A unit propagated: `x` is `a`, as the other value is contradictory. -/
theorem unit (x a : Bool) (h : x = !a → False) : x = a := by
  cases x <;> cases a <;> simp_all

theorem true_clause (h : true = false) : False := Bool.noConfusion h

theorem false_clause (h : false = true) : False := Bool.noConfusion h

/-- The refutation's root: the circuit's output is not `true`. -/
theorem root (x : Bool) (h : x = true → False) : x = false := unit x false h

theorem root_clause (x : Bool) (h : x = true) (hn : x = false) : False := by
  simp_all

end X86Proofs.BvKernel
