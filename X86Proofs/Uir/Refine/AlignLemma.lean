import X86Proofs.Refine.Lemma.Rotate

/-!
# Lemmas for the native alignment (`uir_align`)

The native alignment builds its proof terms without an elaborator, so every
argument of these is explicit.

* **Chains.** The regrouping of a chain of `+`, `^^^`, `&&&` or `|||` is proved once per shape,
  over bound variables, by sorting both sides' operands into one right-nested chain: the
  associativity, commutativity and left-commutativity of the operation, applied step by step.
* **Bitwise identities.** A shape of `&&&`, `|||`, `^^^` and `~~~` over numbered operands is a
  `BSk`; two shapes with the same value on every assignment of truth values to their operands
  (`BSk.check`, which the kernel evaluates: at most `2 ^ 6` assignments) have the same value on
  all bit vectors (`BSk.eval_eq`).
-/

namespace X86Proofs.UirRefine.NativeAlign

/-! ### Chains -/

theorem add_assoc (w : Nat) (a b c : BitVec w) : a + b + c = a + (b + c) := BitVec.add_assoc a b c
theorem add_comm (w : Nat) (a b : BitVec w) : a + b = b + a := BitVec.add_comm a b
theorem add_left_comm (w : Nat) (a b c : BitVec w) : a + (b + c) = b + (a + c) := by
  rw [← BitVec.add_assoc, BitVec.add_comm a b, BitVec.add_assoc]

theorem xor_assoc (w : Nat) (a b c : BitVec w) : a ^^^ b ^^^ c = a ^^^ (b ^^^ c) :=
  BitVec.xor_assoc a b c
theorem xor_comm (w : Nat) (a b : BitVec w) : a ^^^ b = b ^^^ a := BitVec.xor_comm a b
theorem xor_left_comm (w : Nat) (a b c : BitVec w) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm a b, BitVec.xor_assoc]

theorem and_assoc (w : Nat) (a b c : BitVec w) : a &&& b &&& c = a &&& (b &&& c) :=
  BitVec.and_assoc a b c
theorem and_comm (w : Nat) (a b : BitVec w) : a &&& b = b &&& a := BitVec.and_comm a b
theorem and_left_comm (w : Nat) (a b c : BitVec w) : a &&& (b &&& c) = b &&& (a &&& c) := by
  rw [← BitVec.and_assoc, BitVec.and_comm a b, BitVec.and_assoc]

theorem or_assoc (w : Nat) (a b c : BitVec w) : a ||| b ||| c = a ||| (b ||| c) :=
  BitVec.or_assoc a b c
theorem or_comm (w : Nat) (a b : BitVec w) : a ||| b = b ||| a := BitVec.or_comm a b
theorem or_left_comm (w : Nat) (a b c : BitVec w) : a ||| (b ||| c) = b ||| (a ||| c) := by
  rw [← BitVec.or_assoc, BitVec.or_comm a b, BitVec.or_assoc]

/-- The complement, as the elaborator writes it (the native code reads the operation off this
statement). -/
theorem not_refl (w : Nat) (a : BitVec w) : ~~~a = ~~~a := rfl

/-! ### Rotations

The side condition is a `Bool` equation the kernel evaluates. (As `Refine.Native.rotl_rotr`, but
proved without `omega`, so that an alignment's proof depends on no more axioms than the lemmas of
`Uir/Refine/Align.lean`.) -/

theorem and₂ {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | exact Bool.noConfusion h

theorem rotl_rotr (w k j : Nat) (x : BitVec w)
    (h : (decide (0 < k) && decide (k < w) && (w - k == j)) = true) :
    x.rotateLeft k = x.rotateRight j := by
  obtain ⟨h, hj⟩ := and₂ h
  obtain ⟨h0, hk⟩ := and₂ h
  have hj : w - k = j := Nat.eq_of_beq_eq_true hj
  subst hj
  exact X86Proofs.Refine.rotateLeft_eq_rotateRight x k (of_decide_eq_true h0) (of_decide_eq_true hk)

theorem rotr_rotl (w k j : Nat) (x : BitVec w)
    (h : (decide (0 < k) && decide (k < w) && (w - k == j)) = true) :
    x.rotateRight k = x.rotateLeft j := by
  obtain ⟨h, hj⟩ := and₂ h
  obtain ⟨h0, hk⟩ := and₂ h
  have hj : w - k = j := Nat.eq_of_beq_eq_true hj
  subst hj
  exact X86Proofs.Refine.rotateRight_eq_rotateLeft x k (of_decide_eq_true h0) (of_decide_eq_true hk)

/-! ### Bitwise identities -/

/-- A bitwise term's shape over numbered operands. -/
inductive BSk where
  | var (k : Nat)
  /-- All ones (`true`) or zero. -/
  | const (b : Bool)
  | not (a : BSk)
  | and (l r : BSk)
  | or (l r : BSk)
  | xor (l r : BSk)

/-- Element `k` of a list, `d` past its end. -/
def nth {α : Type} : List α → Nat → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, k + 1, d => nth xs k d

theorem nth_eq_getD {α : Type} (l : List α) (k : Nat) (d : α) : nth l k d = l.getD k d := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih => cases k <;> simp [nth, ih]

/-- A shape's term over the operands `zs`. -/
def BSk.eval (w : Nat) (zs : List (BitVec w)) : BSk → BitVec w
  | .var k => nth zs k 0
  | .const true => BitVec.allOnes w
  | .const false => 0#w
  | .not a => ~~~(a.eval w zs)
  | .and l r => l.eval w zs &&& r.eval w zs
  | .or l r => l.eval w zs ||| r.eval w zs
  | .xor l r => l.eval w zs ^^^ r.eval w zs

/-- A shape's truth value on an assignment of its operands. -/
def BSk.evalB (f : Nat → Bool) : BSk → Bool
  | .var k => f k
  | .const b => b
  | .not a => !(a.evalB f)
  | .and l r => l.evalB f && r.evalB f
  | .or l r => l.evalB f || r.evalB f
  | .xor l r => Bool.xor (l.evalB f) (r.evalB f)

/-- Whether a shape's operands are all numbered below `n`. -/
def BSk.inRange (n : Nat) : BSk → Bool
  | .var k => decide (k < n)
  | .const _ => true
  | .not a => a.inRange n
  | .and l r | .or l r | .xor l r => l.inRange n && r.inRange n

/-- Whether `p` holds of every list of `n` truth values. -/
def allAsg : Nat → (List Bool → Bool) → Bool
  | 0, p => p []
  | n + 1, p => allAsg n (fun l => p (false :: l)) && allAsg n (fun l => p (true :: l))

theorem allAsg_spec {n : Nat} {p : List Bool → Bool} (h : allAsg n p = true) :
    ∀ l : List Bool, l.length = n → p l = true := by
  induction n generalizing p with
  | zero =>
    intro l hl
    cases l with
    | nil => exact h
    | cons _ _ => cases hl
  | succ n ih =>
    intro l hl
    simp only [allAsg, Bool.and_eq_true] at h
    cases l with
    | nil => cases hl
    | cons b l =>
      have hl' : l.length = n := by simpa using hl
      cases b
      · exact ih h.1 l hl'
      · exact ih h.2 l hl'

/-- Two shapes over `n` operands have one truth value on every assignment. -/
def BSk.check (n : Nat) (sa sb : BSk) : Bool :=
  sa.inRange n && sb.inRange n &&
    allAsg n fun l => sa.evalB (fun k => nth l k false) == sb.evalB (fun k => nth l k false)

theorem BSk.evalB_congr {n : Nat} {f g : Nat → Bool} (s : BSk) (hb : s.inRange n = true)
    (h : ∀ k, k < n → f k = g k) : s.evalB f = s.evalB g := by
  induction s with
  | var k => exact h k (of_decide_eq_true hb)
  | const b => rfl
  | not a ih => simp only [evalB, ih hb]
  | and l r ihl ihr =>
    simp only [inRange, Bool.and_eq_true] at hb
    simp only [evalB, ihl hb.1, ihr hb.2]
  | or l r ihl ihr =>
    simp only [inRange, Bool.and_eq_true] at hb
    simp only [evalB, ihl hb.1, ihr hb.2]
  | xor l r ihl ihr =>
    simp only [inRange, Bool.and_eq_true] at hb
    simp only [evalB, ihl hb.1, ihr hb.2]

theorem BSk.getElem_eval (w : Nat) (zs : List (BitVec w)) (s : BSk) (i : Nat) (hi : i < w) :
    (s.eval w zs)[i] = s.evalB (fun k => (nth zs k 0)[i]) := by
  induction s with
  | var k => rfl
  | const b => cases b <;> simp [eval, evalB]
  | not a ih => simp only [eval, evalB, BitVec.getElem_not, ih]
  | and l r ihl ihr => simp only [eval, evalB, BitVec.getElem_and, ihl, ihr]
  | or l r ihl ihr => simp only [eval, evalB, BitVec.getElem_or, ihl, ihr]
  | xor l r ihl ihr => simp only [eval, evalB, BitVec.getElem_xor, ihl, ihr]

/-- Whether a shape has no complement and no constant. -/
def BSk.positive : BSk → Bool
  | .var _ => true
  | .const _ => false
  | .not _ => false
  | .and l r | .or l r | .xor l r => l.positive && r.positive

/-- `getElem_eval` for a shape with no complement: without `BitVec.getElem_not`, which depends on
`Classical.choice` (an identity of such shapes, a majority's, then does not). -/
theorem BSk.getElem_eval_positive (w : Nat) (zs : List (BitVec w)) (s : BSk)
    (hp : s.positive = true) (i : Nat) (hi : i < w) :
    (s.eval w zs)[i] = s.evalB (fun k => (nth zs k 0)[i]) := by
  induction s with
  | var k => rfl
  | const b => exact Bool.noConfusion hp
  | not a _ => exact Bool.noConfusion hp
  | and l r ihl ihr =>
    obtain ⟨hl, hr⟩ := and₂ hp
    simp only [eval, evalB, BitVec.getElem_and, ihl hl, ihr hr]
  | or l r ihl ihr =>
    obtain ⟨hl, hr⟩ := and₂ hp
    simp only [eval, evalB, BitVec.getElem_or, ihl hl, ihr hr]
  | xor l r ihl ihr =>
    obtain ⟨hl, hr⟩ := and₂ hp
    simp only [eval, evalB, BitVec.getElem_xor, ihl hl, ihr hr]

/-- Two shapes with one truth table and whose bits are their truth values have one value. -/
theorem BSk.eval_eq_of (w : Nat) (sa sb : BSk) (n : Nat) (h : BSk.check n sa sb = true)
    (zs : List (BitVec w))
    (ha : ∀ i (_ : i < w), (sa.eval w zs)[i] = sa.evalB (fun k => (nth zs k 0)[i]))
    (hb : ∀ i (_ : i < w), (sb.eval w zs)[i] = sb.evalB (fun k => (nth zs k 0)[i])) :
    sa.eval w zs = sb.eval w zs := by
  obtain ⟨h, hall⟩ := and₂ h
  obtain ⟨hra, hrb⟩ := and₂ h
  ext i hi
  rw [ha i hi, hb i hi]
  let f : Nat → Bool := fun k => (nth zs k 0)[i]
  let l : List Bool := (List.range n).map f
  have hl : ∀ k, k < n → nth l k false = f k := by
    intro k hk
    simp [l, nth_eq_getD, List.getD, hk]
  have := allAsg_spec hall l (by simp [l])
  rw [beq_iff_eq] at this
  rw [← evalB_congr sa hra hl, ← evalB_congr sb hrb hl]
  exact this

/-- **A bitwise identity, by its truth table.** -/
theorem BSk.eval_eq (w : Nat) (sa sb : BSk) (n : Nat) (h : BSk.check n sa sb = true)
    (zs : List (BitVec w)) : sa.eval w zs = sb.eval w zs :=
  eval_eq_of w sa sb n h zs (getElem_eval w zs sa) (getElem_eval w zs sb)

/-- `eval_eq` for two shapes with no complement. -/
theorem BSk.eval_eq_positive (w : Nat) (sa sb : BSk) (n : Nat) (h : BSk.check n sa sb = true)
    (hp : (sa.positive && sb.positive) = true) (zs : List (BitVec w)) :
    sa.eval w zs = sb.eval w zs :=
  eval_eq_of w sa sb n h zs (getElem_eval_positive w zs sa (and₂ hp).1)
    (getElem_eval_positive w zs sb (and₂ hp).2)

/-! ### Identities of truth values

The same shapes over truth values: `&&`, `||`, `!`, `^^`, `true` and `false`. -/

/-- A shape's term over the truth values `zs`. -/
def BSk.evalBool (zs : List Bool) (s : BSk) : Bool := s.evalB (fun k => nth zs k false)

/-- **An identity of truth values, by its truth table.** -/
theorem BSk.evalBool_eq (sa sb : BSk) (n : Nat) (h : BSk.check n sa sb = true) (zs : List Bool) :
    sa.evalBool zs = sb.evalBool zs := by
  obtain ⟨h, hall⟩ := and₂ h
  obtain ⟨hra, hrb⟩ := and₂ h
  let f : Nat → Bool := fun k => nth zs k false
  let l : List Bool := (List.range n).map f
  have hl : ∀ k, k < n → nth l k false = f k := by
    intro k hk
    simp [l, nth_eq_getD, List.getD, hk]
  have := allAsg_spec hall l (by simp [l])
  rw [beq_iff_eq] at this
  show sa.evalB f = sb.evalB f
  rw [← evalB_congr sa hra hl, ← evalB_congr sb hrb hl]
  exact this

/-- The operations on truth values, as the elaborator writes them (the native code reads them off
this statement). -/
theorem bool_ops (a b : Bool) : ((a && b) || (!a ^^ b)) = ((a && b) || (!a ^^ b)) := rfl

/-! ### Polynomial identities modulo `2 ^ w`

Two terms of `+`, `-`, `*`, unary `-` and numerals over some operands that are one polynomial
modulo `2 ^ w`: core's normalizer of commutative-ring expressions (`grind`'s, by reflection),
which the kernel evaluates. -/

open Lean.Grind.CommRing in
/-- **A ring identity of words, by normalizing both sides.** -/
theorem ring_eq (w : Nat) (ctx : Lean.RArray (BitVec w)) (a b : Lean.Grind.CommRing.Expr)
    (h : (a.toPolyC (2 ^ w) == b.toPolyC (2 ^ w)) = true) : a.denote ctx = b.denote ctx :=
  Expr.eq_of_toPolyC_eq ctx a b h

/-! ### A function of one small word, by all its values -/

/-- Whether `p` holds of every word of `w` bits. -/
def allBv (w : Nat) (p : BitVec w → Bool) : Bool :=
  (List.range (2 ^ w)).all fun n => p (BitVec.ofNat w n)

theorem allBv_spec {w : Nat} {p : BitVec w → Bool} (h : allBv w p = true) (x : BitVec w) :
    p x = true := by
  have := List.all_eq_true.mp h x.toNat (List.mem_range.mpr x.isLt)
  simpa using this

/-- **Two terms of one word of a few bits, equal at each of its values.** -/
theorem forall_bv_eq (w v : Nat) (f g : BitVec w → BitVec v)
    (h : allBv w (fun x => f x == g x) = true) (x : BitVec w) : f x = g x := by
  simpa using allBv_spec h x

theorem forall_bv_eq_bool (w : Nat) (f g : BitVec w → Bool)
    (h : allBv w (fun x => f x == g x) = true) (x : BitVec w) : f x = g x := by
  simpa using allBv_spec h x

/-- One proposition decided by two instances. -/
theorem decide_inst (p : Prop) (i j : Decidable p) : @decide p i = @decide p j := by
  cases i <;> cases j <;> first | rfl | contradiction

/-- A numeral as the elaborator writes it (the native code reads the instance off this
statement). -/
theorem ofNat_lit (w n : Nat) : BitVec.ofNat w n = OfNat.ofNat n := rfl

end X86Proofs.UirRefine.NativeAlign
