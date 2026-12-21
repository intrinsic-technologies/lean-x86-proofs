import X86Proofs.Uir.Refine.RuleAttr
import X86Proofs.Uir.Refine.Vocab
import X86Proofs.Instructions.Add.Operation
import X86Proofs.Instructions.Adc.Operation
import X86Proofs.Instructions.Sub.Operation
import X86Proofs.Instructions.Sbb.Operation
import X86Proofs.Instructions.Cmp.Operation
import X86Proofs.Instructions.Mul.Operation
import X86Proofs.Instructions.Shld.Operation
import X86Proofs.Instructions.Shrd.Operation
import X86Proofs.Core.Gpr
import X86Proofs.Program.Compose

/-!
# The library's rules for `uir_align`

The lemmas that put a source-level value and a compiled one into the core vocabulary
(`Uir/Refine/Vocab.lean`), tagged `@[uir_norm]`, and the pair rules, tagged `@[uir_align]`
(`Uir/Refine/RuleAttr.lean` says what each kind is and what is checked of it). A proof about a
program adds its own the same way: a lemma for an idiom the compiler used, tagged where it is
proved.

* **The evaluator's forms.** The UIR's operations on numbers: a sum or a product of `toNat`s
  made a word again, `addCarry`'s and `subBorrow`'s carry and borrow (`decide` of a comparison of
  numbers), `mulWide`'s high word, a truth value as a 1-bit word.
* **The machine's forms.** The carry flag of `add`, `adc`, `sub`, `sbb` and `cmp`; `setcc`'s
  `if c then 1 else 0`; a byte register written and read back; a shift by the width less one (the
  top bit); `sar` of a mask.
* **Simplifications** in the vocabulary: an operation with 0 or all ones, the top bit of a
  bitwise operation, a truncation of a zero extension, a truncation pushed into arithmetic.
-/

namespace X86Proofs.UirRefine.Rules

open X86Proofs X86Proofs.UirRefine

/-! ### Numbers made words again (the evaluator) -/

@[uir_norm] theorem ofNat_add (w m n : Nat) :
    BitVec.ofNat w (m + n) = BitVec.ofNat w m + BitVec.ofNat w n := BitVec.ofNat_add ..

@[uir_norm] theorem ofNat_mul (w m n : Nat) :
    BitVec.ofNat w (m * n) = BitVec.ofNat w m * BitVec.ofNat w n := BitVec.ofNat_mul ..

@[uir_norm] theorem ofNat_toNat (w v : Nat) (x : BitVec v) :
    BitVec.ofNat w x.toNat = x.setWidth w := BitVec.ofNat_toNat ..

@[uir_norm] theorem setWidth_same (w : Nat) (x : BitVec w) : x.setWidth w = x :=
  BitVec.setWidth_eq x

/-- A number as a word (a cast the elaborator puts in). -/
@[uir_norm] theorem natCast_eq (w n : Nat) : ((n : Nat) : BitVec w) = BitVec.ofNat w n := rfl

@[uir_norm] theorem ofNat_boolToNat (w : Nat) (c : Bool) : BitVec.ofNat w c.toNat = bit w c := rfl

@[uir_norm] theorem ofBool_toNat (c : Bool) : (BitVec.ofBool c).toNat = c.toNat := by
  cases c <;> rfl

@[uir_norm] theorem setWidth_ofBool (w : Nat) (c : Bool) :
    (BitVec.ofBool c).setWidth w = bit w c := by
  apply BitVec.eq_of_toNat_eq
  cases c <;> simp [bit]

@[uir_norm] theorem ofBool_msb (c : Bool) : (BitVec.ofBool c).msb = c := by cases c <;> rfl

@[uir_norm] theorem bit_one_msb (c : Bool) : (bit 1 c).msb = c := by cases c <;> rfl

@[uir_norm] theorem bit_false' (w : Nat) : bit w false = 0 := rfl

/-! ### Carries and borrows (the evaluator) -/

@[uir_norm] theorem decide_carry (w : Nat) (x y : BitVec w) (c : Bool) :
    decide (2 ^ w ≤ x.toNat + y.toNat + (BitVec.ofBool c).toNat) = carry x y c := by
  rw [ofBool_toNat]; rfl

@[uir_norm] theorem decide_carry_bool (w : Nat) (x y : BitVec w) (c : Bool) :
    decide (2 ^ w ≤ x.toNat + y.toNat + c.toNat) = carry x y c := rfl

@[uir_norm] theorem decide_carry_zero (w : Nat) (x y : BitVec w) :
    decide (2 ^ w ≤ x.toNat + y.toNat + 0) = carry x y false := rfl

@[uir_norm] theorem decide_carry_none (w : Nat) (x y : BitVec w) :
    decide (2 ^ w ≤ x.toNat + y.toNat) = carry x y false := rfl

/-! `adc r, 0` and `addCarry x 0 c`: the evaluator has already made the zero operand's number a
`0`. -/

@[uir_norm] theorem decide_carry_mid (w : Nat) (x : BitVec w) (c : Bool) :
    decide (2 ^ w ≤ x.toNat + 0 + (BitVec.ofBool c).toNat) = carry x 0 c := by
  rw [ofBool_toNat]; simp [carry]

@[uir_norm] theorem decide_carry_mid_bool (w : Nat) (x : BitVec w) (c : Bool) :
    decide (2 ^ w ≤ x.toNat + 0 + c.toNat) = carry x 0 c := by
  simp [carry]

@[uir_norm] theorem decide_carry_left (w : Nat) (y : BitVec w) (c : Bool) :
    decide (2 ^ w ≤ 0 + y.toNat + (BitVec.ofBool c).toNat) = carry 0 y c := by
  rw [ofBool_toNat]; simp [carry]

@[uir_norm] theorem decide_carry_left_bool (w : Nat) (y : BitVec w) (c : Bool) :
    decide (2 ^ w ≤ 0 + y.toNat + c.toNat) = carry 0 y c := by
  simp [carry]

theorem toNat_width_one (c : BitVec 1) : c.toNat = c.msb.toNat := by
  have h : ∀ c : BitVec 1, c.toNat = c.msb.toNat := by decide
  exact h c

@[uir_norm] theorem decide_carry_word (w : Nat) (x y : BitVec w) (c : BitVec 1) :
    decide (2 ^ w ≤ x.toNat + y.toNat + c.toNat) = carry x y c.msb := by
  rw [toNat_width_one]; rfl

@[uir_norm] theorem decide_borrow (w : Nat) (x y : BitVec w) (c : Bool) :
    decide (x.toNat < y.toNat + (BitVec.ofBool c).toNat) = borrow x y c := by
  rw [ofBool_toNat]; rfl

@[uir_norm] theorem decide_borrow_bool (w : Nat) (x y : BitVec w) (c : Bool) :
    decide (x.toNat < y.toNat + c.toNat) = borrow x y c := rfl

@[uir_norm] theorem decide_borrow_zero (w : Nat) (x y : BitVec w) :
    decide (x.toNat < y.toNat + 0) = borrow x y false := rfl

@[uir_norm] theorem decide_borrow_none (w : Nat) (x y : BitVec w) :
    decide (x.toNat < y.toNat) = borrow x y false := rfl

@[uir_norm] theorem decide_borrow_word (w : Nat) (x y : BitVec w) (c : BitVec 1) :
    decide (x.toNat < y.toNat + c.toNat) = borrow x y c.msb := by
  rw [toNat_width_one]; rfl

/-- `subBorrow`'s difference. -/
@[uir_norm] theorem ofInt_sub_sub (w : Nat) (x y : BitVec w) (c : Nat) :
    BitVec.ofInt w ((x.toNat : Int) - (y.toNat : Int) - (c : Int)) = x - y - BitVec.ofNat w c := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_natCast,
    ofInt_sub_toNat, ← BitVec.sub_eq_add_neg]

/-- `mulWide`'s high word. -/
@[uir_norm] theorem ofNat_mul_shift (w : Nat) (x y : BitVec w) :
    BitVec.ofNat w ((x.toNat * y.toNat) >>> w) = mulHi x y := rfl

/-! ### The machine's flags -/

@[uir_norm] theorem addSpec_CF (w : Nat) (x y : BitVec w) :
    (addSpec x y).snd.CF = carry x y false := by
  have hx := x.isLt
  have hy := y.isLt
  simp only [addSpec, carry, BitVec.toNat_add, Bool.toNat_false, Nat.add_zero]
  by_cases h : 2 ^ w ≤ x.toNat + y.toNat
  · have : (x.toNat + y.toNat) % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
    simp only [h, decide_true, decide_eq_true_eq, ne_eq]
    omega
  · simp only [h, decide_false, decide_eq_false_iff_not, ne_eq, Decidable.not_not]
    exact Nat.mod_eq_of_lt (by omega)

@[uir_norm] theorem adcSpec_CF (w : Nat) (c : Bool) (x y : BitVec w) :
    (adcSpec c x y).snd.CF = carry x y c := by
  have hx := x.isLt
  have hy := y.isLt
  simp only [adcSpec, carry, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_add_mod,
    Nat.add_mod_mod]
  by_cases h : 2 ^ w ≤ x.toNat + y.toNat + c.toNat
  · have : (x.toNat + y.toNat + c.toNat) % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
    simp only [h, decide_true, decide_eq_true_eq, ne_eq]
    omega
  · simp only [h, decide_false, decide_eq_false_iff_not, ne_eq, Decidable.not_not]
    exact Nat.mod_eq_of_lt (by omega)

@[uir_norm] theorem subSpec_CF (w : Nat) (x y : BitVec w) :
    (subSpec x y).snd.CF = borrow x y false := by
  simp [subSpec, borrow]

@[uir_norm] theorem cmpSpec_CF (w : Nat) (x y : BitVec w) :
    (cmpSpec x y).CF = borrow x y false := by
  simp [cmpSpec, subSpec, borrow]

@[uir_norm] theorem sbbSpec_CF (w : Nat) (c : Bool) (x y : BitVec w) :
    (sbbSpec c x y).snd.CF = borrow x y c := by
  simp [sbbSpec, borrow]

/-! ### Truth values as words (the machine) -/

/-- `setcc`. -/
@[uir_norm] theorem ite_bit (w : Nat) (c : Bool) :
    (if c = true then (1 : BitVec w) else 0) = bit w c := by
  cases c <;> rfl

@[uir_norm] theorem setWidth_mergeGPR8 (v : BitVec 8) (x : BitVec 64) :
    (mergeGPR 8 v x).setWidth 8 = v := X86Proofs.setWidth_mergeGPR8 v x

/-- `xor r, r; setcc r8`. -/
@[uir_norm] theorem mergeGPR8_bit_zero (c : Bool) : mergeGPR 8 (bit 8 c) 0 = bit 64 c := by
  cases c <;> decide

@[uir_norm] theorem setWidth_bit (w v : Nat) (c : Bool) (h : 0 < w) :
    (bit w c).setWidth v = bit v c := by
  apply BitVec.eq_of_toNat_eq
  have := bit_toNat w c h
  simp only [BitVec.toNat_setWidth, this]
  simp [bit]

/-! ### Top bits and masks -/

/-- A shift right by the width less one is the top bit. -/
@[uir_norm] theorem ushiftRight_msb (w k : Nat) (x : BitVec w) (h : k + 1 = w) :
    x >>> k = bit w x.msb := by
  subst h
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bit_toNat _ _ (by omega),
    BitVec.msb_eq_decide]
  simp only [Nat.add_sub_cancel]
  rw [Nat.pow_succ] at hx
  by_cases h : 2 ^ k ≤ x.toNat
  · simp only [h, decide_true, Bool.toNat_true]
    apply Nat.div_eq_of_lt_le <;> omega
  · simp only [h, decide_false, Bool.toNat_false]
    exact Nat.div_eq_of_lt (by omega)

@[uir_norm] theorem zero_sub (w : Nat) (x : BitVec w) : 0 - x = -x := BitVec.zero_sub x

theorem neg_bit (w : Nat) (c : Bool) : -(bit w c) = if c then BitVec.allOnes w else 0 := by
  cases c
  · simp [bit]
  · simp only [bit_true, ite_true]
    exact BitVec.neg_one_eq_allOnes

/-- `sar` of a mask. -/
@[uir_norm] theorem sshiftRight_neg_bit (w k : Nat) (c : Bool) :
    (-(bit w c)).sshiftRight k = -(bit w c) := by
  rw [neg_bit]
  cases c
  · simp
  · by_cases hw : 0 < w
    · rw [BitVec.sshiftRight_eq_of_msb_true (by simp [BitVec.msb_allOnes, hw])]
      simp
    · have : w = 0 := by omega
      subst this
      exact Subsingleton.elim _ _

@[uir_norm] theorem msb_neg_bit (w : Nat) (c : Bool) (h : 0 < w) : (-(bit w c)).msb = c := by
  rw [neg_bit]
  cases c <;> simp [BitVec.msb_allOnes, h]

@[uir_norm] theorem msb_bit (w : Nat) (c : Bool) (h : 1 < w) : (bit w c).msb = false := by
  rw [BitVec.msb_eq_decide, bit_toNat w c (by omega)]
  have := toNat_le_one c
  have : 2 ≤ 2 ^ (w - 1) := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ w - 1 by omega)
    simpa using this
  simp only [decide_eq_false_iff_not]
  omega

@[uir_norm] theorem msb_and (w : Nat) (x y : BitVec w) : (x &&& y).msb = (x.msb && y.msb) :=
  BitVec.msb_and

@[uir_norm] theorem msb_or (w : Nat) (x y : BitVec w) : (x ||| y).msb = (x.msb || y.msb) :=
  BitVec.msb_or

@[uir_norm] theorem msb_xor (w : Nat) (x y : BitVec w) : (x ^^^ y).msb = (x.msb ^^ y.msb) :=
  BitVec.msb_xor

@[uir_norm] theorem msb_not (w : Nat) (x : BitVec w) (h : 0 < w) : (~~~x).msb = !x.msb := by
  simp [BitVec.msb_not, h]

/-! ### Operations with 0 and all ones -/

@[uir_norm] theorem add_zero (w : Nat) (x : BitVec w) : x + 0 = x := BitVec.add_zero x
@[uir_norm] theorem zero_add (w : Nat) (x : BitVec w) : 0 + x = x := BitVec.zero_add x
@[uir_norm] theorem sub_zero (w : Nat) (x : BitVec w) : x - 0 = x := BitVec.sub_zero x
@[uir_norm] theorem and_zero (w : Nat) (x : BitVec w) : x &&& 0 = 0 := BitVec.and_zero
@[uir_norm] theorem zero_and (w : Nat) (x : BitVec w) : 0 &&& x = 0 := BitVec.zero_and
@[uir_norm] theorem or_zero (w : Nat) (x : BitVec w) : x ||| 0 = x := BitVec.or_zero
@[uir_norm] theorem zero_or (w : Nat) (x : BitVec w) : 0 ||| x = x := BitVec.zero_or
@[uir_norm] theorem xor_zero (w : Nat) (x : BitVec w) : x ^^^ 0 = x := BitVec.xor_zero
@[uir_norm] theorem zero_xor (w : Nat) (x : BitVec w) : 0 ^^^ x = x := BitVec.zero_xor
@[uir_norm] theorem neg_zero (w : Nat) : -(0 : BitVec w) = 0 := BitVec.neg_zero w

@[uir_norm] theorem and_allOnes (w : Nat) (x k : BitVec w) (h : k = BitVec.allOnes w) :
    x &&& k = x := by subst h; exact BitVec.and_allOnes
@[uir_norm] theorem allOnes_and (w : Nat) (x k : BitVec w) (h : k = BitVec.allOnes w) :
    k &&& x = x := by subst h; exact BitVec.allOnes_and
@[uir_norm] theorem or_allOnes (w : Nat) (x k : BitVec w) (h : k = BitVec.allOnes w) :
    x ||| k = k := by subst h; exact BitVec.or_allOnes
@[uir_norm] theorem allOnes_or (w : Nat) (x k : BitVec w) (h : k = BitVec.allOnes w) :
    k ||| x = k := by subst h; exact BitVec.allOnes_or

@[uir_norm] theorem and_false (a : Bool) : (a && false) = false := Bool.and_false a
@[uir_norm] theorem false_and (a : Bool) : (false && a) = false := Bool.false_and a
@[uir_norm] theorem and_true (a : Bool) : (a && true) = a := Bool.and_true a
@[uir_norm] theorem true_and (a : Bool) : (true && a) = a := Bool.true_and a
@[uir_norm] theorem or_false (a : Bool) : (a || false) = a := Bool.or_false a
@[uir_norm] theorem false_or (a : Bool) : (false || a) = a := Bool.false_or a
@[uir_norm] theorem or_true (a : Bool) : (a || true) = true := Bool.or_true a
@[uir_norm] theorem true_or (a : Bool) : (true || a) = true := Bool.true_or a
@[uir_norm] theorem not_true : (!true) = false := rfl
@[uir_norm] theorem not_false : (!false) = true := rfl
@[uir_norm] theorem not_not (a : Bool) : (!!a) = a := Bool.not_not a

/-! ### Widths: a 32-bit operation in a 64-bit register -/

/-- A truncation of a zero extension, or of a truncation. -/
@[uir_norm] theorem setWidth_setWidth (w v u : Nat) (x : BitVec w) (h : u ≤ v) :
    (x.setWidth v).setWidth u = x.setWidth u := BitVec.setWidth_setWidth_of_le x h

@[uir_norm] theorem setWidth_add (w v : Nat) (x y : BitVec w) (h : v ≤ w) :
    (x + y).setWidth v = x.setWidth v + y.setWidth v := BitVec.setWidth_add x y h

/-- A truncation or an extension of a zero extension. -/
@[uir_norm] theorem setWidth_setWidth_ext (w v u : Nat) (x : BitVec w) (h : w ≤ v) :
    (x.setWidth v).setWidth u = x.setWidth u := by
  apply BitVec.eq_of_toNat_eq
  have hx : x.toNat < 2 ^ v := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) h)
  simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]

/-! A shift right goes into a bitwise operation (a byte of a word that is a disjunction of two
values: each of its halves on its own), except the shift by the width less one, which is the top
bit (`ushiftRight_msb`). -/

@[uir_norm] theorem ushiftRight_or (w k : Nat) (x y : BitVec w) (_h : k + 1 < w) :
    (x ||| y) >>> k = x >>> k ||| y >>> k := BitVec.ushiftRight_or_distrib ..

@[uir_norm] theorem ushiftRight_and (w k : Nat) (x y : BitVec w) (_h : k + 1 < w) :
    (x &&& y) >>> k = x >>> k &&& y >>> k := BitVec.ushiftRight_and_distrib ..

@[uir_norm] theorem ushiftRight_xor (w k : Nat) (x y : BitVec w) (_h : k + 1 < w) :
    (x ^^^ y) >>> k = x >>> k ^^^ y >>> k := BitVec.ushiftRight_xor_distrib ..

@[uir_norm] theorem setWidth_mul (w v : Nat) (x y : BitVec w) (h : v ≤ w) :
    (x * y).setWidth v = x.setWidth v * y.setWidth v := BitVec.setWidth_mul x y h

@[uir_norm] theorem setWidth_neg (w v : Nat) (x : BitVec w) (h : v ≤ w) :
    (-x).setWidth v = -(x.setWidth v) := BitVec.setWidth_neg_of_le h

@[uir_norm] theorem setWidth_sub (w v : Nat) (x y : BitVec w) (h : v ≤ w) :
    (x - y).setWidth v = x.setWidth v + -(y.setWidth v) := by
  rw [BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ h, BitVec.setWidth_neg_of_le h]

@[uir_norm] theorem setWidth_and (w v : Nat) (x y : BitVec w) :
    (x &&& y).setWidth v = x.setWidth v &&& y.setWidth v := BitVec.setWidth_and
@[uir_norm] theorem setWidth_or (w v : Nat) (x y : BitVec w) :
    (x ||| y).setWidth v = x.setWidth v ||| y.setWidth v := BitVec.setWidth_or
@[uir_norm] theorem setWidth_xor (w v : Nat) (x y : BitVec w) :
    (x ^^^ y).setWidth v = x.setWidth v ^^^ y.setWidth v := BitVec.setWidth_xor

/-- A shift left by a numeral is a product by a numeral (an index incremented, then scaled,
against a pointer advanced; `x <<< 1` against `x + x`): the polynomial leaf's. -/
@[uir_norm] theorem shiftLeft_mul (w k : Nat) (x : BitVec w) (_h : IsLit k) :
    x <<< k = x * BitVec.ofNat w (2 ^ k) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_twoPow]

/-- A numeral subtracted is its negation added (`lea r, [x - c]` against `c' + x`). -/
@[uir_norm] theorem sub_lit (w n : Nat) (x : BitVec w) (_h : IsLit n) :
    x - BitVec.ofNat w n = x + -(BitVec.ofNat w n) := BitVec.sub_eq_add_neg ..

@[uir_norm] theorem ushiftRight_zero (w : Nat) (x : BitVec w) : x >>> 0 = x :=
  BitVec.ushiftRight_zero x

/-- Bits `[s, s + n)` of a word: one form. -/
@[uir_norm] theorem extractLsb'_eq (w s n : Nat) (x : BitVec w) :
    x.extractLsb' s n = (x >>> s).setWidth n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat]

/-! ### Products, double shifts (the machine) -/

@[uir_norm] theorem mulResult_fst (w : Nat) (x y : BitVec w) : (mulResult x y).1 = x * y :=
  X86Proofs.mulResult_fst x y

@[uir_norm] theorem mulResult_snd (w : Nat) (x y : BitVec w) : (mulResult x y).2 = mulHi x y := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hy := y.isLt
  have hlt : x.toNat * y.toNat < 2 ^ (w + w) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul'' hx hy
  simp only [mulResult, mulHi, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

@[uir_norm] theorem shldResult_eq (w c : Nat) (x y : BitVec w) :
    shldResult c x y = x <<< c ||| y >>> (w - c) := rfl

@[uir_norm] theorem shrdResult_eq (w c : Nat) (x y : BitVec w) :
    shrdResult c x y = x >>> c ||| y <<< (w - c) := rfl

/-! ### Truth values as words: constant-time `Choice` bytes -/

@[uir_norm] theorem ite_bit_false (w : Nat) (c : Bool) :
    (if c = false then (1 : BitVec w) else 0) = bit w (!c) := by
  cases c <;> rfl

@[uir_norm] theorem bit_and_one (w : Nat) (c : Bool) : bit w c &&& 1 = bit w c := by
  cases c <;> simp [bit]

@[uir_norm] theorem one_and_bit (w : Nat) (c : Bool) : 1 &&& bit w c = bit w c := by
  cases c <;> simp [bit]

@[uir_norm] theorem bit_xor_one (w : Nat) (c : Bool) : bit w c ^^^ 1 = bit w (!c) := by
  cases c <;> simp [bit]

@[uir_norm] theorem one_xor_bit (w : Nat) (c : Bool) : 1 ^^^ bit w c = bit w (!c) := by
  cases c <;> simp [bit]

@[uir_norm] theorem neg_bit_and_one (w : Nat) (c : Bool) : -(bit w c) &&& 1 = bit w c := by
  rw [neg_bit]
  cases c <;> simp [bit]

@[uir_norm] theorem bit_and_bit (w : Nat) (a b : Bool) : bit w a &&& bit w b = bit w (a && b) := by
  cases a <;> cases b <;> simp [bit]

@[uir_norm] theorem neg_bit_and_bit (w : Nat) (a b : Bool) :
    -(bit w a) &&& bit w b = bit w (a && b) := by
  rw [neg_bit]
  cases a <;> cases b <;> simp [bit]

@[uir_norm] theorem bit_and_neg_bit (w : Nat) (a b : Bool) :
    bit w a &&& -(bit w b) = bit w (a && b) := by
  rw [neg_bit]
  cases a <;> cases b <;> simp [bit]

/-! A conjunction of masks, truth values' words and numerals, whatever its grouping (a `Choice`
byte widened and masked again). -/

@[uir_norm] theorem and_bit_and_bit (w : Nat) (x : BitVec w) (a b : Bool) :
    (x &&& bit w a) &&& bit w b = x &&& bit w (a && b) := by
  rw [BitVec.and_assoc, bit_and_bit]

@[uir_norm] theorem and_neg_bit_and_bit (w : Nat) (x : BitVec w) (a b : Bool) :
    (x &&& -(bit w a)) &&& bit w b = x &&& bit w (a && b) := by
  rw [BitVec.and_assoc, neg_bit_and_bit]

@[uir_norm] theorem and_bit_and_neg_bit (w : Nat) (x : BitVec w) (a b : Bool) :
    (x &&& bit w a) &&& -(bit w b) = x &&& bit w (a && b) := by
  rw [BitVec.and_assoc, bit_and_neg_bit]

@[uir_norm] theorem and_neg_bit_and_one (w : Nat) (x : BitVec w) (a : Bool) :
    (x &&& -(bit w a)) &&& 1 = x &&& bit w a := by
  rw [BitVec.and_assoc, neg_bit_and_one]

@[uir_norm] theorem and_bit_and_one (w : Nat) (x : BitVec w) (a : Bool) :
    (x &&& bit w a) &&& 1 = x &&& bit w a := by
  rw [BitVec.and_assoc, bit_and_one]

/-- A numeral with its low bit set, on a truth value's word. -/
@[uir_norm] theorem lit_and_bit (w n : Nat) (a : Bool) (_h : IsLit n)
    (h : BitVec.ofNat w n &&& 1 = 1) : BitVec.ofNat w n &&& bit w a = bit w a := by
  cases a
  · simp [bit]
  · simpa [bit] using h

@[uir_norm] theorem bit_and_lit (w n : Nat) (a : Bool) (_h : IsLit n)
    (h : BitVec.ofNat w n &&& 1 = 1) : bit w a &&& BitVec.ofNat w n = bit w a := by
  rw [BitVec.and_comm]; exact lit_and_bit w n a _h h

@[uir_norm] theorem bit_or_bit (w : Nat) (a b : Bool) : bit w a ||| bit w b = bit w (a || b) := by
  cases a <;> cases b <;> simp [bit]

@[uir_norm] theorem bit_xor_bit (w : Nat) (a b : Bool) : bit w a ^^^ bit w b = bit w (a ^^ b) := by
  cases a <;> cases b <;> simp [bit]

/-- A mask made in 32 bits and zero-extended (`sbb eax, eax` and the like): the low half of the
64-bit mask. -/
@[uir_norm] theorem setWidth_neg_bit (w v : Nat) (c : Bool) :
    (-(bit w c)).setWidth v = (BitVec.allOnes w).setWidth v &&& -(bit v c) := by
  rw [neg_bit, neg_bit]
  cases c
  · simp
  · simp only [ite_true]
    rw [BitVec.and_allOnes]

/-! ### Pair rules -/

@[uir_align] theorem carry_comm (w : Nat) (x y : BitVec w) (c : Bool) :
    carry x y c = carry y x c := UirRefine.carry_comm x y c

@[uir_align] theorem mul_comm (w : Nat) (x y : BitVec w) : x * y = y * x := BitVec.mul_comm x y

@[uir_align] theorem mulHi_comm (w : Nat) (x y : BitVec w) : mulHi x y = mulHi y x := by
  simp only [mulHi, Nat.mul_comm x.toNat]

end X86Proofs.UirRefine.Rules
