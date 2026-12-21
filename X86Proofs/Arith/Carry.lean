import X86Proofs.Instructions.Add.Operation
import X86Proofs.Instructions.Adc.Operation
import X86Proofs.Instructions.Sub.Operation
import X86Proofs.Instructions.Sbb.Operation
import X86Proofs.Instructions.Cmp.Operation
import X86Proofs.Instructions.Mul.Operation
import X86Proofs.Instructions.Shld.Operation
import X86Proofs.Instructions.Shrd.Operation

/-!
# Carries, borrows and double-width products, as natural numbers

One equation per instruction, with no case split: the carry of `add` and `adc`, the borrow of
`sub`, `sbb` and `cmp`, the high word of `mul`, and the double shifts `shld` and `shrd`. Also
`limbsValue`, the number that a list of words is, least significant word first.
-/

namespace X86Proofs

variable {n : Nat}

/-- A flag as a word (`adc`'s and `sbb`'s carry in) is the flag as a number. -/
theorem toNat_ofNat_boolToNat (hn : 0 < n) (c : Bool) : (BitVec.ofNat n c.toNat).toNat = c.toNat := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Bool.toNat_le c) (Nat.one_lt_two_pow (Nat.ne_of_gt hn)))

private theorem toNat_decide_ne_mod {a m : Nat} (hm : 0 < m) (ha : a < 2 * m) :
    (decide (a % m ≠ a)).toNat = a / m := by
  by_cases h : a < m
  · rw [Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]; simp
  · have hd : a / m = 1 := by
      rw [Nat.div_eq_iff hm]; omega
    have hne : a % m ≠ a := by
      have := Nat.mod_lt a hm; omega
    rw [hd]; simp [hne]

/-! ### Addition -/

/-- `add`'s carry out is the sum's quotient by the word size. -/
theorem addSpec_carry (x y : BitVec n) : (addSpec x y).2.CF.toNat = (x.toNat + y.toNat) / 2 ^ n := by
  simp only [addSpec, BitVec.toNat_add]
  exact toNat_decide_ne_mod (Nat.two_pow_pos n) (by have := x.isLt; have := y.isLt; omega)

/-- `add`: the result and the carry out make the sum. -/
theorem add_toNat_carry (x y : BitVec n) :
    (x + y).toNat + 2 ^ n * (addSpec x y).2.CF.toNat = x.toNat + y.toNat := by
  rw [addSpec_carry, BitVec.toNat_add]
  exact Nat.mod_add_div _ _

/-- `adc`'s carry out is the quotient of the sum with the carry in. -/
theorem adcSpec_carry (hn : 0 < n) (c : Bool) (x y : BitVec n) :
    (adcSpec c x y).2.CF.toNat = (x.toNat + y.toNat + c.toNat) / 2 ^ n := by
  simp only [adcSpec, BitVec.toNat_add, toNat_ofNat_boolToNat hn, Nat.mod_add_mod]
  exact toNat_decide_ne_mod (Nat.two_pow_pos n)
    (by have := x.isLt; have := y.isLt; have := Bool.toNat_le c; omega)

/-- `adc`: the result and the carry out make the sum with the carry in. -/
theorem adc_toNat_carry (hn : 0 < n) (c : Bool) (x y : BitVec n) :
    (x + y + BitVec.ofNat n c.toNat).toNat + 2 ^ n * (adcSpec c x y).2.CF.toNat =
      x.toNat + y.toNat + c.toNat := by
  rw [adcSpec_carry hn, BitVec.toNat_add, BitVec.toNat_add, toNat_ofNat_boolToNat hn,
    Nat.mod_add_mod]
  exact Nat.mod_add_div _ _

/-! ### Subtraction -/

/-- `sub`: the result and the subtrahend make the minuend, with the word size if it borrowed. -/
theorem sub_toNat_borrow (x y : BitVec n) :
    (x - y).toNat + y.toNat = x.toNat + 2 ^ n * (subSpec x y).2.CF.toNat := by
  simp only [subSpec, BitVec.toNat_sub]
  have hx := x.isLt; have hy := y.isLt
  by_cases h : x.toNat < y.toNat
  · rw [Nat.mod_eq_of_lt (by omega)]; simp [h]; omega
  · rw [show 2 ^ n - y.toNat + x.toNat = (x.toNat - y.toNat) + 2 ^ n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp [h]; omega

/-- `cmp`'s carry flag is `sub`'s: the borrow. -/
theorem cmpSpec_borrow (x y : BitVec n) : (cmpSpec x y).CF = (subSpec x y).2.CF := rfl

/-- `sbb`: the result, the subtrahend and the borrow in make the minuend, with the word size if it
borrowed. -/
theorem sbb_toNat_borrow (hn : 0 < n) (c : Bool) (x y : BitVec n) :
    (x - (y + BitVec.ofNat n c.toNat)).toNat + y.toNat + c.toNat =
      x.toNat + 2 ^ n * (sbbSpec c x y).2.CF.toNat := by
  simp only [sbbSpec, BitVec.toNat_sub, BitVec.toNat_add, toNat_ofNat_boolToNat hn]
  have hx := x.isLt; have hy := y.isLt; have hc := Bool.toNat_le c
  by_cases hfull : y.toNat + c.toNat < 2 ^ n
  · rw [Nat.mod_eq_of_lt hfull]
    by_cases h : x.toNat < y.toNat + c.toNat
    · rw [Nat.mod_eq_of_lt (by omega)]; simp [h]; omega
    · rw [show 2 ^ n - (y.toNat + c.toNat) + x.toNat = (x.toNat - (y.toNat + c.toNat)) + 2 ^ n by
        omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp [h]; omega
  · have hy' : y.toNat + c.toNat = 2 ^ n := by omega
    rw [hy', Nat.mod_self, Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt hx]
    have h : x.toNat < 2 ^ n := hx
    simp [h]; omega

/-- `sub`'s borrow out (its carry flag) as a quotient, as `addSpec_carry` is: `1` exactly when the
subtrahend exceeds the minuend. -/
theorem subSpec_borrow (x y : BitVec n) :
    (subSpec x y).2.CF.toNat = (2 ^ n - 1 - x.toNat + y.toNat) / 2 ^ n := by
  have hx := x.isLt; have hy := y.isLt
  have hp := Nat.two_pow_pos n
  simp only [subSpec]
  by_cases h : x.toNat < y.toNat
  · simp only [h, decide_true, Bool.toNat_true]
    symm; rw [Nat.div_eq_iff hp]; omega
  · simp only [h, decide_false, Bool.toNat_false]
    symm; rw [Nat.div_eq_iff hp]; omega

/-- `sbb`'s borrow out as a quotient: `1` exactly when the subtrahend with the borrow in exceeds
the minuend. -/
theorem sbbSpec_borrow (c : Bool) (x y : BitVec n) :
    (sbbSpec c x y).2.CF.toNat = (2 ^ n - 1 - x.toNat + y.toNat + c.toNat) / 2 ^ n := by
  have hx := x.isLt; have hy := y.isLt; have hc := Bool.toNat_le c
  have hp := Nat.two_pow_pos n
  simp only [sbbSpec]
  by_cases h : x.toNat < y.toNat + c.toNat
  · simp only [h, decide_true, Bool.toNat_true]
    symm; rw [Nat.div_eq_iff hp]; omega
  · simp only [h, decide_false, Bool.toNat_false]
    symm; rw [Nat.div_eq_iff hp]; omega

/-! ### Multiplication -/

/-- `mul`'s high word is the product's quotient by the word size. -/
theorem mulResult_snd_toNat (x y : BitVec n) :
    (mulResult x y).2.toNat = x.toNat * y.toNat / 2 ^ n := by
  simp only [mulResult, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hlt : x.toNat * y.toNat < 2 ^ (n + n) := by
    rw [Nat.pow_add]; exact Nat.mul_lt_mul'' x.isLt y.isLt
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt]
  exact Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hlt)

/-- `mul`: the low word (the truncated product) and the high word make the product. -/
theorem mul_toNat_high (x y : BitVec n) :
    (x * y).toNat + 2 ^ n * (mulResult x y).2.toNat = x.toNat * y.toNat := by
  rw [mulResult_snd_toNat, BitVec.toNat_mul]
  exact Nat.mod_add_div _ _

/-! ### Double shifts -/

/-- `shld x, y, c`: the low bits of `x` moved up by `c`, over the top `c` bits of `y`. -/
theorem shldResult_toNat (c : Nat) (hc : c ≤ n) (x y : BitVec n) :
    (shldResult c x y).toNat = x.toNat * 2 ^ c % 2 ^ n + y.toNat / 2 ^ (n - c) := by
  have hn : 2 ^ n = 2 ^ (n - c) * 2 ^ c := by rw [← Nat.pow_add, Nat.sub_add_cancel hc]
  have hb : y.toNat / 2 ^ (n - c) < 2 ^ c :=
    Nat.div_lt_of_lt_mul (by rw [← hn]; exact y.isLt)
  simp only [shldResult, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  rw [hn, Nat.mul_mod_mul_right, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hb]
/-- `shrd x, y, c`: `x` moved down by `c`, under the low `c` bits of `y` at the top. -/
theorem shrdResult_toNat (c : Nat) (hc : c ≤ n) (x y : BitVec n) :
    (shrdResult c x y).toNat = x.toNat / 2 ^ c + y.toNat % 2 ^ c * 2 ^ (n - c) := by
  have hn : 2 ^ n = 2 ^ c * 2 ^ (n - c) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hc]
  have hb : x.toNat / 2 ^ c < 2 ^ (n - c) :=
    Nat.div_lt_of_lt_mul (by rw [← hn]; exact x.isLt)
  simp only [shrdResult, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  rw [hn, Nat.mul_mod_mul_right, ← Nat.shiftLeft_eq, Nat.or_comm, Nat.add_comm,
    Nat.shiftLeft_add_eq_or_of_lt hb]
/-! ### Limbs -/

/-- The number a list of words is, least significant first. -/
def limbsValue : List (BitVec n) → Nat
  | [] => 0
  | x :: xs => x.toNat + 2 ^ n * limbsValue xs

@[simp] theorem limbsValue_nil : limbsValue ([] : List (BitVec n)) = 0 := rfl

@[simp] theorem limbsValue_cons (x : BitVec n) (xs : List (BitVec n)) :
    limbsValue (x :: xs) = x.toNat + 2 ^ n * limbsValue xs := rfl

theorem limbsValue_lt (xs : List (BitVec n)) : limbsValue xs < 2 ^ (n * xs.length) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [limbsValue_cons, List.length_cons, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (n * _))]
    have := x.isLt
    calc x.toNat + 2 ^ n * limbsValue xs < 2 ^ n + 2 ^ n * limbsValue xs := by omega
      _ = 2 ^ n * (limbsValue xs + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ 2 ^ n * 2 ^ (n * xs.length) := Nat.mul_le_mul_left _ ih

theorem limbsValue_append (xs ys : List (BitVec n)) :
    limbsValue (xs ++ ys) = limbsValue xs + 2 ^ (n * xs.length) * limbsValue ys := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append, limbsValue_cons, ih, limbsValue_cons, List.length_cons, Nat.mul_succ,
      Nat.pow_add, Nat.mul_add, Nat.add_assoc, Nat.mul_comm (2 ^ (n * _)) (2 ^ n), Nat.mul_assoc]

end X86Proofs
