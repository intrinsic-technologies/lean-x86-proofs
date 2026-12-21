/-!
# The core vocabulary of `uir_align`'s normal form

A source-level value and the compiled one state a carry, a borrow or a top bit each in its own
way: the UIR's evaluator as `decide (2 ^ w ≤ a.toNat + b.toNat + c.toNat)`, the lifted code by a
flag of `adc`, the source by a shift of a bitwise expression. The alignment
(`Uir/Refine/Align.lean`) first rewrites both sides into one small vocabulary, by the lemmas
tagged `@[uir_norm]` (`Uir/Refine/Rules.lean`), and compares what is left. The vocabulary:

| Term | Meaning |
|---|---|
| `bit w c` | the truth value `c` as a word of `w` bits: 0 or 1 |
| `carry x y c` | the carry out of `x + y + c` |
| `borrow x y c` | the borrow out of `x - y - c` |
| `x.msb` | a word's top bit (core's `BitVec.msb`) |
| `mulHi x y`, `smulHi x y` | the high word of the exact product, unsigned and signed (the low word is `x * y`) |
| `x.setWidth v`, `x.signExtend v` | truncation and zero extension, sign extension (core's) |

with `+`, `-`, `*`, unary `-`, `&&&`, `|||`, `^^^`, `~~~`, shifts and rotations by numerals on
words, and `&&`, `||`, `!`, `^^` on truth values. The native alignment's evaluator knows each of
these; a term outside the vocabulary is to it a function it knows nothing of.

The lemmas here are the vocabulary's basic facts, which the rules and the arithmetic leaf
(`uir_leaf`) are proved from.
-/

namespace X86Proofs.UirRefine

/-- A truth value as a word: 0 or 1. -/
def bit (w : Nat) (c : Bool) : BitVec w := BitVec.ofNat w c.toNat

/-- The carry out of `x + y + c`. -/
def carry {w : Nat} (x y : BitVec w) (c : Bool) : Bool :=
  decide (2 ^ w ≤ x.toNat + y.toNat + c.toNat)

/-- The borrow out of `x - y - c`. -/
def borrow {w : Nat} (x y : BitVec w) (c : Bool) : Bool :=
  decide (x.toNat < y.toNat + c.toNat)

/-- The high word of the exact unsigned product. -/
def mulHi {w : Nat} (x y : BitVec w) : BitVec w := BitVec.ofNat w ((x.toNat * y.toNat) >>> w)

/-- The high word of the exact signed product. -/
def smulHi {w : Nat} (x y : BitVec w) : BitVec w := BitVec.ofInt w ((x.toInt * y.toInt) >>> w)

theorem bit_false (w : Nat) : bit w false = 0 := rfl

theorem bit_true (w : Nat) : bit w true = 1 := rfl

theorem toNat_le_one (c : Bool) : c.toNat ≤ 1 := by cases c <;> decide

theorem bit_toNat (w : Nat) (c : Bool) (h : 0 < w) : (bit w c).toNat = c.toNat := by
  have : 2 ≤ 2 ^ w := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) h
    simpa using this
  have := toNat_le_one c
  simp only [bit, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem carry_comm {w : Nat} (x y : BitVec w) (c : Bool) : carry x y c = carry y x c := by
  simp only [carry, Nat.add_comm x.toNat]

theorem carry_toNat {w : Nat} (x y : BitVec w) (c : Bool) :
    (carry x y c).toNat = (x.toNat + y.toNat + c.toNat) / 2 ^ w := by
  have hx := x.isLt
  have hy := y.isLt
  have hc := toNat_le_one c
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  by_cases h : 2 ^ w ≤ x.toNat + y.toNat + c.toNat
  · simp only [carry, h, decide_true, Bool.toNat_true]
    have h2 : x.toNat + y.toNat + c.toNat < 2 * 2 ^ w := by omega
    have : (x.toNat + y.toNat + c.toNat) / 2 ^ w = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    omega
  · simp only [carry, h, decide_false, Bool.toNat_false]
    exact (Nat.div_eq_of_lt (by omega)).symm

theorem borrow_toNat {w : Nat} (x y : BitVec w) (c : Bool) :
    (borrow x y c).toNat = if x.toNat < y.toNat + c.toNat then 1 else 0 := by
  by_cases h : x.toNat < y.toNat + c.toNat <;> simp [borrow, h]

/-- The sum with a carry in, and its carry out, as numbers. -/
theorem carry_step {w : Nat} (x y : BitVec w) (c : Bool) (h : 0 < w) :
    (x + y + bit w c).toNat + 2 ^ w * (carry x y c).toNat = x.toNat + y.toNat + c.toNat := by
  rw [carry_toNat, BitVec.toNat_add, BitVec.toNat_add, bit_toNat w c h, Nat.mod_add_mod]
  exact Nat.mod_add_div _ _

end X86Proofs.UirRefine
