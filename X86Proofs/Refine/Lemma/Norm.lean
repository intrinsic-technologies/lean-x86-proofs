import X86Proofs.Refine.LayoutAttr
import X86Proofs.Refine.Lemma.Store
import X86Proofs.Lift.Reg
import X86Proofs.Instructions.Cmp.Operation
import X86Proofs.Instructions.Test.Generated.RR.Triple
import X86Proofs.Instructions.And.Generated.RR.Triple
import X86Proofs.Instructions.Or.Generated.RR.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple

/-!
# The values' normal form for refinement

Simp lemmas (`refine_norm`) that `x86_refine` (`Refine/Tactic.lean`) adds to the step equations'
normal form (`Lift/Eval.lean`) to compare a lifted program's values and conditions with a user IR's:

- **Comparisons.** The flags of a `cmp` or a `sub` as the comparison a condition makes of them:
  CF as `x.toNat < y.toNat`, ZF as `x == y`, SF (`js`) as `(x - y).msb`, SF ≠ OF (`jl`) as
  `x.toInt < y.toInt` (`slt`), SF = OF (`jge`) as `y.toInt ≤ x.toInt`; then, once read, ZF or
  SF ≠ OF (`jle`) as `x.toInt ≤ y.toInt` and CF or ZF (`jbe`) as `x.toNat ≤ y.toNat`. A UIR's
  `x.slt y`, `x.sle y`, `x.ult y` and `x.ule y` read the same way.
- **Logic flags.** The flags of `test`, `and`, `or` and `xor` (`testFlags`, `andFlags`, …): ZF as
  `x == 0`, SF as `x.msb`, CF and OF clear (so SF ≠ OF is `x.msb`); `x &&& x` as `x`
  (`test r, r`).
- **Narrow values.** The low bits of an operation as the operation on the low bits (`+`, `-`, `*`,
  `&&&`, `|||`, `^^^`, `~~~`, negation, `<<<`; a 32-bit `lea`, or a 64-bit operation read at 32
  bits), and the low bits of the low bits (`(v.get 64).setWidth 32` as `v.get 32`,
  `(x.setWidth 32).setWidth 8` as `x.setWidth 8`, a value widened and narrowed back as itself),
  so that a layout's `low` atoms (`Atom.low`) rewrite them. A
  partial register's write read back (`mergeGPR`: the low `k` bits after the low `n ≥ k` were
  written are the written value's, `setWidth_mergeGPR`; bits 8–15 after the low byte was written,
  and the low byte after bits 8–15 were, are the old ones).
- **Loads.** Bits of a load, whole bytes of it, as the narrower load there
  (`extractLsb'_memLoad`, `Refine/Lemma/Store.lean`: a copy of 32-bit words as quadwords read back
  as the words). The low bits of a value shifted right, `(x >>> k).setWidth n` (a UIR's `extract`
  and `toBytes`), as `extractLsb' k n x` (a byte of a wider store read back).
- **Conditions** as propositions (`decide_eq_true_eq`, …).

For `omega` (`refine_arith`, not in the normal form), `toInt_eq_biased` reads a signed number as an
unsigned one.
-/

namespace X86Proofs.Refine

open X86Proofs X86Proofs.Lift

/-! ### Comparisons -/

/-- A difference within `2 * N` either way, read modulo `2 * N` as a signed number. -/
private theorem bmod_cases (d : Int) (N : Nat) (h1 : -(2 * (N : Int)) < d) (h2 : d < 2 * N) :
    d.bmod (2 * N) = if d < -N then d + 2 * N else if N ≤ d then d - 2 * N else d := by
  split
  · rw [← Int.add_bmod_right]
    push_cast
    exact Int.bmod_eq_of_le (by omega) (by omega)
  · split
    · rw [← Int.sub_bmod_right]
      push_cast
      exact Int.bmod_eq_of_le (by omega) (by omega)
    · exact Int.bmod_eq_of_le (by omega) (by omega)

/-- The sign of `x - y` differs from its signed overflow exactly when `x < y` as signed numbers
(what `jl` reads after `cmp` or `sub`). -/
theorem sub_msb_bne_overflow {n : Nat} (x y : BitVec n) :
    ((x - y).msb != decide ((x - y).toInt ≠ x.toInt - y.toInt)) = decide (x.toInt < y.toInt) := by
  rcases n with _ | n
  · simp [BitVec.of_length_zero, BitVec.toInt_zero]
  · have h1 := BitVec.le_two_mul_toInt (x := x)
    have h2 := BitVec.two_mul_toInt_lt (x := x)
    have h3 := BitVec.le_two_mul_toInt (x := y)
    have h4 := BitVec.two_mul_toInt_lt (x := y)
    have hp : (2 : Int) ^ (n + 1) = 2 * ((2 ^ n : Nat) : Int) := by
      push_cast
      rw [Int.pow_succ]
      omega
    have hpn : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    rw [BitVec.msb_eq_toInt, BitVec.toInt_sub, hpn]
    rw [hp] at h1 h2 h3 h4
    have hN : 0 < 2 ^ n := Nat.two_pow_pos n
    generalize 2 ^ n = N at h1 h2 h3 h4 hN ⊢
    rw [bmod_cases _ _ (by omega) (by omega)]
    split
    · rw [Bool.eq_iff_iff]
      simp only [bne_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq]
      omega
    · split
      · rw [Bool.eq_iff_iff]
        simp only [bne_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq]
        omega
      · rw [Bool.eq_iff_iff]
        simp only [bne_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq, not_true_eq_false,
          iff_false, Decidable.not_not]
        omega

section Compare

variable {n : Nat} (x y : BitVec n)

theorem subSpec_ZF : (subSpec x y).2.ZF = (x == y) := cmpSpec_ZF x y

@[refine_norm] theorem cmpSpec_CF : (cmpSpec x y).CF = decide (x.toNat < y.toNat) := rfl
@[refine_norm] theorem subSpec_CF : (subSpec x y).2.CF = decide (x.toNat < y.toNat) := rfl

@[refine_norm] theorem cmpSpec_lt :
    ((cmpSpec x y).SF != (cmpSpec x y).OF) = decide (x.toInt < y.toInt) :=
  sub_msb_bne_overflow x y

@[refine_norm] theorem cmpSpec_ge :
    ((cmpSpec x y).SF == (cmpSpec x y).OF) = decide (y.toInt ≤ x.toInt) := by
  have h := cmpSpec_lt x y
  revert h
  cases (cmpSpec x y).SF <;> cases (cmpSpec x y).OF <;> simp <;> omega

@[refine_norm] theorem subSpec_lt :
    ((subSpec x y).2.SF != (subSpec x y).2.OF) = decide (x.toInt < y.toInt) :=
  cmpSpec_lt x y

@[refine_norm] theorem subSpec_ge :
    ((subSpec x y).2.SF == (subSpec x y).2.OF) = decide (y.toInt ≤ x.toInt) :=
  cmpSpec_ge x y

/-! SF alone (`js`, `jns`) is the difference's sign bit. `simp` rewrites a term's arguments before
the term, so where SF is compared with OF (`jl`, `jge`) it is read as the sign bit first, and the
comparisons are stated of that form too (`cmpSpec_lt`, `cmpSpec_ge` are its first form, for a
`simp` without `cmpSpec_SF`). -/

/-- SF of `cmp x, y` (`js`): the sign bit of `x - y`. -/
@[refine_norm] theorem cmpSpec_SF : (cmpSpec x y).SF = (x - y).msb := rfl

/-- SF of `sub x, y`: the sign bit of `x - y`. -/
@[refine_norm] theorem subSpec_SF : (subSpec x y).2.SF = (x - y).msb := rfl

/-- SF ≠ OF of `cmp x, y` (`jl`), SF read as the sign bit. -/
@[refine_norm] theorem cmpSpec_msb_lt :
    ((x - y).msb != (cmpSpec x y).OF) = decide (x.toInt < y.toInt) :=
  cmpSpec_lt x y

/-- SF = OF of `cmp x, y` (`jge`), SF read as the sign bit. -/
@[refine_norm] theorem cmpSpec_msb_ge :
    ((x - y).msb == (cmpSpec x y).OF) = decide (y.toInt ≤ x.toInt) :=
  cmpSpec_ge x y

/-- SF ≠ OF of `sub x, y`, SF read as the sign bit. -/
@[refine_norm] theorem subSpec_msb_lt :
    ((x - y).msb != (subSpec x y).2.OF) = decide (x.toInt < y.toInt) :=
  cmpSpec_lt x y

/-- SF = OF of `sub x, y`, SF read as the sign bit. -/
@[refine_norm] theorem subSpec_msb_ge :
    ((x - y).msb == (subSpec x y).2.OF) = decide (y.toInt ≤ x.toInt) :=
  cmpSpec_ge x y

/-- ZF or SF ≠ OF (`jle`), once ZF and SF ≠ OF are read (`cmpSpec_ZF`, `cmpSpec_lt`, which `simp`
rewrites first). -/
@[refine_norm] theorem beq_or_toInt_lt :
    ((x == y) || decide (x.toInt < y.toInt)) = decide (x.toInt ≤ y.toInt) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, ← BitVec.toInt_inj]
  omega

/-- CF or ZF (`jbe`), once CF and ZF are read. -/
@[refine_norm] theorem toNat_lt_or_beq :
    (decide (x.toNat < y.toNat) || (x == y)) = decide (x.toNat ≤ y.toNat) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
  omega

/-- A signed number as an unsigned one, for `omega`: `x.toInt` is `x.toNat` plus the sign bit's
weight, modulo `2 ^ (n + 1)`, less that weight. -/
theorem toInt_eq_biased {n : Nat} (x : BitVec (n + 1)) :
    x.toInt = (((x.toNat + 2 ^ n) % 2 ^ (n + 1) : Nat) : Int) - (2 ^ n : Nat) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have hx := x.isLt
  have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
  rw [hp] at hx ⊢
  generalize 2 ^ n = N at hx ⊢
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
    push_cast
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    push_cast
    omega

end Compare

attribute [refine_norm] cmpSpec_ZF subSpec_ZF BitVec.slt_eq_decide BitVec.sle_eq_decide
  BitVec.ult_eq_decide BitVec.ule_eq_decide

/-! ### Logic flags -/

section Logic

variable {n : Nat} (x : BitVec n)

@[refine_norm] theorem testFlags_ZF : (testFlags x).ZF.getD false = (x == 0) := rfl
@[refine_norm] theorem testFlags_SF : (testFlags x).SF.getD false = x.msb := rfl
@[refine_norm] theorem testFlags_CF : (testFlags x).CF.getD false = false := rfl
@[refine_norm] theorem testFlags_OF : (testFlags x).OF.getD false = false := rfl

@[refine_norm] theorem andFlags_ZF : (andFlags x).ZF.getD false = (x == 0) := rfl
@[refine_norm] theorem andFlags_SF : (andFlags x).SF.getD false = x.msb := rfl
@[refine_norm] theorem andFlags_CF : (andFlags x).CF.getD false = false := rfl
@[refine_norm] theorem andFlags_OF : (andFlags x).OF.getD false = false := rfl

@[refine_norm] theorem orFlags_ZF : (orFlags x).ZF.getD false = (x == 0) := rfl
@[refine_norm] theorem orFlags_SF : (orFlags x).SF.getD false = x.msb := rfl
@[refine_norm] theorem orFlags_CF : (orFlags x).CF.getD false = false := rfl
@[refine_norm] theorem orFlags_OF : (orFlags x).OF.getD false = false := rfl

@[refine_norm] theorem xorFlags_ZF : (xorFlags x).ZF.getD false = (x == 0) := rfl
@[refine_norm] theorem xorFlags_SF : (xorFlags x).SF.getD false = x.msb := rfl
@[refine_norm] theorem xorFlags_CF : (xorFlags x).CF.getD false = false := rfl
@[refine_norm] theorem xorFlags_OF : (xorFlags x).OF.getD false = false := rfl

end Logic

attribute [refine_norm] BitVec.and_self Bool.bne_false beq_false

/-! ### Narrow values -/

/-- The low `n` bits of a value's low `m` bits, `n ≤ m`, are its low `n` bits. -/
@[refine_norm] theorem setWidth_get {n m : Nat} (v : Value) (h : n ≤ m) :
    (v.get m).setWidth n = v.get n := by
  simp only [Value.get, BitVec.setWidth_setWidth_of_le _ h]

/-- A value widened and narrowed back is itself. -/
@[refine_norm] theorem setWidth_setWidth_self {n m : Nat} (x : BitVec n) (h : n ≤ m) :
    (x.setWidth m).setWidth n = x := by
  rw [BitVec.setWidth_setWidth_of_le _ h, BitVec.setWidth_eq]

/-- The low `k` bits of a value's low `m` bits, `k ≤ m`, are its low `k` bits (a byte stored from
a 32-bit register's arithmetic). -/
@[refine_norm] theorem setWidth_setWidth_narrow {n m k : Nat} (x : BitVec n) (h : k ≤ m) :
    (x.setWidth m).setWidth k = x.setWidth k :=
  BitVec.setWidth_setWidth_of_le _ h

section Low

variable {w k : Nat} (x y : BitVec w)

/-! The low `k` bits of an operation on `w` bits, `k ≤ w`, as the operation on the low bits (with
`BitVec.setWidth_add`, `setWidth_mul`, `setWidth_not`, `setWidth_neg_of_le`,
`setWidth_shiftLeft_of_le`); only narrowing, so that a value widened into a register stays as
written. -/

@[refine_norm] theorem setWidth_sub (h : k ≤ w) :
    (x - y).setWidth k = x.setWidth k - y.setWidth k := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ h,
    BitVec.setWidth_neg_of_le h]

@[refine_norm] theorem setWidth_and_of_le (_ : k ≤ w) :
    (x &&& y).setWidth k = x.setWidth k &&& y.setWidth k := BitVec.setWidth_and

@[refine_norm] theorem setWidth_or_of_le (_ : k ≤ w) :
    (x ||| y).setWidth k = x.setWidth k ||| y.setWidth k := BitVec.setWidth_or

@[refine_norm] theorem setWidth_xor_of_le (_ : k ≤ w) :
    (x ^^^ y).setWidth k = x.setWidth k ^^^ y.setWidth k := BitVec.setWidth_xor

end Low

attribute [refine_norm] BitVec.setWidth_add BitVec.setWidth_mul BitVec.setWidth_not
  BitVec.setWidth_neg_of_le BitVec.setWidth_shiftLeft_of_le

/-- The low `k` bits of a register after its low `n` bits were written (`mergeGPR`: a byte, a word,
a doubleword zero-extended), `k ≤ n ≤ 64`, are the written value's. -/
@[refine_norm] theorem setWidth_mergeGPR {k n : Nat} (v : BitVec n) (x : BitVec 64) (hk : k ≤ n)
    (hn : n ≤ 64) : (mergeGPR n v x).setWidth k = v.setWidth k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  unfold mergeGPR
  split
  · subst_vars
    simp [BitVec.getLsbD_setWidth]
    omega
  · rw [getLsbD_setSlice _ _ _ _ _ (by omega)]
    simp
    intro h; omega

attribute [refine_norm] extractLsb'_mergeGPR8 setWidth_setSlice_high

/-! ### Loads -/

attribute [refine_norm] extractLsb'_memLoad

/-- Bits from bit `k` of a value, as a UIR's `extract k n` and `toBytes` write them,
`(x >>> k).setWidth n`, are `extractLsb' k n x`, as a byte read back from a wider store is (and,
at `k = 0`, `x.setWidth n`, below): one form for both. -/
@[refine_norm] theorem setWidth_ushiftRight_eq_extractLsb' {w : Nat} (x : BitVec w) (k n : Nat) :
    (x >>> k).setWidth n = x.extractLsb' k n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.extractLsb',
    Nat.shiftRight_eq_div_pow]

attribute [refine_norm] BitVec.ushiftRight_zero

/-- Bits from bit 0 are the low bits: a narrow load of the low bytes of a stored 64-bit register
(`mov [rsp+8], rax` … `add ecx, [rsp+8]`) is read as `extractLsb' 0 32` of the stored value
(`memLoad_memStore_within`), which a UIR writes as the value's low 32 bits. After
`extractLsb'_memLoad` (bits of a load that is still a load are the narrower load). -/
@[refine_norm low] theorem extractLsb'_zero_eq_setWidth {w : Nat} (x : BitVec w) (n : Nat) :
    x.extractLsb' 0 n = x.setWidth n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, Nat.zero_add, hi, decide_true,
    Bool.true_and]

/-! ### Conditions -/

attribute [refine_norm] Bool.or_eq_true Bool.and_eq_true Bool.or_eq_false_iff
  Bool.and_eq_false_iff decide_eq_true_eq beq_iff_eq bne_iff_ne Bool.not_eq_true'
  decide_eq_false_iff_not ne_eq beq_eq_false_iff_ne

end X86Proofs.Refine
