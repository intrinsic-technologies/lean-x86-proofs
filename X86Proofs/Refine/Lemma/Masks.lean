import X86Proofs.Refine.ArithAttr

/-!
# Bit masks as arithmetic

`omega` reads `+`, `*`, `/` and `%` by literals, not `&&&`. Lifted code masks with literals: the low
bits (`and eax, 7`: `x &&& (2 ^ k - 1)`) and an alignment (`and rsp, -16`: `x &&& -(2 ^ k)`, as a
number `2 ^ w - 2 ^ k`). This module states both as arithmetic and rewrites them so, in the simp
set `refine_arith_simp` (`Refine/ArithAttr.lean`), a module of its own so that the change is easy to
isolate.

- **Lemmas.** `and_low`: `x &&& n = x % m` for `n + 1 = m = 2 ^ k`; `and_two_pow_sub_two_pow`:
  `x &&& (2 ^ w - 2 ^ k) = 2 ^ k * (x / 2 ^ k % 2 ^ (w - k))` for `k ≤ w` (bits `k` to `w - 1`);
  `and_high`, the same with the powers as literals.
- **Simprocs** (`refine_arith_simp`). `reduceAndMask`: `x &&& n` on numbers, `n` a ground term (a
  literal, or `c % 2 ^ 64` as `bitvec_to_nat` leaves a bit-vector literal's number), either side;
  `reduceToNatAndMask`: `(x &&& c).toNat` for a bit-vector literal `c`, before `bitvec_to_nat`
  splits it. Each rewrites a low mask to `x % 2 ^ k` and a high one to `2 ^ k * (x / 2 ^ k % 2 ^ (w - k))`,
  the powers as literals, and leaves any other mask.

`refine_arith` reads `bitvec_to_nat` (core's set, `bv_omega`'s) before `omega`, and the user's
lemmas (`refine_arith [Masks.reduceToNatAndMask]`, before the regions are unfolded); it reads
`refine_arith_simp` once its `bv` context lists it.
-/

namespace X86Proofs.Refine.Masks

/-- **A low mask**: `x &&& n`, where `n + 1 = m = 2 ^ k`, is `x % m`. -/
theorem and_low (x n m k : Nat) (hm : n + 1 = m) (hk : m = 2 ^ k) : x &&& n = x % m := by
  subst hm
  rw [hk]
  have hn : n = 2 ^ k - 1 := by omega
  rw [hn]
  exact Nat.and_two_pow_sub_one_eq_mod x k

/-- **Bits `k` to `w - 1`**: `x &&& (2 ^ w - 2 ^ k)` is `2 ^ k * (x / 2 ^ k % 2 ^ (w - k))`. -/
theorem and_two_pow_sub_two_pow (x w k : Nat) (h : k ≤ w) :
    x &&& (2 ^ w - 2 ^ k) = 2 ^ k * (x / 2 ^ k % 2 ^ (w - k)) := by
  have hM : 2 ^ w - 2 ^ k = (2 ^ (w - k) - 1) <<< k := by
    rw [Nat.shiftLeft_eq, Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.sub_add_cancel h]
  have hR : 2 ^ k * (x / 2 ^ k % 2 ^ (w - k)) = (x / 2 ^ k % 2 ^ (w - k)) <<< k := by
    rw [Nat.shiftLeft_eq, Nat.mul_comm]
  rw [hM, hR]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hik : k ≤ i
  · rw [Nat.sub_add_cancel hik]
    cases x.testBit i <;> simp [hik]
  · simp [hik]

/-- **A high mask**: `x &&& n`, where `n = 2 ^ w - 2 ^ k`, `k ≤ w`, `a = 2 ^ k` and
`c = 2 ^ (w - k)`, is `a * (x / a % c)`. -/
theorem and_high (x n w k a c : Nat) (hn : n = 2 ^ w - 2 ^ k) (hk : k ≤ w) (ha : a = 2 ^ k)
    (hc : c = 2 ^ (w - k)) : x &&& n = a * (x / a % c) := by
  subst hn ha hc
  exact and_two_pow_sub_two_pow x w k hk

/-- `and_low` with the mask first. -/
theorem and_low' (x n m k : Nat) (hm : n + 1 = m) (hk : m = 2 ^ k) : n &&& x = x % m := by
  rw [Nat.and_comm]
  exact and_low x n m k hm hk

/-- `and_high` with the mask first. -/
theorem and_high' (x n w k a c : Nat) (hn : n = 2 ^ w - 2 ^ k) (hk : k ≤ w) (ha : a = 2 ^ k)
    (hc : c = 2 ^ (w - k)) : n &&& x = a * (x / a % c) := by
  rw [Nat.and_comm]
  exact and_high x n w k a c hn hk ha hc

open Lean Meta Simp

/-- A mask's shape: the low `k` bits (`2 ^ k - 1`, `0 < k`), or bits `k` to `w - 1`
(`2 ^ w - 2 ^ k`, `0 < k < w`). -/
inductive Shape where
  | low (k : Nat)
  | high (w k : Nat)

/-- The number of trailing zero bits of `n`, looking at most `fuel` bits. -/
def trailingZeros : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≠ 0 ∧ n % 2 = 0 then trailingZeros fuel (n / 2) + 1 else 0

/-- Whether `n` is `2 ^ j - 1` for some `j` (`n + 1` a power of two). -/
def isLowMask (n : Nat) : Bool := (n + 1) &&& n == 0

/-- The shape of mask `n`, if it has one. -/
def shape? (n : Nat) : Option Shape :=
  if n == 0 then none
  else if isLowMask n then some (.low (Nat.log2 (n + 1)))
  else
    let k := trailingZeros (Nat.log2 n + 1) n
    let m := n / 2 ^ k
    if isLowMask m then some (.high (k + Nat.log2 (m + 1)) k) else none

/-- The value of a ground natural number term (literals, `+`, `-`, `*`, `/`, `%`, `^`). -/
def groundNat? (e : Expr) : MetaM (Option Nat) := do
  let e ← instantiateMVars e
  if e.hasFVar || e.hasMVar then return none
  evalNat e |>.run

/-- `x &&& n` (or `n &&& x` if `swap`), `n` a term of value `v`: its arithmetic form and a proof
of the equation, if `v` is a mask. -/
def maskRewrite (x n : Expr) (v : Nat) (swap : Bool) : MetaM (Option (Expr × Expr)) := do
  let some s := shape? v | return none
  let lit := mkNatLit
  let proof ← match s with
    | .low k =>
      let m := lit (v + 1)
      let hm ← mkDecideProof (← mkEq (mkNatAdd n (lit 1)) m)
      let hk ← mkDecideProof (← mkEq m (mkNatPow (lit 2) (lit k)))
      pure (mkAppN (mkConst (if swap then ``and_low' else ``and_low)) #[x, n, m, lit k, hm, hk])
    | .high w k =>
      let a := lit (2 ^ k)
      let c := lit (2 ^ (w - k))
      let hn ← mkDecideProof (← mkEq n (mkNatSub (mkNatPow (lit 2) (lit w))
        (mkNatPow (lit 2) (lit k))))
      let hk ← mkDecideProof (mkNatLE (lit k) (lit w))
      let ha ← mkDecideProof (← mkEq a (mkNatPow (lit 2) (lit k)))
      let hc ← mkDecideProof (← mkEq c (mkNatPow (lit 2) (lit (w - k))))
      pure (mkAppN (mkConst (if swap then ``and_high' else ``and_high))
        #[x, n, lit w, lit k, a, c, hn, hk, ha, hc])
  let some (_, _, rhs) := (← inferType proof).eq? | return none
  return some (rhs, proof)

/-- **A mask on numbers**: `x &&& n` (either side), `n` a ground mask, as `x % 2 ^ k` (the low `k`
bits) or `2 ^ k * (x / 2 ^ k % 2 ^ (w - k))` (bits `k` to `w - 1`). -/
simproc [refine_arith_simp] reduceAndMask ((_ : Nat) &&& _) := fun e => do
  let_expr HAnd.hAnd _ _ _ _ a b := e | return .continue
  let some (x, n, v, swap) ← (do
      if let some v ← groundNat? b then return some (a, b, v, false)
      if let some v ← groundNat? a then return some (b, a, v, true)
      return none : MetaM (Option (Expr × Expr × Nat × Bool)))
    | return .continue
  let some (rhs, proof) ← maskRewrite x n v swap | return .continue
  return .visit { expr := rhs, proof? := some proof }

/-- **A mask on a bit vector's number**: `(x &&& c).toNat` (either side), `c` a bit-vector
literal mask, as `reduceAndMask` writes `x.toNat &&& c.toNat` (`BitVec.toNat_and`, by `rfl`). -/
simproc [refine_arith_simp] reduceToNatAndMask (BitVec.toNat (_ &&& _)) := fun e => do
  let_expr BitVec.toNat w xy := e | return .continue
  let_expr HAnd.hAnd _ _ _ _ a b := xy | return .continue
  let toNat (y : Expr) : Expr := mkApp2 (mkConst ``BitVec.toNat) w y
  let some (x, n, v, swap) ← (do
      if let some ⟨_, c⟩ ← getBitVecValue? b then return some (a, b, c.toNat, false)
      if let some ⟨_, c⟩ ← getBitVecValue? a then return some (b, a, c.toNat, true)
      return none : MetaM (Option (Expr × Expr × Nat × Bool)))
    | return .continue
  let some (rhs, proof) ← maskRewrite (toNat x) (toNat n) v swap | return .continue
  let proof ← mkExpectedTypeHint proof (← mkEq e rhs)
  return .visit { expr := rhs, proof? := some proof }

end X86Proofs.Refine.Masks
