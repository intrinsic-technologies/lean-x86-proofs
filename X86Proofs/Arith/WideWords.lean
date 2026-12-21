import X86Proofs.Arith.Carry
import X86Proofs.Arith.NatLiteral

/-!
# Pairs of words as one double-width value

`bv_wide` rewrites the 64-bit halves of a sum, a product or a double shift as the halves of one
128-bit value, so that `omega` sees one sum of products for each column. Run it before `bv_nat`.
Weights above `2 ^ 256` need `set_option exponentiation.threshold` above that.
-/

namespace X86Proofs.WideWords

open X86Proofs

/-- As in `BitVec.toNat_append`, ignore the result type when indexing the rewrite.
A concrete pair may have width `128` where the lemma has `64 + 64`. -/
theorem toNat_append_add {n m : Nat} (x : BitVec n) (y : BitVec m) :
    (@HAppend.hAppend _ _ (no_index _) _ x y).toNat = x.toNat * 2 ^ m + y.toNat :=
  BitVec.toNat_append_eq_mul_add x y

/-- `adc`'s word: the high half of the 128-bit sum of the pairs. -/
theorem adc_hi (a b c d : BitVec 64) :
    a + b + BitVec.ofNat 64 (addSpec c d).2.CF.toNat = ((a ++ c : BitVec 128) + (b ++ d : BitVec 128)).extractLsb' 64 64 := by
  apply BitVec.eq_of_toNat_eq
  have h := add_toNat_carry c d
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_add, toNat_append_add, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  have hc := Bool.toNat_le (addSpec c d).2.CF
  have ha := a.isLt; have hb := b.isLt; have hc' := c.isLt; have hd := d.isLt
  rw [addSpec_carry] at h hc ⊢
  omega

/-- `add`'s word: the low half of that sum. -/
theorem add_lo (a b c d : BitVec 64) : c + d = ((a ++ c : BitVec 128) + (b ++ d : BitVec 128)).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, toNat_append_add]
  have ha := a.isLt; have hb := b.isLt; have hc' := c.isLt; have hd := d.isLt
  omega

theorem mul_lo (x y : BitVec 64) : x * y = (x.setWidth 128 * y.setWidth 128).setWidth 64 := by
  simp [BitVec.setWidth_mul _ _ (by decide : 64 ≤ 128)]

theorem mul_hi (x y : BitVec 64) :
    (mulResult x y).2 = (x.setWidth 128 * y.setWidth 128).extractLsb' 64 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [mulResult_snd_toNat]
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_mul, Nat.shiftRight_eq_div_pow]
  have hx := x.isLt; have hy := y.isLt
  rw [Nat.mod_eq_of_lt (a := x.toNat) (by omega), Nat.mod_eq_of_lt (a := y.toNat) (by omega)]
  have hp : x.toNat * y.toNat < 2 ^ 128 := by
    have := Nat.mul_lt_mul'' hx hy; simpa [← Nat.pow_add] using this
  rw [Nat.mod_eq_of_lt hp]
  rw [Nat.mod_eq_of_lt]
  exact Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hp)

theorem shrd_pair (c : Nat) (hc : c ≤ 64) (lo hi : BitVec 64) :
    shrdResult c lo hi = ((hi ++ lo : BitVec 128) >>> c).setWidth 64 := by
  rw [BitVec.setWidth_ushiftRight_eq_extractLsb]
  simpa only [ofNat_shiftLeft_add_eq_append_any] using (shrdResult_eq_extract rfl c hc lo hi).symm

theorem collapse (V : BitVec 128) : (V.extractLsb' 64 64 ++ V.setWidth 64 : BitVec 128) = V := by
  rw [BitVec.setWidth_eq_extractLsb' (by decide : 64 ≤ 128)]
  exact extractLsb'_append_extractLsb' (n := 64) V

/-- An adjacent high and low result determine their wide sum even when another pair in the
goal has the same low result. -/
theorem adc_append_add (a b c d : BitVec 64) :
    (a + b + BitVec.ofNat 64 (addSpec c d).2.CF.toNat ++ (c + d) : BitVec 128) =
      (a ++ c) + (b ++ d) := by
  rw [adc_hi, add_lo a b c d, collapse]

theorem collapse_shift (V : BitVec 128) (k : Nat) :
    ((V.extractLsb' 64 64) >>> k ++ (V >>> k).setWidth 64 : BitVec 128) = V >>> k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append]
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · simp [h]
  · simp only [h, decide_false, Bool.false_and, ite_false]
    by_cases h2 : k + (i - 64) < 64
    · simp only [h2, decide_true, Bool.true_and]
      congr 1; omega
    · simp only [h2, decide_false, Bool.false_and]
      exact (BitVec.getLsbD_of_ge V _ (by omega)).symm

open Lean Meta Elab Tactic

/-- Fold a binary Nat operation on two numerals within the shared size budget.
An explicit equality lets congruence fold the exponent without evaluating the enclosing power. -/
def reduceNatLiterals : Simp.Simproc := fun e => do
  let .app (.app _ a) b := e | return .continue
  let isNumeral (t : Expr) :=
    let t := t.consumeMData
    t.isRawNatLit || (t.isAppOfArity ``OfNat.ofNat 3 && (t.getArg! 1).consumeMData.isRawNatLit)
  unless isNumeral a && isNumeral b do return .continue
  let some n ← NatLiteral.groundNat? e | return .continue
  let lit := toExpr n
  return .done { expr := lit, proof? := ← mkExpectedTypeHint (← mkEqRefl lit) (mkNatEq e lit) }

simproc_decl reduceWidthAdd ((_ : Nat) + (_ : Nat)) := reduceNatLiterals

/-- The conditional word rewrites compare two naturals (or test divisibility).
Only run the decider when both operands evaluate within the exponentiation limit. -/
def dischargeNatLiterals (discharge : Simp.Discharge) : Simp.Discharge := fun p => do
  let .app (.app _ a) b := p | return none
  unless (← NatLiteral.groundNat? a).isSome && (← NatLiteral.groundNat? b).isSome do return none
  discharge p

/-- The operands of in-scope 64-bit carry terms in the target. Match the left side of
`adc_hi` so that the widths and addition instances agree with the rewrite. -/
def adcTerms (t : Expr) : MetaM (Array (Expr × Expr × Expr × Expr)) := do
  let acc ← IO.mkRef (#[] : Array (Expr × Expr × Expr × Expr))
  let rule := (← getConstInfo ``adc_hi).type
  t.forEach fun e => do
    let_expr HAdd.hAdd _ _ _ _ ab carry := e | return
    if e.hasLooseBVars || !ab.isAppOfArity ``HAdd.hAdd 6 then return
    let_expr BitVec.ofNat _ n := carry | return
    unless n.isAppOfArity ``Bool.toNat 1 do return
    unless (← NatLiteral.oversizedTerms e).isEmpty do return
    withNewMCtxDepth do
      let (args, _, eq) ← forallMetaTelescope rule
      let some (_, lhs, _) := eq.eq? | return
      unless ← withReducible (isDefEq lhs e) do return
      let args ← args.mapM instantiateMVars
      if args.any (·.hasExprMVar) then return
      let #[a, b, c, d] := args | return
      acc.modify (·.push (a, b, c, d))
  acc.get

/-- For a separated low word, use a carry in the goal as its witness. A low word shared by
different pairs has no unique witness outside a concatenation. -/
private def lowWords (target : Expr) : MetaM (Std.HashMap Expr Simp.Result) := do
  let mut words : Std.HashMap Expr Simp.Result := {}
  let mut ambiguous : Std.HashSet Expr := {}
  for (a, b, c, d) in ← adcTerms target do
    let h ← mkAppM ``add_lo #[a, b, c, d]
    let some (_, low, wide) := (← inferType h).eq? | continue
    if let some prev := words[low]? then
      if prev.expr != wide then ambiguous := ambiguous.insert low
    words := words.insert low { expr := wide, proof? := h }
  return words.filter fun low r => !ambiguous.contains low && (r.expr.find? (· == low)).isNone

/-- Rewrite a whole carry pair or high word before descending to its operands. Substitute a
separated low only on an exact match, using its already normalized projection. -/
private def widen (e : Expr) (ctx : Simp.Context) (methods : Simp.Methods)
    (lows : Std.HashMap Expr Simp.Result) : MetaM Simp.Result := do
  let low : Simp.Simproc := fun e => return (lows[e]?).elim .continue .done
  NatLiteral.simp e ctx { methods with pre := methods.pre >> low }

/-- Rewrite matching pairs of 64-bit words as halves of a single 128-bit value. Use `bv_wide`
as a heuristic normalizer before `bv_nat` and a decision procedure such as `omega`. These tactics
target arithmetic left by a lifted block, with words up to a few hundred bits, literal shift
counts, and masks and divisors of ordinary size.

The size budget for closed numeric evaluation is best effort. Huge or deeply nested literal
expressions, such as towers of powers or nested shifts of literals, can still slow the tactic,
exhaust memory, or leave unrelated parts of the goal unnormalized. -/
elab "bv_wide" : tactic => withMainContext do
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  let { ctx, simprocs, dischargeWrapper, .. } ← mkSimpContext (← `(tactic|
    simp -failIfUnchanged -implicitDefEqProofs (disch := decide) only [↓adc_append_add, ↓adc_hi, ↓shrd_pair,
      mul_lo, mul_hi, collapse, collapse_shift, reduceWidthAdd])) (eraseLocal := false)
  dischargeWrapper.with fun discharge? => do
    let discharge := dischargeNatLiterals (discharge?.getD Simp.dischargeDefault?)
    let methods := Simp.mkMethods simprocs discharge false
    let mut pending ← lowWords target
    let mut lows := {}
    -- Finish each projection after its operand projections. Cyclic witnesses cannot supply a
    -- normal form. Each successful iteration removes a word and no replacement is revisited.
    while !pending.isEmpty do
      let some (low, r) := pending.toList.find? (fun (_, r) =>
        (r.expr.find? pending.contains).isNone) | break
      let wide ← widen r.expr ctx methods lows
      lows := lows.insert low (← r.mkEqTrans wide)
      pending := pending.erase low
    let r ← widen target ctx methods lows
    if r.expr.isTrue then
      g.assign (← mkOfEqTrue (← r.getProof))
      replaceMainGoal []
    else
      replaceMainGoal [← applySimpResultToTarget g target r]

end X86Proofs.WideWords
