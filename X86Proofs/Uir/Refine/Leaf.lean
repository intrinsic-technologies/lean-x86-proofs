import Lean
import X86Proofs.Uir.Refine.Vocab

/-!
# `uir_leaf`: the carry-arithmetic leaf of `uir_align`

The native alignment leaves one kind of equation to Lean:
two small terms of sums and differences of words with `bit`, `carry`, `borrow`, `msb`, `setWidth`
and truth values, equal for all values of their operands, stated over bound variables:
`∀ z₀ … zₙ, l = r`. `uir_leaf` proves such a statement: by cases on each truth value among the
variables (the native side allows four), then each case decided if it is closed, else as an
equation between numbers by `omega`. It fails rather than search: the native side bounds the size
of what it states, and `proveLeaf` runs it within a budget of heartbeats.
-/

namespace X86Proofs.UirRefine

open Lean Meta Elab Tactic

/-- The heartbeats `uir_leaf` may use on one equation of the carry-arithmetic leaf. -/
register_option uir_refine.leafHeartbeats : Nat := {
  defValue := 200000
  descr := "the heartbeats uir_align's carry-arithmetic leaf (uir_leaf) may use on one equation"
}

namespace Leaf

/-! `BitVec.toNat_add` and its like are `rfl` lemmas, which `simp` applies as definitional steps;
the kernel then compares the two forms by evaluation, and a sum with a numeral of the size of a
word is that many successors. These are the same statements with proofs that are not `rfl`. -/

theorem toNat_add {w : Nat} (x y : BitVec w) : (x + y).toNat = (x.toNat + y.toNat) % 2 ^ w := by
  rw [BitVec.toNat_add]

theorem toNat_sub {w : Nat} (x y : BitVec w) :
    (x - y).toNat = (2 ^ w - y.toNat + x.toNat) % 2 ^ w := by
  rw [BitVec.toNat_sub]

theorem toNat_neg {w : Nat} (x : BitVec w) : (-x).toNat = (2 ^ w - x.toNat) % 2 ^ w := by
  rw [BitVec.toNat_neg]

theorem toNat_not {w : Nat} (x : BitVec w) : (~~~x).toNat = 2 ^ w - 1 - x.toNat := by
  rw [BitVec.toNat_not]

theorem toNat_bit (w : Nat) (c : Bool) : (bit w c).toNat = c.toNat % 2 ^ w := by
  rw [bit, BitVec.toNat_ofNat]

theorem toNat_setWidth {w : Nat} (v : Nat) (x : BitVec w) :
    (x.setWidth v).toNat = x.toNat % 2 ^ v := by
  rw [BitVec.toNat_setWidth]

/-! A truth value as a number, linear in its operands (a quotient by a numeral, a minimum): what
`omega` reads without a case split. -/

theorem carry_toNat {w : Nat} (x y : BitVec w) (c : Bool) :
    (carry x y c).toNat = (x.toNat + y.toNat + c.toNat) / 2 ^ w := UirRefine.carry_toNat x y c

theorem borrow_toNat {w : Nat} (x y : BitVec w) (c : Bool) :
    (borrow x y c).toNat = (2 ^ w + y.toNat + c.toNat - 1 - x.toNat) / 2 ^ w := by
  have hx := x.isLt
  have hy := y.isLt
  have hc := toNat_le_one c
  by_cases h : x.toNat < y.toNat + c.toNat
  · simp only [borrow, h, decide_true, Bool.toNat_true]
    exact (Nat.div_eq_of_lt_le (by omega) (by omega)).symm
  · simp only [borrow, h, decide_false, Bool.toNat_false]
    exact (Nat.div_eq_of_lt (by omega)).symm

theorem msb_toNat {w : Nat} (x : BitVec w) : x.msb.toNat = x.toNat / 2 ^ (w - 1) := by
  have hx := x.isLt
  rw [BitVec.msb_eq_decide]
  rcases w with _ | w
  · have : x.toNat = 0 := by simp at hx; exact hx
    simp [this]
  · simp only [Nat.add_sub_cancel]
    rw [Nat.pow_succ] at hx
    by_cases h : 2 ^ w ≤ x.toNat
    · simp only [h, decide_true, Bool.toNat_true]
      exact (Nat.div_eq_of_lt_le (by omega) (by omega)).symm
    · simp only [h, decide_false, Bool.toNat_false]
      exact (Nat.div_eq_of_lt (by omega)).symm

theorem and_toNat (a b : Bool) : (a && b).toNat = min a.toNat b.toNat := by
  cases a <;> cases b <;> rfl

theorem or_toNat (a b : Bool) : (a || b).toNat = max a.toNat b.toNat := by
  cases a <;> cases b <;> rfl

theorem not_toNat (a : Bool) : (!a).toNat = 1 - a.toNat := by cases a <;> rfl

theorem xor_toNat (a b : Bool) : (a ^^ b).toNat = (a.toNat + b.toNat) % 2 := by
  cases a <;> cases b <;> rfl

theorem bool_eq_of_toNat_eq {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

end Leaf

/-- One case of `uir_leaf` that has a variable (a word: no truth value is one any more): both
sides as numbers, each operation by its lemma, and `omega`. -/
macro "uir_leaf_arith" : tactic => `(tactic| (
  (first | apply BitVec.eq_of_toNat_eq | apply Leaf.bool_eq_of_toNat_eq)
  (try simp only [Leaf.carry_toNat, Leaf.borrow_toNat, Leaf.msb_toNat, Leaf.and_toNat,
    Leaf.or_toNat, Leaf.not_toNat, Leaf.xor_toNat, Leaf.toNat_add, Leaf.toNat_sub,
    Leaf.toNat_neg, Leaf.toNat_not, Leaf.toNat_bit, Leaf.toNat_setWidth, Bool.toNat_true,
    Bool.toNat_false, bit_true, bit_false, BitVec.reduceToNat, Nat.reducePow, Nat.reduceSub,
    Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv])
  (try omega)))

/-- One case of `uir_leaf`: decided if it is closed (`decide` on a statement with a variable
does not return), else `uir_leaf_arith`. -/
elab "uir_leaf_core" : tactic => do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  if ty.hasFVar then evalTactic (← `(tactic| uir_leaf_arith))
  else evalTactic (← `(tactic| first | decide | uir_leaf_arith))

/-- `uir_leaf`: a statement `∀ z₀ … zₙ, l = r` of the carry-arithmetic leaf (the module's doc). -/
elab "uir_leaf" : tactic => do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let n := ty.getNumHeadForalls
  let names := (List.range n).map fun i => Name.mkSimple s!"z{i}"
  let (xs, g) ← g.introN n names
  let bools ← g.withContext do
    (xs.toList.zip names).filterMapM fun (x, name) => do
      return if (← instantiateMVars (← x.getType)).isConstOf ``Bool then some name else none
  replaceMainGoal [g]
  for name in bools do
    evalTactic (← `(tactic| all_goals cases $(mkIdent name):ident))
  evalTactic (← `(tactic| all_goals uir_leaf_core))

/-- The proof of the closed proposition `prop` by `uir_leaf`, within `uir_refine.leafHeartbeats`;
`none` if it does not prove it. -/
def proveLeaf (prop : Expr) : MetaM (Option Expr) := do
  -- what native code states is checked before a tactic reads it
  unless ← isTypeCorrect prop do return none
  let g ← mkFreshExprSyntheticOpaqueMVar prop
  let s ← saveState
  let msgs ← Core.getMessageLog
  let budget := uir_refine.leafHeartbeats.get (← getOptions) * 1000
  let attempt : MetaM (Option Expr) := do
    let gs ← withTheReader Core.Context
        (fun c => { c with maxHeartbeats := budget, initHeartbeats := 0 }) do
      withCurrHeartbeats do
        (Term.withoutErrToSorry (Tactic.run g.mvarId!
          (Tactic.withoutRecover (do evalTactic (← `(tactic| uir_leaf)))))).run'
    let p ← instantiateMVars g
    if gs.isEmpty && !p.hasSorry && !p.hasExprMVar then return some p
    return none
  -- out of its heartbeats is a failure of the leaf, not of the tactic that asked
  let r ← tryCatchRuntimeEx attempt fun _ => pure none
  if r.isNone then
    s.restore
    Core.setMessageLog msgs
  return r

end X86Proofs.UirRefine
