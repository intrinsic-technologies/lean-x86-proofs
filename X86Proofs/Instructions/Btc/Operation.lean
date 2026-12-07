import X86Proofs.Instructions.Bt.Operation

/-!
# BTC specification

`BTC BitBase, BitOffset`: `CF ← Bit(BitBase, BitOffset);
Bit(BitBase, BitOffset) ← NOT Bit(BitBase, BitOffset)`. The offset is taken modulo the operand
size (`bitOffset`), and the flags are BT's (`btSpec`, `btFlags` in `Bt/Operation.lean`: CF the
selected bit before the write, ZF unchanged, OF, SF, AF and PF undefined).
-/

namespace X86Proofs

-- Since Lean 4.36 (`Decidable` is a `Bool` with a proof), unifying a projection of a run at
-- reducible transparency leaves the run's checks (`assert`) unevaluated, and the `rfl` steps
-- below fail or time out. This compatibility option unifies it at default transparency.
set_option backward.isDefEq.lazyWhnfCore false

/-- Result and flags of `btc x, y`: `x` with the selected bit complemented, and BT's flags. -/
def btcSpec {n : Nat} (u : Nat → Bool) (f : StatusFlags) (x y : BitVec n) :
    BitVec n × StatusFlags :=
  (x ^^^ BitVec.twoPow n (bitOffset y), btSpec u f x y)

open X86 X86.Helpers

theorem btc_operation {σ : Type} (s : X86.State σ) (n : Nat) (hn : n = 16 ∨ n = 32 ∨ n = 64)
    (x y : BitVec n) :
    (X86.Instructions.Operations.BTC n x y).run s =
      let r := btcSpec (fun i => oracleBit (oracleSkip s.oracle i)) (StatusFlags.ofRFLAGS s.RFLAGS)
        x y
      (.ok r.1, setFlags { s with oracle := oracleSkip s.oracle 4 } r.2) := by
  have hk : y.toNat % n < n := Nat.mod_lt _ (by omega)
  rcases hn with rfl | rfl | rfl
  all_goals
    unfold X86.Instructions.Operations.BTC
    simp (disch := first | omega | (simp only [decide_eq_true_eq]; omega)) only [x86_runtime,
      pure_bind]
    repeat spec_bind_rfl
    simp (disch := omega) only [btcSpec, btSpec, bitOffset, Int.toNat_emod, Int.toNat_natCast,
      Int.reduceToNat]
    rw [setSlice_one_not _ _ (by omega) _ (by simp)]
    rw [setFlags_eq_of_store]
    · rfl
    · rflags_ext

end X86Proofs
