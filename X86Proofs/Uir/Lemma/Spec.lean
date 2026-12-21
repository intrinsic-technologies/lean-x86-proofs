import X86Proofs.Uir.Reason
import X86Proofs.Uir.Lemma.Eval

/-!
# Lemmas for proving a UIR program against a specification

What a proof that a UIR expression or program computes a pure Lean function needs beyond
`Uir/Reason.lean`, as a proof of SHA-512's compression against FIPS 180-4 needs them:

* **The bits of `ofBytes`.** A specification written over bit strings (the standard's parse of a
  message) meets `Un.ofBytes`'s word at its bits: `testBit_ofLeBytes`, `getLsbD_wordOfBytes_le`,
  `getMsbD_wordOfBytes_be`.
* **An element at an index that is a number.** `Bin.eval_get_words_ofNat`: a loop's index is
  `Val.idx i` for a natural `i`; the element is `xs[i]?.getD 0`, with no proof of the bound in the
  term (`Bin.eval_get_words`, the `simp` lemma, leaves a dependent `if`).
* **A block, one operation at a time**: `uir_pure h`, `uir_load h`, `uir_store h` take the next
  operation of a `blockExec` goal (`runBlock_of_blockExec`) from the proof `h` of its value.
-/

namespace X86Proofs.Uir

/-! ### The bits of a word of bytes -/

/-- A bit of the number of some bytes, the least significant first: bit `k % 8` of byte
`k / 8`. -/
theorem testBit_ofLeBytes (l : List (BitVec 8)) (k : Nat) :
    (ofLeBytes l).testBit k = (l[k / 8]?.getD 0).getLsbD (k % 8) := by
  induction l generalizing k with
  | nil => simp [ofLeBytes]
  | cons b l ih =>
      rw [ofLeBytes, Nat.add_comm, show 256 = 2 ^ 8 from rfl,
        Nat.testBit_two_pow_mul_add _ b.isLt]
      by_cases h : k < 8
      · simp [h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, BitVec.getLsbD]
      · rw [ite_eq_right h, ih, show k / 8 = (k - 8) / 8 + 1 by omega,
          show (k - 8) % 8 = k % 8 by omega]
        simp

/-- A bit, from the least significant, of the little-endian word of `k` bytes. -/
theorem getLsbD_wordOfBytes_le {k : Nat} (l : List (BitVec 8)) (i : Nat) (hi : i < 8 * k) :
    (wordOfBytes false (8 * k) l).getLsbD i = (l[i / 8]?.getD 0).getLsbD (i % 8) := by
  simp only [wordOfBytes, Bool.false_eq_true, ite_false, BitVec.getLsbD_ofNat, testBit_ofLeBytes]
  simp [hi]

/-- A bit, from the most significant, of the big-endian word of `k` bytes: bit `i % 8`, from the
most significant, of byte `i / 8`. -/
theorem getMsbD_wordOfBytes_be {k : Nat} (l : List (BitVec 8)) (hl : l.length = k) (i : Nat)
    (hi : i < 8 * k) :
    (wordOfBytes true (8 * k) l).getMsbD i = (l[i / 8]?.getD 0).getMsbD (i % 8) := by
  have h1 : (8 * k - 1 - i) / 8 < l.reverse.length := by simp; omega
  have h2 : l.length - 1 - (8 * k - 1 - i) / 8 = i / 8 := by omega
  have h3 : i / 8 < l.length := by omega
  simp only [wordOfBytes, ite_true, BitVec.getMsbD, BitVec.getLsbD_ofNat, testBit_ofLeBytes]
  rw [List.getElem?_eq_getElem h1, List.getElem_reverse]
  simp only [h2, List.getElem?_eq_getElem h3, Option.getD_some]
  have e : (8 * k - 1 - i) % 8 = 8 - 1 - i % 8 := by omega
  have e' : i % 8 < 8 := by omega
  simp [hi, e, e']
  omega

/-! ### An element at a number -/

/-- Element `i` of an array of words, the index the word of a number in bounds. -/
theorem Bin.eval_get_words_ofNat {w w' : Nat} (xs : List (BitVec w')) (i : Nat)
    (hi : i < xs.length) (hw : i < 2 ^ w) :
    Bin.get.eval (.words w' xs) (.word w (BitVec.ofNat w i)) = .ok (.word w' (xs[i]?.getD 0)) := by
  have e : (BitVec.ofNat w i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  rw [Bin.eval_get_words]
  simp [e, hi]

/-! ### A block, one operation at a time -/

/-- A block's next operation is a pure expression with the value `h` proves. -/
macro "uir_pure " h:term : tactic =>
  `(tactic| refine (blockExec_step (r := (_, _)) (Op.exec_pure _ (by exact $h))).trans ?_)

/-- A block's next operation is a load that reads what `h` proves. -/
macro "uir_load " h:term : tactic =>
  `(tactic| refine (blockExec_step (r := (_, _)) (Op.exec_load (by exact $h))).trans ?_)

/-- A block's next operation is a store that writes as `h` proves. -/
macro "uir_store " h:term : tactic =>
  `(tactic| refine (blockExec_step (r := (_, _)) (Op.exec_store (by exact $h))).trans ?_)

end X86Proofs.Uir
