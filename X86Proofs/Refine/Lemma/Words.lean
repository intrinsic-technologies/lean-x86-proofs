import X86Proofs.Refine.LayoutAttr
import X86Proofs.Refine.Lemma.Store

/-!
# Words at any count: lemmas

What `x86_refine` (`Refine/Tactic.lean`) and `words_intro`/`words_close` (`Refine/Words.lean`)
read words with (`WordsAt mem base w vals`, `Refine/Store.lean`), whether their count is a literal
or not (a buffer of run-time length):

- **Loads.** `WordsAt.memLoad_of_eq`: a load at an address equal to word `i`'s, as
  `base + ofNat (k * i)` with `k` the word's bytes, is `vals[i]`, for any `i < n`
  (`memLoad_of_eq_one`: bytes, at `base + ofNat i`; `addr_add_congr`: the offset rewritten).
- **The words as one fact.** `WordsAt.forall_of` (`forall_of_one` for bytes) states them with their
  addresses as `base + ofNat (k * i)` (`base + ofNat i`), the form a load at a run-time index is
  compared with; `WordsAt.of_forall` (`of_forall_one`) back.
- **Stores of a user IR's vector** (simp set `refine_norm`): `Vector.setIfInBounds` and
  `Vector.getD` at an index below the size as `Vector.set` and `getElem`
  (`setIfInBounds_eq_set_of_lt`, `getD_eq_getElem_of_lt`), the bound a side goal, so that a UIR's
  total store and load at a run-time index read as the words' (`WordsAt.write_set'`); and the two
  stores folded back where unification unfolded them to `Vector.mk` (`mk_setIfInBounds`,
  `mk_set`: a UIR store assigned to a layout's parameter by `rfl`).
-/

namespace X86Proofs.Refine

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift Prelude

namespace WordsAt

variable {m : Ram} {base : BitVec 64} {w n : Nat} {vals : Vector (BitVec w) n}

/-- A load at an address equal to word `i`'s (`base + ofNat (k * i)`, `k` the word's bytes) reads
word `i`. -/
theorem memLoad_of_eq (h : WordsAt m base w vals) {b : BitVec 64} {i k : Nat} (hi : i < n)
    (hk : w / 8 = k) (hb : b = base + BitVec.ofNat 64 (k * i)) : memLoad m b w = vals[i] := by
  subst hk hb
  exact h i hi

/-- A load at an address equal to byte `i`'s (`base + ofNat i`) reads byte `i`. -/
theorem memLoad_of_eq_one (h : WordsAt m base w vals) {b : BitVec 64} {i : Nat} (hi : i < n)
    (hk : w / 8 = 1) (hb : b = base + BitVec.ofNat 64 i) : memLoad m b w = vals[i] :=
  h.memLoad_of_eq hi hk (by rw [Nat.one_mul]; exact hb)

/-- The words as one fact, word `i` at `base + ofNat (k * i)`. -/
theorem forall_of (h : WordsAt m base w vals) {k : Nat} (hk : w / 8 = k) :
    ∀ i (hi : i < n), memLoad m (base + BitVec.ofNat 64 (k * i)) w = vals[i] := by
  subst hk
  exact h

/-- Bytes as one fact, byte `i` at `base + ofNat i`. -/
theorem forall_of_one (h : WordsAt m base w vals) (hk : w / 8 = 1) :
    ∀ i (hi : i < n), memLoad m (base + BitVec.ofNat 64 i) w = vals[i] := by
  intro i hi
  have := h.forall_of hk i hi
  rwa [Nat.one_mul] at this

/-- The words from one fact, word `i` at `base + ofNat (k * i)`. -/
theorem of_forall {k : Nat} (hk : w / 8 = k)
    (h : ∀ i (hi : i < n), memLoad m (base + BitVec.ofNat 64 (k * i)) w = vals[i]) :
    WordsAt m base w vals := by
  subst hk
  exact h

/-- Bytes from one fact, byte `i` at `base + ofNat i`. -/
theorem of_forall_one (hk : w / 8 = 1)
    (h : ∀ i (hi : i < n), memLoad m (base + BitVec.ofNat 64 i) w = vals[i]) :
    WordsAt m base w vals :=
  of_forall hk fun i hi => by rw [Nat.one_mul]; exact h i hi

end WordsAt

/-- An address `base + e` with its offset `e` rewritten. -/
theorem addr_add_congr {b base e c : BitVec 64} (hb : b = base + e) (he : e = c) :
    b = base + c := he ▸ hb

/-! ### A user IR's vector at an index below its size -/

/-- A vector's store at an index below its size, as `set`. -/
@[refine_norm] theorem setIfInBounds_eq_set_of_lt {α : Type} {n : Nat} {xs : Vector α n} {i : Nat}
    {x : α} (h : i < n) : xs.setIfInBounds i x = xs.set i x h := by
  apply Vector.ext
  intro j hj
  rw [Vector.getElem_setIfInBounds hj, Vector.getElem_set]

/-- A vector's `setIfInBounds` unfolded (as unification leaves a UIR's store it assigns to a
layout's parameter), folded back. -/
@[refine_norm] theorem mk_setIfInBounds {α : Type} {n : Nat} {xs : Vector α n} {i : Nat} {x : α}
    (h : (xs.toArray.setIfInBounds i x).size = n) :
    Vector.mk (xs.toArray.setIfInBounds i x) h = xs.setIfInBounds i x := rfl

/-- A vector's `set` unfolded, folded back. -/
@[refine_norm] theorem mk_set {α : Type} {n : Nat} {xs : Vector α n} {i : Nat} {x : α}
    (hi : i < xs.toArray.size) (h : (xs.toArray.set i x hi).size = n) :
    Vector.mk (xs.toArray.set i x hi) h = xs.set i x (by simpa using hi) := rfl

/-- A vector's load with a default at an index below its size, as `getElem`. -/
@[refine_norm] theorem getD_eq_getElem_of_lt {α : Type} {n : Nat} {xs : Vector α n} {i : Nat}
    {d : α} (h : i < n) : xs.getD i d = xs[i] := by
  rw [Vector.getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using h)]
  simp

end X86Proofs.Refine
