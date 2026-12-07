import X86Proofs.Refine.Sep.Reflect
import X86Proofs.Refine.Lemma.Store

/-!
# Separation facts by reflection on the bare machine

The bare machine's separation facts as a `Model` (`Refine/Sep/Core.lean`): `Refine.Readable`,
`Refine.Writable` (`Refine/Store.lean`) and `RangeApart` (`Program/ReadWrite/Store.lean`), which
names no memory. Its addresses are its bytes, so ranges apart modulo `2 ^ 64` are apart
(`RangeApart.of_diff`: `diff`), and ranges apart as numbers below `2 ^ 64` are
(`RangeApart.of_toNat`: `inj`), with no hypothesis. A fact on a memory holds after a store
(`Readable.memStore`, …) and after a call's write frame (`Readable.of_frame`, …): `ramInfo`, what
`sep` (`Refine/Sep/Tactic.lean`) reads.
-/

namespace X86Proofs.Refine.Sep

open Lean Meta
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.Refine

theorem rangeApart_shift {a b : BitVec 64} {n k d e n' k' : Nat} (h : RangeApart a n b k)
    (hd : d + n' ≤ n) (he : e + k' ≤ k) :
    RangeApart (a + BitVec.ofNat 64 d) n' (b + BitVec.ofNat 64 e) k' := by
  intro i hi j hj heq
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat] at heq
  exact h (d + i) (by omega) (e + j) (by omega) heq

/-- The bare machine's separation facts. -/
def ramModel : Model where
  Mem := Ram
  Code := CodeMap
  rd := Refine.Readable
  wr := Refine.Writable
  ap _ a n b k := RangeApart a n b k
  diff _ := True
  inj _ := True
  injOn _ o len := o.toNat + len ≤ 2 ^ 32
  limit := 2 ^ 32
  apLimit := 2 ^ 64
  wrReadable := true
  limit_lt := by decide
  limit_le := by decide
  apLimit_le := by decide
  rd_low h := h.low
  wr_low h := h.readable.low
  wr_rd _ h := h.readable
  rd_sub h h₁ h₂ := h.sub h₁ h₂
  wr_sub h h₁ h₂ := h.sub h₁ h₂
  ap_shift h hd he := rangeApart_shift h hd he
  ap_symm h := fun j hj i hi he => h i hi j hj he.symm
  ap_zero := fun _ hi => absurd hi (Nat.not_lt_zero _)
  ap_of_diff _ h₁ h₂ := RangeApart.of_diff ⟨h₁, h₂⟩
  ap_of_lt _ ha hb h := RangeApart.of_toNat ha hb h
  injOn_low h := h
  ap_of_injOn hb _ h₂ _ h₄ h := RangeApart.of_toNat (by omega) (by omega) h

/-- A load inside readable bytes is guarded: `sep` reduces `LoadOk` to `Readable`. -/
theorem loadOk_of_readable {m : Ram} {a : BitVec 64} {n : Nat} (h : Refine.Readable m a n) :
    LoadOk m a n :=
  LoadOk.of_region h (Nat.le_refl _) (Nat.le_refl _)

/-- A store inside writable bytes that misses its own instruction is guarded: `sep` reduces
`StoreOk` to `Writable` and `RangeApart`. -/
theorem storeOk_of_writable {code : CodeMap} {m : Ram} {a p : BitVec 64} {n k : Nat}
    (h : Refine.Writable code m a n) (hap : RangeApart a n p k) : StoreOk code m a n p k :=
  StoreOk.of_region h (Nat.le_refl _) (Nat.le_refl _) hap

/-- What `sep` reads of the bare machine's facts. -/
@[sep_model] def ramInfo : ModelInfo where
  model := ``ramModel
  rd := ``Refine.Readable
  wr := ``Refine.Writable
  ap := ``RangeApart
  apMem := false
  diffAuto := true
  injAuto := true
  liftStore k h b v := match k with
    | .rd => mkAppM ``Refine.Readable.memStore #[h, b, v]
    | .wr => mkAppM ``Refine.Writable.memStore #[h, b, v]
    | _ => pure h
  link? t hf := do
    let_expr RamWriteFrame o m _ := t | return none
    return some (m, o, fun k h => match k with
      | .rd => mkAppM ``Refine.Readable.of_frame #[h, hf]
      | .wr => mkAppM ``Refine.Writable.of_frame #[h, hf]
      | _ => pure h)
  reductions := [``loadOk_of_readable, ``storeOk_of_writable]
  simpLemmas := #[``memLoad_memStore_of_rangeApart, ``memLoad_memStore_same]
  defaultMem := pure (mkConst ``X86.Machine.Ram.empty)

end X86Proofs.Refine.Sep
