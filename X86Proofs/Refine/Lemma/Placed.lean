import X86Proofs.VM.Func
import X86Proofs.Refine.Store

/-!
# A store misses its own instruction: from the function's placement

A store's guard (`StoreOk`, `Lift/IR.lean`) asks that the stored bytes miss the bytes of the
storing instruction (`apart : RangeApart a len p codeLen`) as well as every byte of the code
(`notCode`). The second gives the first once the instruction's bytes are code bytes, which the
function's placement says (`FuncCode.Placed`: its filled code is in the code map from its base on).
So a layout need state no code range: `Layout.BlockSimulation` (`VM/Refine/Layout.lean`) assumes
the placement, and `x86_refine`'s `storeProof?` (`Refine/Tactic.lean`) derives each store's
apartness from it and the `writable` region's `notCode` (`Refine.Writable.notCode`), with
`FuncCode.Placed.rangeApart`:

- the instruction at `p` is `off` bytes into the code (`hp : p = π.base + ofNat off`: by
  `Placement.pc_eq_base_add` from its index, by `addr_eq_base_add` from an address the normal form
  wrote as the placement's base plus a literal, or decided on a literal placement);
- its `k` bytes lie inside the code's (`off + k ≤ n` and `n ≤ fc.bytes.length`, both decided, the
  second once per function); the filled code is at least as long as its bytes
  (`FuncCode.length_le_fill`), so they are code bytes (`FuncCode.Placed.byte_mem`).

Nothing here depends on the placement's literal addresses: a theorem generic in the placement
derives the same apartness.
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs

/-- Writing a field into bytes keeps at least their length (more if the field runs past their end).
-/
theorem length_le_patchBytes (bytes : List UInt8) (offset : Nat) (field : List UInt8) :
    bytes.length ≤ (patchBytes bytes offset field).length := by
  simp only [patchBytes, List.length_append, List.length_take, List.length_drop]
  omega

/-- The filled code is at least as long as the code's bytes. -/
theorem FuncCode.length_le_fill (fc : FuncCode) (π : Placement) :
    fc.bytes.length ≤ (fc.fill π).length := by
  unfold FuncCode.fill
  suffices h : ∀ (rs : List Reloc) (bytes : List UInt8), bytes.length ≤
      (rs.foldl (fun bytes rl => patchBytes bytes rl.offset (π.field rl)) bytes).length from
    h fc.relocs fc.bytes
  intro rs
  induction rs with
  | nil => exact fun _ => Nat.le_refl _
  | cons rl rs ih =>
    exact fun bytes => Nat.le_trans (length_le_patchBytes bytes rl.offset (π.field rl)) (ih _)

/-- Byte `i` of placed code, inside its bytes, is a byte of the code map at the base plus `i`. -/
theorem FuncCode.Placed.byte_mem {fc : FuncCode} {π : Placement} {code : CodeMap}
    (h : fc.Placed π code) {i : Nat} (hi : i < fc.bytes.length) :
    ∃ b, (π.base + BitVec.ofNat 64 i, b) ∈ code :=
  ⟨_, h.1 _ (mem_codeRange π.base _ i (Nat.lt_of_lt_of_le hi (fc.length_le_fill π)))⟩

/-- **A store misses its own instruction.** Bytes that miss every byte of the code map (`hnc`, a
`writable` region's `Refine.Writable.notCode`, or `StoreOk.notCode`) miss the `k` bytes at `p`, the
instruction `off` bytes into code placed at `π` (`hp`), inside its bytes (`hk`, `hn`: `n` a literal
decided once per function, so that `hk` is on literals). -/
theorem FuncCode.Placed.rangeApart {fc : FuncCode} {π : Placement} {code : CodeMap}
    (h : fc.Placed π code) {a : BitVec 64} {len : Nat}
    (hnc : ∀ x ∈ code, ∀ i < len, x.1 ≠ a + BitVec.ofNat 64 i) {p : BitVec 64} {off k n : Nat}
    (hp : p = π.base + BitVec.ofNat 64 off) (hn : n ≤ fc.bytes.length) (hk : off + k ≤ n) :
    RangeApart a len p k := by
  intro i hi j hj he
  obtain ⟨b, hb⟩ := h.byte_mem (i := off + j) (by omega)
  refine hnc _ hb i hi ?_
  show π.base + BitVec.ofNat 64 (off + j) = a + BitVec.ofNat 64 i
  rw [he, hp, BitVec.ofNat_add, BitVec.add_assoc]

/-- Instruction `j`'s address is the base plus its offset (`h`, decided on the code's table). -/
theorem Placement.pc_eq_base_add (π : Placement) {fc : FuncCode} {j off : Nat}
    (h : fc.offsets.get j = off) : π.pc fc j = π.base + BitVec.ofNat 64 off := by
  rw [Placement.pc, h]

/-- An address as a base plus an offset whose value is `off` (`hc`, decided on a literal). -/
theorem addr_eq_base_add {p b c : BitVec 64} {off : Nat} (hp : p = b + c)
    (hc : c = BitVec.ofNat 64 off) : p = b + BitVec.ofNat 64 off :=
  hc ▸ hp

end X86Proofs.VM
