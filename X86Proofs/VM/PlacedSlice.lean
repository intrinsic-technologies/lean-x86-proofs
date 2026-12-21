import X86Proofs.Lift.Sections

/-!
# A block's bytes in placed code, from its own slice

A function's lockstep at its placement in the image takes its code placed in the code map
(`FuncCode.Placed`, the image's `placed_<F>`) and needs each block's bytes in it (`code_b<k>`).
Those are the block's slice of the filled code (`FuncCode.fill`), which writes every relocation's
field over all of the code: for a long function the kernel would fill all of it for every block
(`Lift/Sections.lean`). `FuncCode.Placed.slice_bytes` reads a slice from the code's own bytes with
only the relocations whose fields are in it filled (`fillFrom`), the others checked to lie before
or after it, all as one Boolean the kernel decides in time linear in the slice and its offset.
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

/-- The slice of code `fc` from byte `off` on is `bytes`, placed at `π`, if its relocations are
`rs₁`, `rs₂`, `rs₃` in turn: those of `rs₁` before the slice, those of `rs₂` within it and those
of `rs₃` after it, and the code's bytes there with `rs₂` filled in are `bytes`. -/
def FuncCode.sliceOk (fc : FuncCode) (π : Placement) (off : Nat) (rs₁ rs₂ rs₃ : List Reloc)
    (bytes : List UInt8) : Bool :=
  rs₁.all (fun rl => decide (rl.offset + rl.kind.size ≤ off)) &&
    rs₂.all (fun rl => decide (off ≤ rl.offset) &&
      decide (rl.offset + rl.kind.size ≤ off + bytes.length)) &&
    rs₃.all (fun rl => decide (off + bytes.length ≤ rl.offset)) &&
    decide (off + bytes.length ≤ fc.bytes.length) &&
    (fillFrom π off rs₂ ((fc.bytes.drop off).take bytes.length) == bytes)

/-- The slice of placed code from byte `off` on, `bytes`, is in the code map, if the code's
relocations are `rs₁`, then `rs₂`, then `rs₃` (`hrel`) and the slice is `bytes` with them
(`FuncCode.sliceOk`, decided by the kernel). -/
theorem FuncCode.Placed.slice_bytes {fc : FuncCode} {π : Placement} {code : CodeMap}
    (h : fc.Placed π code) {off : Nat} {rs₁ rs₂ rs₃ : List Reloc} {bytes : List UInt8}
    (hrel : fc.relocs = rs₁ ++ rs₂ ++ rs₃)
    (hok : fc.sliceOk π off rs₁ rs₂ rs₃ bytes = true) :
    ∀ x ∈ codeRange (π.base + BitVec.ofNat 64 off) bytes, x ∈ code := by
  simp only [FuncCode.sliceOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, hlen⟩, hb⟩ := hok
  refine h.bytes_at ?_
  generalize hA : fc.bytes.take off = A
  generalize hB : (fc.bytes.drop off).take bytes.length = B at hb
  generalize hC : (fc.bytes.drop off).drop bytes.length = C
  have hAl : A.length = off := by rw [← hA, List.length_take]; omega
  have hBl : B.length = bytes.length := by
    rw [← hB, List.length_take, List.length_drop]; omega
  have hbytes : fc.bytes = A ++ (B ++ C) := by
    rw [← hA, ← hB, ← hC, List.take_append_drop, List.take_append_drop]
  -- the relocations before the slice fill its prefix alone, those within it the slice alone,
  -- those after it what follows
  obtain ⟨e1, l1⟩ := fillFrom_append_left π 0 (rs := rs₁) (a := A) (B ++ C)
    (fun rl hr => by have := h1 rl hr; omega)
  have hA' : (fillFrom π 0 rs₁ A).length = off := l1.trans hAl
  have e2 := fillFrom_append_right π 0 (rs := rs₂) (fillFrom π 0 rs₁ A) (b := B ++ C)
    (fun rl hr => by have := (h2 rl hr).1; omega)
  rw [hA', Nat.zero_add] at e2
  obtain ⟨e3, l3⟩ := fillFrom_append_left π off (rs := rs₂) (a := B) C
    (fun rl hr => by have := h2 rl hr; have := hBl; omega)
  rw [hb] at e3 l3
  have e4 := fillFrom_append_right π 0 (rs := rs₃) (fillFrom π 0 rs₁ A ++ bytes) (b := C)
    (fun rl hr => by have := h3 rl hr; simp only [List.length_append, hA']; omega)
  have hfill : fc.fill π = fillFrom π 0 rs₁ A ++ (bytes ++
      fillFrom π (0 + (fillFrom π 0 rs₁ A ++ bytes).length) rs₃ C) := by
    rw [fill_eq_fillFrom, hbytes, hrel, fillFrom_append_relocs, fillFrom_append_relocs, e1, e2,
      e3, ← List.append_assoc, e4, List.append_assoc]
  rw [hfill, List.drop_left' hA', List.take_left' rfl]

/-- Block `b`'s bytes in placed code whose bytes are the pieces `ps` (`hb`, by `rfl` on
a lifted program's `[bytes0, bytes1, ⋯].flatten`) of the lengths `lens` (`hlens`, by the kernel once
for the function): its slice of the code from its first instruction's offset `off` on, read from
piece `i` on, `r` bytes into it (`(lens.take i).sum + r = off`), so that the kernel walks the
block's bytes, not the code before it (`FuncCode.Placed.slice_bytes`). -/
theorem FuncCode.Placed.block_slice {fc : FuncCode} {π : Placement} {code : CodeMap}
    (h : fc.Placed π code) {b : Nat} {ps : List (List UInt8)} {lens : List Nat} (i r : Nat)
    {rs₁ rs₂ rs₃ : List Reloc} {bytes : List UInt8}
    (hb : fc.bytes = ps.flatten) (hlens : ps.map List.length = lens)
    (hrel : fc.relocs = rs₁ ++ rs₂ ++ rs₃)
    (hok : (decide ((lens.take i).sum + r = fc.offsets.get (fc.firsts.get b)) &&
      decide (fc.offsets.get (fc.firsts.get b) + bytes.length ≤ lens.sum) &&
      rs₁.all (fun rl => decide (rl.offset + rl.kind.size ≤ fc.offsets.get (fc.firsts.get b))) &&
      rs₂.all (fun rl => decide (fc.offsets.get (fc.firsts.get b) ≤ rl.offset) &&
        decide (rl.offset + rl.kind.size ≤ fc.offsets.get (fc.firsts.get b) + bytes.length)) &&
      rs₃.all (fun rl =>
        decide (fc.offsets.get (fc.firsts.get b) + bytes.length ≤ rl.offset)) &&
      (fillFrom π (fc.offsets.get (fc.firsts.get b)) rs₂
        (((ps.drop i).flatten.drop r).take bytes.length) == bytes)) = true) :
    ∀ x ∈ codeRange (π.blockAddr fc b) bytes, x ∈ code := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hoff, hlen⟩, h1⟩, h2⟩, h3⟩, hfill⟩ := hok
  have hpre : ((ps.take i).flatten).length = (lens.take i).sum := by
    rw [List.length_flatten, ← hlens, List.map_take]
  have hslice : (fc.bytes.drop (fc.offsets.get (fc.firsts.get b))).take bytes.length =
      ((ps.drop i).flatten.drop r).take bytes.length := by
    rw [hb, ← hoff, ← List.take_append_drop i ps, List.flatten_append, ← hpre,
      List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _),
      List.nil_append, Nat.add_sub_cancel_left, List.take_append_drop]
  have htot : fc.bytes.length = lens.sum := by rw [hb, List.length_flatten, hlens]
  refine h.slice_bytes hrel ?_
  simp only [FuncCode.sliceOk, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, htot ▸ hlen⟩, hslice ▸ hfill⟩

end X86Proofs.VM
