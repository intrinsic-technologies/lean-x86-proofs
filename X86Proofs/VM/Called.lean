import X86Proofs.VM.Frame

/-!
# A frame contract's entry, field by field

`FrameInfo.Called` (`VM/Frame.lean`), the entry of a frame contract, holds the frame's entry atoms
(`FrameInfo.entryAtoms`) as a list. A proof that uses one of them (to call a callee with the
caller's stack, to store into the window) wants it by name, as `FrameInfo.Pre` states them on the
machine: these are the projections.

- `FrameInfo.Called.stackAtoms`: the stack atoms (`FrameInfo.stackAtoms`) of the list;
- RSP and DF: `.rsp` (the entry RSP in register 4), `.df` (DF clear);
- the return slot: `.slot` (readable), `.ret` (the return address in it), `.retLow` (below
  4 GiB);
- the window: `.window` (writable, when it is not empty), `.room` (its bytes above `low`), `.align`
  (RSP's alignment).
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

namespace FrameInfo.Called

variable {m : FrameInfo} {code : CodeMap} {core : FnCore} {fr : Activation} {c : core.Ctx}
  {args : CFG.Values Value Reg.count} {mem : Ram}

/-- The stack atoms at the entry: the return slot and address, the window, RSP's alignment. -/
theorem stackAtoms (h : m.Called code core fr c args mem) :
    Refine.Atom.All code args mem (m.stackAtoms fr) := by
  have hf := h.frame
  unfold FrameInfo.entryAtoms FrameInfo.frameAtoms at hf
  rw [Refine.Atom.all_append, Refine.Atom.all_append] at hf
  exact hf.2

/-- RSP at the entry: the activation's `rsp₀`. -/
theorem rsp (h : m.Called code core fr c args mem) : args[4] = ⟨64, fr.rsp⟩ :=
  h.frame.1

/-- DF clear at the entry. -/
theorem df (h : m.Called code core fr c args mem) : args[22] = ⟨1, 0⟩ :=
  h.frame.2.1

/-- The three parts of the stack atoms, as `FrameInfo.stackAtoms` lists them. -/
private theorem parts (h : m.Called code core fr c args mem) :
    (Refine.Readable mem fr.rsp 8 ∧ memLoad mem fr.rsp 64 = fr.ret ∧ fr.ret.toNat < 2 ^ 32) ∧
      Refine.Atom.All code args mem (if m.window = 0 then [.fact (fr.low.toNat ≤ fr.rsp.toNat)]
        else [.writable (fr.rsp - BitVec.ofNat 64 m.window) m.window,
          .fact (fr.low.toNat + m.window ≤ fr.rsp.toNat)]) ∧
      fr.rsp.toNat % 16 = 8 := by
  have hs := h.stackAtoms
  unfold FrameInfo.stackAtoms at hs
  rw [Refine.Atom.all_append, Refine.Atom.all_append] at hs
  obtain ⟨⟨⟨hslot, hret, hlow, -⟩, hwin⟩, halign, -⟩ := hs
  exact ⟨⟨hslot, hret, hlow⟩, hwin, halign⟩

/-- The return slot, readable at the entry. -/
theorem slot (h : m.Called code core fr c args mem) : Refine.Readable mem fr.rsp 8 :=
  h.parts.1.1

/-- The return address, in the return slot at the entry. -/
theorem ret (h : m.Called code core fr c args mem) : memLoad mem fr.rsp 64 = fr.ret :=
  h.parts.1.2.1

/-- The return address, below 4 GiB. -/
theorem retLow (h : m.Called code core fr c args mem) : fr.ret.toNat < 2 ^ 32 :=
  h.parts.1.2.2

/-- The window below `rsp₀` (`FrameInfo.window` bytes), writable at the entry when it is not
empty. -/
theorem window (h : m.Called code core fr c args mem) (hw : 0 < m.window) :
    Refine.Writable code mem (fr.rsp - BitVec.ofNat 64 m.window) m.window := by
  have hwin := h.parts.2.1
  split at hwin
  · omega
  · exact hwin.1

/-- The window's room: its bytes lie above `low`. -/
theorem room (h : m.Called code core fr c args mem) : fr.low.toNat + m.window ≤ fr.rsp.toNat := by
  have hwin := h.parts.2.1
  split at hwin
  · rename_i h0
    rw [h0]
    exact hwin.1
  · exact hwin.2.1

/-- RSP's alignment at the entry: 8 past a multiple of 16 (the call pushed the return address). -/
theorem align (h : m.Called code core fr c args mem) : fr.rsp.toNat % 16 = 8 :=
  h.parts.2.2

end FrameInfo.Called

end X86Proofs.VM
