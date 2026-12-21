import X86Proofs.VM.Frame
import X86Proofs.VM.GprWidths
import X86Proofs.Refine.Lemma.Store
import X86Proofs.Lift.Rep

/-!
# Calls with frames: a caller's frame through a callee's frame contract

A call composes two contracts with frames (`FrameInfo.withFrame`, `VM/Frame.lean`): the caller's
frame atoms at the call give the callee's entry atoms, and the callee's return atoms with the
caller's frame at the call give the caller's frame after it. Both follow from the frames' literals
(their depths, registers and slots), so a proof names the lemmas here and decides the literals'
side conditions (`by decide`), never unpacking a frame atom by hand
.

- **Frames as facts.** `FrameInfo.FrameOk`, `FrameInfo.StackOk`: a block frame's atoms
  (`frameAtoms_iff`) and the stack atoms (`stackAtoms_iff`) as structures; `doneAtoms_iff`, the
  return atoms.
- **Registers by list.** `RegsAgree rs args args'`: `args'` has `args`' registers `rs`;
  `RegsWide rs args`: the registers `rs` are 64-bit values. Both are equations of lists, so that a
  block's step equation, whose registers are a literal of its arguments, proves them by `rfl`.
- **A call that returns.** `Activation.ofCall fr rsp ret args m`: the callee's activation at a call
  from activation `fr` (its entry values the call's registers). `FrameInfo.entryAtoms_ofCall`: the
  caller's frame at the call (`bf`, after the push of the return address) gives the callee's entry
  atoms. `FrameInfo.Returned.resume`: the callee's return gives the caller's frame at its
  continuation (`bfK`), when the callee's footprint lies apart from the caller's slots
  (`RegionsApart`, `BlockFrame.slotRegions`). `Satisfies.callFramed`: both, through
  `Satisfies.call_cont`; the frame's guard accepts the return by `Returned.tag`.
- **A tail call.** `Activation.tail fr set args m`: the callee's activation at a jump, `fr`'s but
  the argument registers `set`, which the jump sets. `FrameInfo.entryAtoms_tail`: the caller's entry
  (its stack), a write frame of the memory since, and its frame at the jump's block give the
  callee's entry atoms. `FrameInfo.Returned.ofTail`: the callee's return is the caller's.
  `Satisfies.tailFramed`: both, through `Satisfies.tail_exec`. `Satisfies.of_tail_stub`: a function
  whose one block sets registers and jumps, from the callee's contract.
- **Flat contracts** (`FnSpec.flat`: the whole register file and memory, as `memcpy`'s and
  `memset`'s, `UserProofs/`). `Satisfies.withFrame_of_flat`: a contract with a frame from one, and
  `RamWriteFrame.memCopy`, `RamWriteFrame.memFill`, the write frames of a copy and a fill.

Each lemma's side conditions on the frames' literals are one decidable proposition
(`FrameInfo.CallEntryOk`, `CallResumeOk`, `TailEntryOk`, `TailReturnOk`, `FlatOk`).
-/

namespace X86Proofs.Refine

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift Prelude

/-- Each region of `rs` lies apart from each region of `rs'`, as numbers. -/
def RegionsApart (rs rs' : List MemoryRegion) : Prop :=
  ∀ r ∈ rs, ∀ r' ∈ rs', r.start + r.size ≤ r'.start ∨ r'.start + r'.size ≤ r.start

/-- No region lies anywhere: apart from all. -/
theorem RegionsApart.nil (rs : List MemoryRegion) : RegionsApart [] rs :=
  fun _ h => nomatch h

/-- The bytes of a region of `rs'` lie apart from each region of `rs` (`Outside`'s form). -/
theorem RegionsApart.outside {rs rs' : List MemoryRegion} (h : RegionsApart rs rs') {a : BitVec 64}
    {n : Nat} (ha : ⟨a.toNat, n⟩ ∈ rs') :
    ∀ r ∈ rs, a.toNat + n ≤ r.start ∨ r.start + r.size ≤ a.toNat :=
  fun r hr => (h r hr _ ha).symm

/-- A copy inside the regions keeps a frame. -/
theorem RamWriteFrame.memCopy {o mem : Ram} {regions : List MemoryRegion}
    (h : RamWriteFrame o mem regions) {dst : BitVec 64} (src : BitVec 64) {n : Nat}
    (hin : InRegions regions dst n) : RamWriteFrame o (memCopy mem dst src n) regions := by
  rw [memCopy_eq_memStore]
  exact h.memStore _ (by rwa [Nat.mul_div_cancel_left n (by decide : 0 < 8)])

/-- A fill inside the regions keeps a frame. -/
theorem RamWriteFrame.memFill {o mem : Ram} {regions : List MemoryRegion}
    (h : RamWriteFrame o mem regions) {dst : BitVec 64} {w : Nat} (v : BitVec w) {count : Nat}
    (hin : InRegions regions dst (w * count / 8)) :
    RamWriteFrame o (memFill mem dst v count) regions := by
  rw [memFill_eq_memStore]
  exact h.memStore _ hin

/-- The `n` bytes at `a`, not wrapping, lie inside the regions when their own region is one. -/
theorem InRegions.of_mem {regions : List MemoryRegion} {a : BitVec 64} {n : Nat}
    (hr : ⟨a.toNat, n⟩ ∈ regions) (h : a.toNat + n ≤ 2 ^ 64) : InRegions regions a n :=
  ⟨_, hr, Nat.le_refl _, Nat.le_refl _, h⟩

/-- Every atom of a mapped list: each element's. -/
theorem Atom.all_map_iff {code : CodeMap} {args : CFG.Values Value Reg.count} {mem : Ram} {α : Type}
    {f : α → Atom} : ∀ {l : List α}, Refine.Atom.All code args mem (l.map f) ↔
      ∀ x ∈ l, (f x).Holds code args mem
  | [] => by simp [Refine.Atom.All]
  | _ :: _ => by simp only [List.map_cons, Refine.Atom.All, all_map_iff, List.forall_mem_cons]

end X86Proofs.Refine

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift
open X86Proofs.Refine (RamWriteFrame Readable Writable Outside RegionsWithin RegionsApart InRegions)

/-! ## Helpers -/

/-- A value of width `w` is its bits at `w`. -/
private theorem value_eq_of_width {v : Value} {w : Nat} (h : v.width = w) : v = ⟨w, v.get w⟩ := by
  obtain ⟨w', b⟩ := v
  dsimp only at h
  subst h
  simp only [Value.get, BitVec.setWidth_eq]

/-- `a - d` as a number, when `d` is at most `a`. -/
private theorem toNat_sub_ofNat' (a : BitVec 64) {d : Nat} (h : d ≤ a.toNat) :
    (a - BitVec.ofNat 64 d).toNat = a.toNat - d := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := a.isLt
  omega

/-- A region's frame over more regions. -/
private theorem ramWriteFrame_mono {o m : Ram} {rs rs' : List Prelude.MemoryRegion}
    (h : RamWriteFrame o m rs) (hw : RegionsWithin rs rs') : RamWriteFrame o m rs' :=
  (Refine.RamWriteFrame.refl o rs').trans h hw

/-- A region and more inside the same region and more. -/
private theorem regionsWithin_cons {r : Prelude.MemoryRegion} {rs rs' : List Prelude.MemoryRegion}
    (h : RegionsWithin rs rs') : RegionsWithin (r :: rs) (r :: rs') := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ⟨x, List.mem_cons_self, Nat.le_refl _, Nat.le_refl _⟩
  · obtain ⟨y, hy, h1, h2⟩ := h x hx
    exact ⟨y, List.mem_cons_of_mem _ hy, h1, h2⟩

/-- Two registers with the same entry at `i`. -/
private theorem get_of_getElem? {v w : CFG.Values Value Reg.count} {i : Nat} (hi : i < Reg.count)
    (h : v[i]? = w[i]?) : v[i] = w[i] := by
  simpa only [Vector.getElem?_eq_getElem hi, Option.some.injEq] using h

/-! ## Registers by list -/

/-- `args'` has `args`' registers `rs` (by number), as an equation of lists: `rfl` when `args'` is
a literal of `args`' registers (a block's step equation). -/
def RegsAgree (rs : List Nat) (args args' : CFG.Values Value Reg.count) : Prop :=
  rs.map (fun r => args'[r]?) = rs.map (fun r => args[r]?)

/-- The registers `rs` (by number) of `args` are 64-bit values, as an equation of lists: `rfl`
when each is a literal one (a block's step equation). -/
def RegsWide (rs : List Nat) (args : CFG.Values Value Reg.count) : Prop :=
  rs.map (fun r => (args[r]?).map Value.width) = rs.map fun _ => some 64

/-- `RegsWide` register by register: each a 64-bit value. -/
theorem RegsWide.of_get {rs : List Nat} {args : CFG.Values Value Reg.count}
    (h : ∀ r ∈ rs, ∃ hlt : r < Reg.count, args[r] = ⟨64, args[r].get 64⟩) : RegsWide rs args :=
  List.map_congr_left fun r hr => by
    obtain ⟨hlt, e⟩ := h r hr
    rw [Vector.getElem?_eq_getElem hlt, Option.map_some, e]

/-- The saved general-purpose registers, each 64 bits wide. -/
theorem RegsWide.calleeSavedNumbers_of_get {args : CFG.Values Value Reg.count}
    (h3 : args[3] = ⟨64, args[3].get 64⟩) (h5 : args[5] = ⟨64, args[5].get 64⟩)
    (h12 : args[12] = ⟨64, args[12].get 64⟩) (h13 : args[13] = ⟨64, args[13].get 64⟩)
    (h14 : args[14] = ⟨64, args[14].get 64⟩) (h15 : args[15] = ⟨64, args[15].get 64⟩) :
    RegsWide Activation.calleeSavedNumbers args :=
  RegsWide.of_get fun r hr => by
    simp only [Activation.calleeSavedNumbers, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, h3⟩
    · exact ⟨by decide, h5⟩
    · exact ⟨by decide, h12⟩
    · exact ⟨by decide, h13⟩
    · exact ⟨by decide, h14⟩
    · exact ⟨by decide, h15⟩

/-- A register of `rs` of `args'`: `args`'. -/
theorem RegsAgree.get {rs : List Nat} {args args' : CFG.Values Value Reg.count}
    (h : RegsAgree rs args args') {r : Nat} (hr : r ∈ rs) (hlt : r < Reg.count) :
    args'[r] = args[r] :=
  get_of_getElem? hlt (List.map_inj_left.1 h r hr)

/-- A register of `rs` of `args`: a 64-bit value, its bits at 64. -/
theorem RegsWide.get {rs : List Nat} {args : CFG.Values Value Reg.count} (h : RegsWide rs args)
    {r : Nat} (hr : r ∈ rs) (hlt : r < Reg.count) : args[r] = ⟨64, args[r].get 64⟩ := by
  have := List.map_inj_left.1 h r hr
  simp only [Vector.getElem?_eq_getElem hlt, Option.map_some, Option.some.injEq] at this
  exact value_eq_of_width this

/-- Registers 0–15 of 64 bits (the ABI's shape, `AbiShape`) are 64 bits at any list of them. -/
theorem RegsWide.of_abiShape {rs : List Nat} {args : CFG.Values Value Reg.count}
    (h : AbiShape args) (hrs : ∀ r ∈ rs, r < 16) : RegsWide rs args :=
  List.map_congr_left fun r hr => by
    have hlt : r < Reg.count := Nat.lt_of_lt_of_le (hrs r hr) (by decide)
    simp only [Vector.getElem?_eq_getElem hlt, Option.map_some, h.gpr r (hrs r hr) hlt]

/-! ## Activations at calls -/

namespace Activation

/-- The floating-point registers a frame holds, by number: MXCSR, the x87 tag and control
words. -/
def fpNumbers : List Nat := [39, 50, 51]

/-- `below d` is `rsp₀ - d`, `d = 0` too. -/
theorem below_eq (fr : Activation) (d : Nat) : fr.below d = fr.rsp - BitVec.ofNat 64 d := by
  unfold below
  split
  · subst_vars
    simp
  · rfl

/-- Eight bytes above `rsp₀ - (d + 8)`: `rsp₀ - d`. -/
theorem below_add_eight (fr : Activation) (d : Nat) : fr.below (d + 8) + 8 = fr.below d := by
  rw [below_eq, below_eq]
  apply BitVec.eq_of_toNat_eq
  have h8 : (8 : BitVec 64).toNat = 8 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, h8]
  have := fr.rsp.isLt
  omega

/-- An entry value other than a floating-point register's: the general-purpose register's. -/
theorem entryValue_of_not_fp (fr : Activation) {r : Nat} (h : r ∉ fpNumbers) :
    fr.entryValue r = ⟨64, fr.entryReg r⟩ := by
  unfold entryValue
  split <;> simp_all [fpNumbers]

/-- Two activations with the same floating-point entries and the same entry of register `r`
have the same entry value of `r`. -/
theorem entryValue_congr {fr fr' : Activation} (hm : fr'.mxcsr = fr.mxcsr) (ht : fr'.ftw = fr.ftw)
    (hc : fr'.fcw = fr.fcw) {r : Nat} (h : fr'.entryReg r = fr.entryReg r) :
    fr'.entryValue r = fr.entryValue r := by
  by_cases hf : r ∈ fpNumbers
  · simp only [fpNumbers, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> simp only [entryValue, hm, ht, hc]
  · rw [entryValue_of_not_fp _ hf, entryValue_of_not_fp _ hf, h]

/-- A general-purpose register a frame holds other than RSP is no floating-point one. -/
theorem not_fp_of_gpr {r : Nat} (h : r ∈ calleeSavedNumbers ++ argumentNumbers) :
    r ∉ fpNumbers := by
  simp only [calleeSavedNumbers, argumentNumbers, fpNumbers, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  omega

/-- The callee's activation at a call from activation `fr`, with RSP `rsp` (past the pushed
return address) and return address `ret`, the call's registers `args` and memory `m`: its memory at
entry `m`, its `low` the caller's, the entry values of the callee-saved and argument registers
`args`', those of MXCSR, the x87 tag and control words and FS the caller's. -/
def ofCall (fr : Activation) (rsp ret : BitVec 64) (args : CFG.Values Value Reg.count) (m : Ram) :
    Activation where
  original := m
  rsp := rsp
  ret := ret
  low := fr.low
  rbx := args[3].get 64
  rbp := args[5].get 64
  r12 := args[12].get 64
  r13 := args[13].get 64
  r14 := args[14].get 64
  r15 := args[15].get 64
  rdi := args[7].get 64
  rsi := args[6].get 64
  rdx := args[2].get 64
  rcx := args[1].get 64
  r8 := args[8].get 64
  r9 := args[9].get 64
  mxcsr := fr.mxcsr
  ftw := fr.ftw
  fcw := fr.fcw
  fs := fr.fs

/-- The callee's activation at a jump to it from activation `fr`, with the jump's registers `args`
and memory `m`: `fr`'s, but its memory at entry `m` and the entry values of the argument registers
`set` (by number) `args`'. A register the jump does not set keeps its entry value, so the
callee's contract reads `fr`'s for it. -/
def tail (fr : Activation) (set : List Nat) (args : CFG.Values Value Reg.count) (m : Ram) :
    Activation :=
  { fr with
    original := m
    rdi := bif set.contains 7 then args[7].get 64 else fr.rdi
    rsi := bif set.contains 6 then args[6].get 64 else fr.rsi
    rdx := bif set.contains 2 then args[2].get 64 else fr.rdx
    rcx := bif set.contains 1 then args[1].get 64 else fr.rcx
    r8 := bif set.contains 8 then args[8].get 64 else fr.r8
    r9 := bif set.contains 9 then args[9].get 64 else fr.r9 }

/-- The registers (by number) holding their entry values that a jump keeps for `Activation.tail`,
the jump setting the argument registers `set`: the callee-saved and floating-point registers, the
other argument registers. -/
def tailRegs (set : List Nat) : List Nat :=
  calleeSavedNumbers ++ fpNumbers ++ argumentNumbers.filter fun r => !set.contains r

/-- The registers (by number) a jump keeps for `Activation.tail`, the jump setting the argument
registers `set`: RSP, DF and `tailRegs set`. -/
def tailKept (set : List Nat) : List Nat :=
  4 :: 22 :: tailRegs set

variable {fr : Activation} {rsp ret : BitVec 64} {args : CFG.Values Value Reg.count} {m : Ram}
  {set : List Nat}

/-- A callee-saved or argument register's entry value at a call: the call's register. -/
theorem ofCall_entryReg {r : Nat} (hr : r ∈ calleeSavedNumbers ++ argumentNumbers)
    (hlt : r < Reg.count) : (fr.ofCall rsp ret args m).entryReg r = args[r].get 64 := by
  simp only [calleeSavedNumbers, argumentNumbers, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- A floating-point register's entry value at a call: the caller's. -/
theorem ofCall_entryValue_fp {r : Nat} (hr : r ∈ fpNumbers) :
    (fr.ofCall rsp ret args m).entryValue r = fr.entryValue r := by
  simp only [fpNumbers, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> rfl

/-- An entry value a jump does not set: the caller's. -/
theorem tail_entryReg_of_not_set :
    ∀ {r : Nat}, set.contains r = false → (fr.tail set args m).entryReg r = fr.entryReg r
  | 1, h | 2, h | 6, h | 7, h | 8, h | 9, h => by simp only [tail, entryReg, h, Bool.cond_false]
  | 0, _ | 3, _ | 4, _ | 5, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | _ + 16, _ => rfl

/-- The entry value of a register other than an argument register at a jump: the caller's. -/
theorem tail_entryReg_of_not_mem :
    ∀ {r : Nat}, r ∉ argumentNumbers → (fr.tail set args m).entryReg r = fr.entryReg r
  | 1, h | 2, h | 6, h | 7, h | 8, h | 9, h => absurd (by decide) h
  | 0, _ | 3, _ | 4, _ | 5, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | _ + 16, _ => rfl

/-- The entry value of an argument register a jump sets: the jump's register. -/
theorem tail_entryReg_set {r : Nat} (hr : r ∈ argumentNumbers) (hs : set.contains r = true)
    (hlt : r < Reg.count) : (fr.tail set args m).entryReg r = args[r].get 64 := by
  simp only [argumentNumbers, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [tail, entryReg, hs, Bool.cond_true]

end Activation

/-- The regions of a caller's return slot and of the save slots of its frame `bf`, 8 bytes each:
what a callee's footprint must lie apart from for the caller to resume (`Returned.resume`). -/
def BlockFrame.slotRegions (bf : BlockFrame) (fr : Activation) : List Prelude.MemoryRegion :=
  ⟨fr.rsp.toNat, 8⟩ :: bf.slots.map fun x => ⟨(fr.rsp - BitVec.ofNat 64 x.1).toNat, 8⟩

/-! ## Frames as facts -/

namespace FrameInfo

/-- The stack atoms (`FrameInfo.stackAtoms`) of activation `fr` of a function with frame `m`, as
facts of the memory `mem`: the return slot readable and holding the return address, below 4 GiB,
the window writable with room above `low`, RSP aligned. -/
structure StackOk (m : FrameInfo) (code : CodeMap) (mem : Ram) (fr : Activation) : Prop where
  slot : Readable mem fr.rsp 8
  ret : memLoad mem fr.rsp 64 = fr.ret
  retLow : fr.ret.toNat < 2 ^ 32
  window : 0 < m.window → Writable code mem (fr.rsp - BitVec.ofNat 64 m.window) m.window
  room : fr.low.toNat + m.window ≤ fr.rsp.toNat
  align : fr.rsp.toNat % 16 = 8

/-- A block frame's atoms (`FrameInfo.frameAtoms`) as facts: RSP, DF clear, the registers and the
slots holding their entry values, the stack atoms. -/
structure FrameOk (m : FrameInfo) (code : CodeMap) (bf : BlockFrame) (fr : Activation)
    (args : CFG.Values Value Reg.count) (mem : Ram) : Prop where
  rsp : args[4] = ⟨64, fr.below bf.depth⟩
  df : args[22] = ⟨1, 0⟩
  regs : ∀ x ∈ bf.regs, args[x.1] = fr.entryValue x.2
  slots : ∀ x ∈ bf.slots, memLoad mem (fr.rsp - BitVec.ofNat 64 x.1) 64 = fr.entryReg x.2
  stack : m.StackOk code mem fr

variable {m : FrameInfo} {code : CodeMap} {bf : BlockFrame} {fr : Activation}
  {args : CFG.Values Value Reg.count} {mem : Ram}

/-- The stack atoms hold exactly when `StackOk` does. -/
theorem stackAtoms_iff :
    Refine.Atom.All code args mem (m.stackAtoms fr) ↔ m.StackOk code mem fr := by
  unfold FrameInfo.stackAtoms
  rw [Refine.Atom.all_append, Refine.Atom.all_append]
  constructor
  · rintro ⟨⟨⟨hslot, hret, hlow, -⟩, hwin⟩, halign, -⟩
    by_cases hz : m.window = 0
    · simp only [hz, ↓reduceIte] at hwin
      have h1 : fr.low.toNat ≤ fr.rsp.toNat := hwin.1
      exact ⟨hslot, hret, hlow, fun h => absurd hz (by omega), by omega, halign⟩
    · simp only [hz, ↓reduceIte] at hwin
      exact ⟨hslot, hret, hlow, fun _ => hwin.1, hwin.2.1, halign⟩
  · intro h
    refine ⟨⟨⟨h.slot, h.ret, h.retLow, trivial⟩, ?_⟩, h.align, trivial⟩
    have := h.room
    by_cases hz : m.window = 0
    · simp only [hz, ↓reduceIte]
      exact ⟨show fr.low.toNat ≤ fr.rsp.toNat by omega, trivial⟩
    · simp only [hz, ↓reduceIte]
      exact ⟨h.window (by omega), h.room, trivial⟩

/-- A block frame's atoms hold exactly when `FrameOk` does. -/
theorem frameAtoms_iff :
    Refine.Atom.All code args mem (m.frameAtoms bf fr) ↔ m.FrameOk code bf fr args mem := by
  unfold FrameInfo.frameAtoms
  simp only [Refine.Atom.all_append, Refine.all_cons, Refine.Atom.all_map_iff, stackAtoms_iff]
  exact ⟨fun ⟨⟨⟨h4, h22, hr⟩, hs⟩, hst⟩ => ⟨h4, h22, hr, hs, hst⟩,
    fun h => ⟨⟨⟨h.rsp, h.df, h.regs⟩, h.slots⟩, h.stack⟩⟩

/-- A function's return atoms (`FrameInfo.doneAtoms`) as facts. -/
theorem doneAtoms_iff {vals : CFG.Values Value Reg.count} :
    Refine.Atom.All code vals mem (m.doneAtoms fr) ↔
      vals[4] = ⟨64, fr.rsp + 8⟩ ∧ vals[22] = ⟨1, 0⟩ ∧
      (∀ r ∈ m.preserved, vals[r] = ⟨64, fr.entryReg r⟩) ∧
      (∀ r ∈ m.fpPreserved, vals[r] = fr.entryValue r) := by
  unfold FrameInfo.doneAtoms
  simp only [Refine.Atom.all_append, Refine.all_cons, Refine.Atom.all_map_iff]
  exact ⟨fun ⟨⟨h4, h22, hp⟩, hf⟩ => ⟨h4, h22, hp, hf⟩, fun ⟨h4, h22, hp, hf⟩ => ⟨⟨h4, h22, hp⟩, hf⟩⟩

/-- Register `r` holds the entry value of `e` where the frame says so (by number). -/
theorem FrameOk.reg (h : m.FrameOk code bf fr args mem) {r e : Nat}
    (hx : ∃ x ∈ bf.regs, x.1.val = r ∧ x.2 = e) (hr : r < Reg.count) :
    args[r] = fr.entryValue e := by
  obtain ⟨x, hx, rfl, rfl⟩ := hx
  exact h.regs x hx

/-- The registers of a function's entry frame, each its own entry value, are the callee-saved, the
argument and the floating-point ones. -/
theorem entryRegs_spec : ∀ x ∈ entryRegs, x.1.val = x.2 ∧
    (x.2 ∈ Activation.calleeSavedNumbers ++ Activation.argumentNumbers ∨
      x.2 ∈ Activation.fpNumbers) := by
  decide

/-- Each callee-saved, argument and floating-point register holds its entry value at a function's
entry. -/
theorem entryRegs_mem : ∀ r ∈ Activation.calleeSavedNumbers ++ Activation.argumentNumbers ++
    Activation.fpNumbers, ∃ x ∈ entryRegs, x.1.val = r ∧ x.2 = r := by
  decide

/-- At a function's entry, each register of `Activation.entryNumbers` (RSP among them) holds its
entry value. -/
theorem FrameOk.entry_get (h : m.FrameOk code entryFrame fr args mem) :
    ∀ r ∈ Activation.entryNumbers, ∀ hr : r < Reg.count, (args[r]'hr).get 64 = fr.entryReg r := by
  intro r hr hlt
  have hc : r = 4 ∨ r ∈ Activation.calleeSavedNumbers ++ Activation.argumentNumbers := by
    simp only [Activation.entryNumbers, Activation.calleeSavedNumbers, Activation.argumentNumbers,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    omega
  rcases hc with rfl | hc
  · rw [show args[4] = _ from h.rsp, Value.get_mk]
    rfl
  · rw [h.reg (entryRegs_mem r (List.mem_append_left _ hc)) hlt,
      Activation.entryValue_of_not_fp _ (Activation.not_fp_of_gpr hc), Value.get_mk]

/-! ## A call that returns -/

/-- The side conditions of the callee's entry at a call (`entryAtoms_ofCall`) on the literals of
the caller's frame `mf`, its frame at the call `bf` (after the push of the return address), the
callee's `mg` and the registers `set` whose width the caller states (`RegsWide`): the return slot
inside the caller's window and the callee's window below it, RSP aligned for the callee, the
floating-point registers holding their entry values, and each callee-saved and argument register
of 64 bits (in `set`, or holding a general-purpose register's entry value). -/
abbrev CallEntryOk (mf mg : FrameInfo) (bf : BlockFrame) (set : List Nat) : Prop :=
  8 ≤ bf.depth ∧ bf.depth % 16 = 0 ∧ bf.depth + mg.window ≤ mf.window ∧
    (∀ r ∈ Activation.fpNumbers, ∃ x ∈ bf.regs, x.1.val = r ∧ x.2 = r) ∧
    ∀ r ∈ Activation.calleeSavedNumbers ++ Activation.argumentNumbers,
      r ∈ set ∨ ∃ x ∈ bf.regs, x.1.val = r ∧ x.2 ∉ Activation.fpNumbers

/-- The side conditions of the caller's resumption after a call (`Returned.resume`) on the
literals of the caller's frame `mf`, its frame at the call `bf` and at the continuation `bfK`, and
the callee's `mg`: RSP 8 bytes above the call's, each register of `bfK` held at the call and kept
by the callee (`preserved`, or `fpPreserved`), each slot of `bfK` held at the call and at or above
the callee's stack. -/
abbrev CallResumeOk (mf mg : FrameInfo) (bf bfK : BlockFrame) : Prop :=
  bfK.depth + 8 = bf.depth ∧ bf.depth ≤ mf.window ∧
    (∀ x ∈ bfK.regs, x ∈ bf.regs ∧
      ((x.1 ∈ mg.preserved ∧
          x.1.val ∈ Activation.calleeSavedNumbers ++ Activation.argumentNumbers ∧
          x.2 ∉ Activation.fpNumbers) ∨
        (x.1 ∈ mg.fpPreserved ∧ x.1.val = x.2 ∧ x.2 ∈ Activation.fpNumbers))) ∧
    ∀ x ∈ bfK.slots, x ∈ bf.slots ∧ x.1 ≤ bf.depth

/-- `CallResumeOk` is decided (`x86_call`'s `decide`) one bounded quantifier at a time: on Lean
4.36 one search for the whole conjunction exceeds `synthInstance.maxSize`. -/
instance (mf mg : FrameInfo) (bf bfK : BlockFrame) : Decidable (CallResumeOk mf mg bf bfK) :=
  have : Decidable (∀ x ∈ bfK.regs, x ∈ bf.regs ∧
      ((x.1 ∈ mg.preserved ∧
          x.1.val ∈ Activation.calleeSavedNumbers ++ Activation.argumentNumbers ∧
          x.2 ∉ Activation.fpNumbers) ∨
        (x.1 ∈ mg.fpPreserved ∧ x.1.val = x.2 ∧ x.2 ∈ Activation.fpNumbers))) :=
    inferInstance
  have : Decidable (∀ x ∈ bfK.slots, x ∈ bf.slots ∧ x.1 ≤ bf.depth) := inferInstance
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

variable {mf mg : FrameInfo} {bfK : BlockFrame} {ret : BitVec 64} {set : List Nat}

/-- **The callee's entry at a call.** The caller's frame `bf` at a call (after the push of the
return address `ret`, which the slot at the new RSP holds), with the registers of `set` of 64 bits,
gives the callee's entry atoms at its activation `Activation.ofCall`. -/
theorem entryAtoms_ofCall (hat : Refine.Atom.All code args mem (mf.frameAtoms bf fr))
    (hret : memLoad mem (fr.below bf.depth) 64 = ret) (hretLow : ret.toNat < 2 ^ 32)
    (hwidth : RegsWide set args) (hlit : mf.CallEntryOk mg bf set) :
    Refine.Atom.All code args mem (mg.entryAtoms (fr.ofCall (fr.below bf.depth) ret args mem)) := by
  obtain ⟨h8, h16, hwin, hfp, hgpr⟩ := hlit
  have h := frameAtoms_iff.1 hat
  have hst := h.stack
  have hroom := hst.room
  have hlow := hst.slot.low
  have hW : 0 < mf.window := by omega
  have hd : (fr.below bf.depth).toNat = fr.rsp.toNat - bf.depth := by
    rw [Activation.below_eq, toNat_sub_ofNat' _ (by omega)]
  have hWa : (fr.rsp - BitVec.ofNat 64 mf.window).toNat = fr.rsp.toNat - mf.window :=
    toNat_sub_ofNat' _ (by omega)
  have hcw := hst.window hW
  refine frameAtoms_iff.2 ⟨h.rsp, h.df, ?_, (fun _ h => by cases h), ?_⟩
  · rintro ⟨⟨r, hr⟩, e⟩ hx
    obtain ⟨hre, hc⟩ := entryRegs_spec _ hx
    dsimp only at hre hc
    subst hre
    show args[r] = _
    rcases hc with hg | hf
    · rw [Activation.entryValue_of_not_fp _ (Activation.not_fp_of_gpr hg),
        Activation.ofCall_entryReg hg hr]
      rcases hgpr r hg with hs | hx
      · exact hwidth.get hs hr
      · obtain ⟨y, hy, hy1, hy2⟩ := hx
        rw [h.reg ⟨y, hy, hy1, rfl⟩ hr, Activation.entryValue_of_not_fp _ hy2, Value.get_mk]
    · rw [Activation.ofCall_entryValue_fp hf]
      exact h.reg (hfp r hf) hr
  · refine ⟨?_, hret, hretLow, fun hpos => ?_, ?_, ?_⟩
    · show Readable mem (fr.below bf.depth) 8
      exact hcw.readable.sub (by rw [hWa, hd]; omega) (by rw [hWa, hd]; omega)
    · show Writable code mem (fr.below bf.depth - BitVec.ofNat 64 mg.window) mg.window
      have : (fr.below bf.depth - BitVec.ofNat 64 mg.window).toNat =
          fr.rsp.toNat - bf.depth - mg.window := by
        rw [toNat_sub_ofNat' _ (by rw [hd]; omega), hd]
      exact hcw.sub (by rw [hWa, this]; omega) (by rw [hWa, this]; omega)
    · show fr.low.toNat + mg.window ≤ (fr.below bf.depth).toNat
      rw [hd]
      omega
    · show (fr.below bf.depth).toNat % 16 = 8
      rw [hd]
      have := hst.align
      omega

/-- **The caller's frame after a call.** The callee's return (`FrameInfo.Returned`, of its
activation `Activation.ofCall` at the caller's frame `bf` at the call), with its footprint apart
from the caller's return slot and the save slots of `bf`, gives the caller's frame `bfK` at the
continuation, of the return's registers and memory. -/
theorem Returned.resume {core : FnCore} {c : core.Ctx} {o : CFG.Output Value Ram Reg.count}
    (hat : Refine.Atom.All code args mem (mf.frameAtoms bf fr))
    (hr : mg.Returned code core (fr.ofCall (fr.below bf.depth) ret args mem) c o)
    (hfp : RegionsApart (core.footprint c (fr.ofCall (fr.below bf.depth) ret args mem))
      (bf.slotRegions fr))
    (hlit : mf.CallResumeOk mg bf bfK) :
    Refine.Atom.All code o.values o.store (mf.frameAtoms bfK fr) := by
  obtain ⟨hdep, hW, hregs, hslots⟩ := hlit
  have h := frameAtoms_iff.1 hat
  have hst := h.stack
  have hroom := hst.room
  have hlow := hst.slot.low
  obtain ⟨h4, h22, hpres, hfpres⟩ := doneAtoms_iff.1 hr.frame
  have hd : (fr.below bf.depth).toNat = fr.rsp.toNat - bf.depth := by
    rw [Activation.below_eq, toNat_sub_ofNat' _ (by omega)]
  -- the bytes at or above the callee's entry RSP, apart from its footprint, are as at the call
  have hout : ∀ a : BitVec 64, ⟨a.toNat, 8⟩ ∈ bf.slotRegions fr →
      fr.rsp.toNat - bf.depth ≤ a.toNat → a.toNat + 8 ≤ 2 ^ 64 →
      memLoad o.store a 64 = memLoad mem a 64 := fun a ha h1 h2 =>
    hr.written.memLoad_eq ⟨h2, List.forall_mem_cons.2
      ⟨Or.inr (by simp only [Activation.region, Activation.ofCall, hd]; omega), hfp.outside ha⟩⟩
  refine frameAtoms_iff.2 ⟨?_, h22, ?_, ?_, ?_⟩
  · rw [show o.values[4] = _ from h4, ← hdep]
    exact congrArg (Value.mk 64) (Activation.below_add_eight fr _)
  · rintro ⟨⟨r, hr'⟩, e⟩ hx
    obtain ⟨hxb, hc⟩ := hregs _ hx
    show o.values[r] = _
    rcases hc with ⟨hp, hg, hne⟩ | ⟨hp, hre, hf⟩
    · have hv : o.values[r] = _ := hpres _ hp
      dsimp only at hg hne
      rw [hv, Activation.ofCall_entryReg hg hr', h.reg ⟨_, hxb, rfl, rfl⟩ hr',
        Activation.entryValue_of_not_fp _ hne, Value.get_mk]
    · have hv : o.values[r] = _ := hfpres _ hp
      dsimp only at hre hf
      subst hre
      rw [hv, Activation.ofCall_entryValue_fp hf]
  · rintro ⟨k, e⟩ hx
    obtain ⟨hxb, hk⟩ := hslots _ hx
    dsimp only at hk
    show memLoad o.store (fr.rsp - BitVec.ofNat 64 k) 64 = fr.entryReg e
    have hka : (fr.rsp - BitVec.ofNat 64 k).toNat = fr.rsp.toNat - k :=
      toNat_sub_ofNat' _ (by omega)
    have hm : (⟨(fr.rsp - BitVec.ofNat 64 k).toNat, 8⟩ : Prelude.MemoryRegion) ∈
        bf.slotRegions fr := List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, hxb, rfl⟩)
    rw [hout _ hm (by omega) (by omega)]
    exact h.slots (k, e) hxb
  · have hw : RamWriteFrame mem o.store _ := hr.written
    refine ⟨hst.slot.of_frame hw, ?_, hst.retLow, fun hpos => (hst.window hpos).of_frame hw,
      hst.room, hst.align⟩
    have hm : (⟨fr.rsp.toNat, 8⟩ : Prelude.MemoryRegion) ∈ bf.slotRegions fr := List.mem_cons_self
    rw [hout fr.rsp hm (by omega) (by omega)]
    exact hst.ret

end FrameInfo

/-- **A call that returns, with frames.** A caller's thread whose block ends in a call of `g` with
continuation block `k` and frame guard the return address `ret`, at its frame `bf` (after the push
of `ret`, which the slot at the new RSP holds), calls `g`'s contract with its frame `mg` and core
`coreG` at the activation `Activation.ofCall`; for each return (`FrameInfo.Returned`), with the
caller's frame `bfK` at the continuation (`Returned.resume`), the continuation leads to a thread
with `Q`: then the caller reaches one. The literals' side conditions are `CallEntryOk` and
`CallResumeOk`. -/
theorem Satisfies.callFramed {img : Image Ram} {g : Sym} {mg : FrameInfo} {coreG : FnCore}
    (hg : Satisfies img g (mg.withFrame img.code coreG)) {t : Thread Ram} {F : Func Ram}
    (hF : img.func t.fn = some F) {sf : CFG.StackFrame Value Target Target.sig Reg.count} {k : Nat}
    (hk : sf.target = .local k) {args : CFG.Values Value Reg.count} {m : Ram}
    (hfin : t.cursor.finish (dialect img.code) = .call ⟨.fn g, args, m⟩ sf)
    {mf : FrameInfo} {bf bfK : BlockFrame} {fr : Activation} {ret : BitVec 64} {set : List Nat}
    (hguard : sf.guard = some ⟨64, ret⟩)
    (hat : Refine.Atom.All img.code args m (mf.frameAtoms bf fr))
    (hret : memLoad m (fr.below bf.depth) 64 = ret) (hretLow : ret.toNat < 2 ^ 32)
    (hwidth : RegsWide set args) (hentry : mf.CallEntryOk mg bf set)
    (hresume : mf.CallResumeOk mg bf bfK) {cg : coreG.Ctx}
    (hpre : coreG.pre cg (fr.ofCall (fr.below bf.depth) ret args m) args m)
    (hfp : RegionsApart (coreG.footprint cg (fr.ofCall (fr.below bf.depth) ret args m))
      (bf.slotRegions fr))
    {Q : Thread Ram → Prop}
    (hrest : ∀ o, mg.Returned img.code coreG (fr.ofCall (fr.below bf.depth) ret args m) cg o →
      Refine.Atom.All img.code o.values o.store (mf.frameAtoms bfK fr) →
      ∃ t', Thread.enter img t.fn k o.values o.store t.stack = some t' ∧ Q t') :
    ∃ t', Thread.Reaches img t t' ∧ Q t' := by
  refine hg.call_cont (c := (fr.ofCall (fr.below bf.depth) ret args m, cg)) hF hk hfin
    ⟨rfl, FrameInfo.entryAtoms_ofCall hat hret hretLow hwidth hentry, hpre⟩ fun o hr => ?_
  refine ⟨?_, hrest o hr (hr.resume hat hfp hresume)⟩
  rw [hr.tag]
  exact Frame.accepts_self _ _ hguard

/-! ## A tail call -/

namespace FrameInfo

/-- The side conditions of the callee's entry at a jump (`entryAtoms_tail`) on the literals of the
caller's frame `mf`, its frame `bf` at the jump's block, the callee's `mg` and the argument
registers `set` the jump sets: `bf` at depth 0 with each register `Activation.tailKept` names but
RSP and DF holding its own entry value, the callee's window inside the caller's. -/
abbrev TailEntryOk (mf mg : FrameInfo) (bf : BlockFrame) (set : List Nat) : Prop :=
  bf.depth = 0 ∧ mg.window ≤ mf.window ∧ (∀ r ∈ set, r ∈ Activation.argumentNumbers) ∧
    ∀ r ∈ Activation.tailRegs set, ∃ x ∈ bf.regs, x.1.val = r ∧ x.2 = r

/-- The side conditions of the caller's return through a tail call (`Returned.ofTail`) on the
literals of the caller's frame `mf` and the callee's `mg`: the callee keeps what the caller does,
and no argument register (which `Activation.tail` may change). -/
abbrev TailReturnOk (mf mg : FrameInfo) : Prop :=
  (∀ r ∈ mf.preserved, r ∈ mg.preserved) ∧ (∀ r ∈ mf.fpPreserved, r ∈ mg.fpPreserved) ∧
    ∀ r ∈ mg.preserved ++ mg.fpPreserved, r.val ∉ Activation.argumentNumbers

/-- `TailReturnOk` is decided one bounded quantifier at a time: on Lean 4.36 one search for the
whole conjunction exceeds `synthInstance.maxSize`. -/
instance (mf mg : FrameInfo) : Decidable (TailReturnOk mf mg) :=
  have : Decidable (∀ r ∈ mf.preserved, r ∈ mg.preserved) := inferInstance
  have : Decidable (∀ r ∈ mf.fpPreserved, r ∈ mg.fpPreserved) := inferInstance
  have : Decidable (∀ r ∈ mg.preserved ++ mg.fpPreserved, r.val ∉ Activation.argumentNumbers) :=
    inferInstance
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

variable {code : CodeMap} {mf mg : FrameInfo} {bf : BlockFrame} {fr : Activation}
  {args₀ argsB args : CFG.Values Value Reg.count} {mB m : Ram}
  {foot : List Prelude.MemoryRegion} {set : List Nat}

/-- The stack atoms at an activation's entry hold after a write frame that misses its return
slot, for a callee whose window lies inside the caller's. -/
theorem StackOk.of_frame (hst : mf.StackOk code fr.original fr)
    (hw : RamWriteFrame fr.original m (fr.region :: foot)) (hslot : Outside foot fr.rsp 8)
    (hW : mg.window ≤ mf.window) : mg.StackOk code m fr := by
  have hroom := hst.room
  have hlow := hst.slot.low
  have hout : Outside (fr.region :: foot) fr.rsp 8 :=
    ⟨hslot.1, List.forall_mem_cons.2 ⟨Or.inr (by simp only [Activation.region]; omega), hslot.2⟩⟩
  refine ⟨hst.slot.of_frame hw, (hw.memLoad_eq hout).trans hst.ret, hst.retLow, fun hpos => ?_,
    by omega, hst.align⟩
  have hWa : (fr.rsp - BitVec.ofNat 64 mf.window).toNat = fr.rsp.toNat - mf.window :=
    toNat_sub_ofNat' _ (by omega)
  have hWg : (fr.rsp - BitVec.ofNat 64 mg.window).toNat = fr.rsp.toNat - mg.window :=
    toNat_sub_ofNat' _ (by omega)
  exact ((hst.window (by omega)).of_frame hw).sub (by rw [hWa, hWg]; omega)
    (by rw [hWa, hWg]; omega)

/-- The stack atoms of an activation are those of its callee's at a jump (`Activation.tail`), whose
RSP, return address and `low` are the activation's. -/
theorem StackOk.tail {m' : Ram} (h : mg.StackOk code m fr) :
    mg.StackOk code m (fr.tail set args m') :=
  ⟨h.slot, h.ret, h.retLow, h.window, h.room, h.align⟩

/-- **The callee's entry at a tail call.** The caller's entry atoms (`hcalled`: its stack), a
write frame of the memory since (its stack region and `foot`, apart from its return slot), its
frame `bf` at the jump's block (registers `argsB`), the jump's registers `args` keeping
`Activation.tailKept set` of them and the registers `set` of 64 bits give the callee's entry atoms
at its activation `Activation.tail`. -/
theorem entryAtoms_tail (hcalled : Refine.Atom.All code args₀ fr.original (mf.entryAtoms fr))
    (hw : RamWriteFrame fr.original m (fr.region :: foot)) (hslot : Outside foot fr.rsp 8)
    (hjump : Refine.Atom.All code argsB mB (mf.frameAtoms bf fr))
    (hkeep : RegsAgree (Activation.tailKept set) argsB args) (hwidth : RegsWide set args)
    (hlit : mf.TailEntryOk mg bf set) :
    Refine.Atom.All code args m (mg.entryAtoms (fr.tail set args m)) := by
  obtain ⟨hdep, hW, hset, hregs⟩ := hlit
  have hj := frameAtoms_iff.1 hjump
  have hkept : ∀ r, r ∈ Activation.tailKept set → ∀ hr : r < Reg.count, args[r] = argsB[r] :=
    fun r h hr => hkeep.get h hr
  refine frameAtoms_iff.2 ⟨?_, ?_, ?_, (fun _ h => by cases h),
    ((frameAtoms_iff.1 hcalled).stack.of_frame hw hslot hW).tail⟩
  · rw [hkept 4 List.mem_cons_self (by decide), show argsB[4] = _ from hj.rsp, hdep]
    rfl
  · rw [hkept 22 (List.mem_cons_of_mem _ List.mem_cons_self) (by decide)]
    exact hj.df
  · rintro ⟨⟨r, hr⟩, e⟩ hx
    obtain ⟨hre, hc⟩ := entryRegs_spec _ hx
    dsimp only at hre hc
    subst hre
    show args[r] = _
    by_cases hs : r ∈ Activation.argumentNumbers ∧ set.contains r = true
    · rw [Activation.entryValue_of_not_fp _
          (Activation.not_fp_of_gpr (List.mem_append_right _ hs.1)),
        Activation.tail_entryReg_set hs.1 hs.2 hr]
      exact hwidth.get (List.contains_iff_mem.1 hs.2) hr
    · have hns : r ∈ Activation.argumentNumbers → set.contains r = false := fun ha => by
        simpa [ha] using hs
      have hk : r ∈ Activation.tailRegs set := by
        unfold Activation.tailRegs
        rcases hc with hc | hc
        · rcases List.mem_append.1 hc with hc | hc
          · exact List.mem_append_left _ (List.mem_append_left _ hc)
          · exact List.mem_append_right _ (List.mem_filter.2 ⟨hc, by rw [hns hc]; rfl⟩)
        · exact List.mem_append_left _ (List.mem_append_right _ hc)
      have hval : (fr.tail set args m).entryValue r = fr.entryValue r := by
        refine Activation.entryValue_congr (fr' := fr.tail set args m) (fr := fr) rfl rfl rfl ?_
        by_cases ha : r ∈ Activation.argumentNumbers
        · exact Activation.tail_entryReg_of_not_set (hns ha)
        · exact Activation.tail_entryReg_of_not_mem ha
      rw [hkept r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk)) hr, hj.reg (hregs r hk) hr,
        hval]

/-- **The caller's return through a tail call.** The callee's return (of its activation
`Activation.tail`), after a write frame of the caller's memory since its entry (its stack region and
its core's footprint), with the callee's footprint inside the caller's and its core's `post`
giving the caller's, is the caller's return (`FrameInfo.Returned`). -/
theorem Returned.ofTail {coreF coreG : FnCore} {cf : coreF.Ctx} {cg : coreG.Ctx}
    {o : CFG.Output Value Ram Reg.count}
    (h : mg.Returned code coreG (fr.tail set args m) cg o) (hlit : mf.TailReturnOk mg)
    (hw : RamWriteFrame fr.original m (fr.region :: coreF.footprint cf fr))
    (hfoot : RegionsWithin (coreG.footprint cg (fr.tail set args m)) (coreF.footprint cf fr))
    (hpost : coreG.post cg (fr.tail set args m) o → coreF.post cf fr o) :
    mf.Returned code coreF fr cf o := by
  obtain ⟨hpres, hfpres, hargs⟩ := hlit
  obtain ⟨h4, h22, hp, hf⟩ := doneAtoms_iff.1 h.frame
  have hreg : ∀ r : Fin Reg.count, r ∈ mg.preserved ++ mg.fpPreserved →
      (fr.tail set args m).entryReg r = fr.entryReg r := fun r hr =>
    Activation.tail_entryReg_of_not_mem (hargs r hr)
  refine ⟨h.tag, doneAtoms_iff.2 ⟨h4, h22, fun r hr => ?_, fun r hr => ?_⟩,
    hw.trans h.written (regionsWithin_cons hfoot), hpost h.core⟩
  · rw [hp r (hpres r hr), hreg r (List.mem_append_left _ (hpres r hr))]
  · rw [hf r (hfpres r hr), Activation.entryValue_congr (fr' := fr.tail set args m) (fr := fr) rfl
      rfl rfl (hreg r (List.mem_append_right _ (hfpres r hr)))]

end FrameInfo

/-- **A tail call, with frames.** A thread with no frame (of a function with frame `mf`, entered
with `args₀` at activation `fr`) whose block ends in a jump to `g` with registers `args` and memory
`m`, at its frame `bf` at the jump's block (`argsB`), the memory since the entry written only in
the stack region and `coreF`'s footprint (apart from the return slot), calls `g`'s contract with
its frame `mg` and core `coreG` at the activation `Activation.tail`; the thread returns, as the
caller's contract (`FrameInfo.Returned`), when `coreG`'s footprint lies inside `coreF`'s and its
`post` gives `coreF`'s. The literals' side conditions are `TailEntryOk` and `TailReturnOk`. -/
theorem Satisfies.tailFramed {img : Image Ram} {g : Sym} {mg : FrameInfo} {coreG : FnCore}
    (hg : Satisfies img g (mg.withFrame img.code coreG)) {t : Thread Ram} {F : Func Ram}
    (hF : img.func t.fn = some F) {args : CFG.Values Value Reg.count} {m : Ram}
    (hfin : t.cursor.finish (dialect img.code) = .jump ⟨.fn g, args, m⟩) (hs : t.stack = [])
    {mf : FrameInfo} {coreF : FnCore} {fr : Activation} {cf : coreF.Ctx}
    {args₀ argsB : CFG.Values Value Reg.count} {mB : Ram} {bf : BlockFrame} {set : List Nat}
    (hcalled : Refine.Atom.All img.code args₀ fr.original (mf.entryAtoms fr))
    (hw : RamWriteFrame fr.original m (fr.region :: coreF.footprint cf fr))
    (hslot : Outside (coreF.footprint cf fr) fr.rsp 8)
    (hjump : Refine.Atom.All img.code argsB mB (mf.frameAtoms bf fr))
    (hkeep : RegsAgree (Activation.tailKept set) argsB args) (hwidth : RegsWide set args)
    (hentry : mf.TailEntryOk mg bf set) (hret : mf.TailReturnOk mg) {cg : coreG.Ctx}
    (hpre : coreG.pre cg (fr.tail set args m) args m)
    (hfoot : RegionsWithin (coreG.footprint cg (fr.tail set args m)) (coreF.footprint cf fr))
    (hpost : ∀ o, coreG.post cg (fr.tail set args m) o → coreF.post cf fr o) :
    ∃ o, Thread.Exec img t o ∧ mf.Returned img.code coreF fr cf o := by
  obtain ⟨o, hr, hexec⟩ := hg.tail_exec (c := (fr.tail set args m, cg)) hF hfin
    ⟨rfl, FrameInfo.entryAtoms_tail hcalled hw hslot hjump hkeep hwidth hentry, hpre⟩ hs
  exact ⟨o, hexec, hr.ofTail hret hw hfoot (hpost o)⟩

/-- **A stub that sets registers and jumps.** Function `f` of the image, whose entry block `body`
jumps to `g` by name with registers `next args` (its step equation `heval`) and the memory
unchanged, satisfies the contract with frame `mf` and core `coreF` from `g`'s with frame `mg` and
core `coreG`: `next args` keeps `args`' registers `Activation.tailKept set` and sets the argument
registers `set` to 64-bit values (`hnext`, by `rfl` on the step equation), and at each entry the
callee's core holds at the activation `Activation.tail` with a footprint inside the caller's and a
`post` giving the caller's (`hcore`). The literals' side conditions (`hlit`) are decided. -/
theorem Satisfies.of_tail_stub {img : Image Ram} {f g : Sym} {F : Func Ram} {body : Body Ram}
    {mf mg : FrameInfo} {coreF coreG : FnCore}
    (hg : Satisfies img g (mg.withFrame img.code coreG))
    (hF : img.func f = some F) (hb : F.blocks F.entry = some body)
    {next : CFG.Values Value Reg.count → CFG.Values Value Reg.count}
    (heval : ∀ args mem, body.eval (dialect img.code) args mem = .jump ⟨.fn g, next args, mem⟩)
    (set : List Nat)
    (hnext : ∀ args,
      RegsAgree (Activation.tailKept set) args (next args) ∧ RegsWide set (next args))
    (hlit : mf.TailEntryOk mg FrameInfo.entryFrame set ∧ mf.TailReturnOk mg)
    (hcore : ∀ fr c args, coreF.pre c fr args fr.original →
      ∃ cg, coreG.pre cg (fr.tail set (next args) fr.original) (next args) fr.original ∧
        RegionsWithin (coreG.footprint cg (fr.tail set (next args) fr.original))
          (coreF.footprint c fr) ∧
        ∀ o, coreG.post cg (fr.tail set (next args) fr.original) o → coreF.post c fr o) :
    Satisfies img f (mf.withFrame img.code coreF) := by
  rintro ⟨fr, c⟩ args mem ⟨horig, hat, hpre⟩
  subst horig
  obtain ⟨cg, hpreG, hfoot, hpost⟩ := hcore fr c args hpre
  obtain ⟨hkeep, hwide⟩ := hnext args
  have hlow := (FrameInfo.frameAtoms_iff.1 hat).stack.slot.low
  obtain ⟨o, hr, hexec⟩ := hg.tail_exec (t := ⟨f, F.entry, 0, ⟨args, body, fr.original⟩, []⟩)
    (c := (fr.tail set (next args) fr.original, cg)) hF (heval args fr.original)
    ⟨rfl, FrameInfo.entryAtoms_tail (foot := []) hat (Refine.RamWriteFrame.refl _ _)
      ⟨by omega, fun _ h => nomatch h⟩ hat hkeep hwide hlit.1, hpreG⟩ rfl
  exact ⟨_, o, (Thread.enterFn_of_func hF args _ []).trans (Thread.enter_of_blocks hF hb args _ []),
    hexec, hr.ofTail hlit.2 (Refine.RamWriteFrame.refl _ _) hfoot (hpost o)⟩

/-! ## Flat contracts -/

/-- A flat contract (of the whole register file and memory, without a frame) of the shape
`memcpy`'s and `memset`'s share (`UserProofs/`): its context the registers and the memory at the
entry; its `pre` DF clear, `P`, and the return slot at RSP readable and holding an address below
4 GiB; its `post` `Q`, RSP past the return slot, the registers `kept` (by number) as at the entry,
and the return tagged with the slot's address. -/
def FnSpec.flat (P : CFG.Values Value Reg.count → Ram → Prop) (kept : List Nat)
    (Q : CFG.Values Value Reg.count → Ram → CFG.Output Value Ram Reg.count → Prop) :
    FnSpec Ram where
  Ctx := CFG.Values Value Reg.count × Ram
  pre c args mem := args = c.1 ∧ mem = c.2 ∧ args[22].get 1 = 0 ∧ P args mem ∧
    LoadOk mem (args[4].get 64) 8 ∧ (memLoad mem (args[4].get 64) 64).toNat < 2 ^ 32
  post c o := Q c.1 c.2 o ∧ o.values[4] = ⟨64, c.1[4].get 64 + 8⟩ ∧
    (∀ i ∈ kept, o.values[i]? = c.1[i]?) ∧ o.tag = some ⟨64, memLoad c.2 (c.1[4].get 64) 64⟩

/-- The side condition of `withFrame_of_flat` on the literals of the frame `m` and the registers
`kept` (by number) a flat contract keeps: DF and each register `m` preserves among them, each a
callee-saved or argument register (`preserved`) or a floating-point one (`fpPreserved`). -/
abbrev FrameInfo.FlatOk (m : FrameInfo) (kept : List Nat) : Prop :=
  22 ∈ kept ∧
    (∀ r ∈ m.preserved,
      r.val ∈ kept ∧ r.val ∈ Activation.calleeSavedNumbers ++ Activation.argumentNumbers) ∧
    ∀ r ∈ m.fpPreserved, r.val ∈ kept ∧ r.val ∈ Activation.fpNumbers

/-- `FrameInfo.FlatOk` is decided (`withFrame_of_flat`'s `by decide`) one bounded quantifier at a
time: on Lean 4.36 one search for the whole conjunction exceeds `synthInstance.maxSize`. -/
instance (m : FrameInfo) (kept : List Nat) : Decidable (m.FlatOk kept) :=
  have : Decidable (∀ r ∈ m.preserved,
      r.val ∈ kept ∧ r.val ∈ Activation.calleeSavedNumbers ++ Activation.argumentNumbers) :=
    inferInstance
  have : Decidable (∀ r ∈ m.fpPreserved, r.val ∈ kept ∧ r.val ∈ Activation.fpNumbers) :=
    inferInstance
  inferInstanceAs (Decidable (22 ∈ kept ∧ _ ∧ _))

/-- **A contract with a frame from a flat one** (`FnSpec.flat`). Function `g` satisfies the flat
contract of `P`, `kept` and `Q`; then it satisfies the contract with frame `m` and core `core`, when
`m`'s preserved registers are among `kept` (`FrameInfo.FlatOk`, decided), and at each entry (the
registers of `Activation.entryNumbers` holding their entry values, `hget`) `core`'s `pre` gives `P`
(`hpre`) and `Q` of a return gives a write frame of the core's footprint and its `post` (`hpost`).
The frame's facts (DF, the return slot, RSP, the kept registers, the tag) are this lemma's. -/
theorem Satisfies.withFrame_of_flat {img : Image Ram} {g : Sym}
    {P : CFG.Values Value Reg.count → Ram → Prop} {kept : List Nat}
    {Q : CFG.Values Value Reg.count → Ram → CFG.Output Value Ram Reg.count → Prop}
    (hS : Satisfies img g (FnSpec.flat P kept Q)) {m : FrameInfo} {core : FnCore}
    (hkept : m.FlatOk kept)
    (hpre : ∀ fr c args,
      (∀ r ∈ Activation.entryNumbers, ∀ hr : r < Reg.count, (args[r]'hr).get 64 = fr.entryReg r) →
      core.pre c fr args fr.original → P args fr.original)
    (hpost : ∀ fr c args,
      (∀ r ∈ Activation.entryNumbers, ∀ hr : r < Reg.count, (args[r]'hr).get 64 = fr.entryReg r) →
      core.pre c fr args fr.original → ∀ o, Q args fr.original o →
      RamWriteFrame fr.original o.store (core.footprint c fr) ∧ core.post c fr o) :
    Satisfies img g (m.withFrame img.code core) := by
  obtain ⟨h22, hpres, hfpres⟩ := hkept
  rintro ⟨fr, c⟩ args mem ⟨horig, hat, hcore⟩
  subst horig
  have h := FrameInfo.frameAtoms_iff.1 hat
  have hget := h.entry_get
  have h4 : args[4].get 64 = fr.rsp := hget 4 (by decide) (by decide)
  have hst := h.stack
  obtain ⟨t, o, hent, hexec, hQ, ho4, hkeep, htag⟩ := hS (args, fr.original) args fr.original
    ⟨rfl, rfl, by rw [show args[22] = _ from h.df]; rfl, hpre fr c args hget hcore,
      by rw [h4]; exact ⟨hst.slot.low, hst.slot.present⟩, by rw [h4, hst.ret]; exact hst.retLow⟩
  obtain ⟨hframe, hcpost⟩ := hpost fr c args hget hcore o hQ
  have hk : ∀ r, r ∈ kept → ∀ hr : r < Reg.count, o.values[r] = args[r] := fun r hr hlt =>
    get_of_getElem? hlt (hkeep r hr)
  refine ⟨t, o, hent, hexec, by rw [htag, h4, hst.ret], FrameInfo.doneAtoms_iff.2
    ⟨by rw [ho4, h4], ?_, fun r hr => ?_, fun r hr => ?_⟩,
    ramWriteFrame_mono hframe fun x hx => ⟨x, List.mem_cons_of_mem _ hx, Nat.le_refl _,
      Nat.le_refl _⟩, hcpost⟩
  · rw [hk 22 h22 (by decide)]
    exact h.df
  · obtain ⟨hk', hg⟩ := hpres r hr
    exact (hk r hk' r.isLt).trans
      ((h.reg (FrameInfo.entryRegs_mem r (List.mem_append_left _ hg)) r.isLt).trans
        (Activation.entryValue_of_not_fp _ (Activation.not_fp_of_gpr hg)))
  · obtain ⟨hk', hf⟩ := hfpres r hr
    exact (hk r hk' r.isLt).trans
      (h.reg (FrameInfo.entryRegs_mem r (List.mem_append_right _ hf)) r.isLt)

end X86Proofs.VM
