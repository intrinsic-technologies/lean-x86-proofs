import X86Proofs.VM.Simulation
import X86Proofs.VM.Contract
import X86Proofs.Refine.Lemma.Atom
import X86Proofs.Refine.Lemma.Region
import X86Proofs.Program.CallingConvention
import X86Proofs.Step.FixedPartFacts

/-!
# Function frames, and contracts on the bare machine

Every contract of a System V function restates the same facts:
where RSP is relative to the entry RSP `rsp₀`, where each callee-saved
register's entry value is, the return address at `rsp₀`, DF clear, MXCSR and the x87 tag and
control words as at entry, the stack the function may write. They follow from the code (a
per-function frame analysis) and the ABI, so a lifted program gives them per function
(in `M.Frames`), and a contract states only what the code computes (a `FnCore`).

- `FrameInfo`: what the analyses find about a function: its frame size, its stack bound (`none`
  for recursion or a callee's unknown bound), its save slots, preserved and clobbered registers,
  the floating-point control registers it keeps (`fpPreserved`). It has no address: the entry is
  the placement's base, and calls resolve through the image, so it states no entry and no call
  slot.
- `Activation`: one activation of a function: the memory at entry, `rsp₀`, the return address,
  `low` (the lowest address it and its callees may write: its stack region `Activation.region` is
  `[low, rsp₀)`, and a callee inherits its caller's `low`), the entry values of the callee-saved
  and argument registers, of MXCSR, of the x87 tag and control words and of FS. The return address
  is a value: the guard of the VM frame the caller pushed (`Frame.call f k (some ⟨64, ret⟩)`),
  which a return's tag must be.
- `BlockFrame`: where the entry values are at the start of one block (`depth`, `regs`, `slots`);
  `FrameInfo.frameAtoms m bf fr` its atoms (`Refine.Atom`, `Refine/Atom.lean`) in terms of an
  activation `fr`, `FrameInfo.atomsAt` the same for a block the analysis may not reach. A lifted
  program gives per function `frameAt b fr` as literal lists, one per block (a balanced table,
  `VM/Table.lean`, `frameTable fr`), and `doneAt fr`, equal to `atomsAt (blockFrame b) fr` and
  `doneAtoms fr` by `rfl` (`frameAt_canonical`, `Table.getD_map`; `doneAt_canonical`).
- **Contracts with a frame.** `FrameInfo.withFrame m code core : FnSpec Ram` (on the image's code
  `code`): its context an activation and the core's; its `pre` the memory at entry the
  activation's, the entry atoms (`FrameInfo.entryAtoms`) and the core's `pre`
  (`FrameInfo.Called`); its `post` the return to the activation's return address, the return atoms
  (`FrameInfo.doneAtoms`), the memory as at entry outside the stack region and the core's
  footprint, and the core's `post` (`FrameInfo.Returned`).
- **On the machine.** `FrameInfo.Pre m code fr s`: the ABI half of a call at machine state `s`
  (the registers and the memory `fr`'s, the return address at `rsp₀`, below 4 GiB and outside the
  code, the return slot readable, the window writable with room above `low`, RSP aligned, DF
  clear, MXCSR, the x87 tag and control words and FS `fr`'s).
  `FrameInfo.Post m fr footprint t`: RIP the return address, RSP past it, the preserved registers,
  DF clear, all of MXCSR, the x87 tag and control words and FS as at entry, memory as at entry
  outside the stack region and `footprint`. `Satisfies.routine`: a contract with a frame of a
  function `f` of an image certified at the bare machine (`Image.Instrs bareMachine img`), and a
  machine state at `f`'s entry address with `Pre` and the core's `pre`, give lean-x86's routine
  statement (`RoutineResult`: a unique return, a supported final state, memory outside `regions`
  unchanged, DF clear) with System V's callee return to the activation's return address
  (`Prelude.Execution.CallingConvention.SysVCalleeReturn`, `FrameInfo.Post.sysVCalleeReturn`),
  `Post`, and the core's `post` of the VM's output related to the final state (`ThreadRetRel`).
  Its machine run is the bare machine's simulation of the VM (`Image.blockSimulationFixed`), which
  keeps `fixedPart` (FS and the controls): no lifted instruction writes it. `Satisfies.routine_exit`
  adds the fixed part and states the conclusion in the order and the terms of a routine statement's
  exit clause (`MachineRamUnitStrideDecodable` at the final state, by
  `MachineRamUnitStrideDecodable.of_fixedPart`, `Step/FixedPartFacts.lean`; the callee-saved
  registers, all of MXCSR, the x87 control word). `FrameInfo.Pre.of_sysV` gives `Pre` of
  the activation `Activation.ofEntry s stackBytes ret` from lean-x86's predicates
  (`Prelude.Stack.Valid`, `MemoryRegion.Avoids`, the return slot's word). Without a frame,
  `Satisfies.machine` is a contract's run on the machine to a state related to the VM's output
  (`ThreadRetRel`), at any return boundary outside the code.

Atoms are over the bare machine's memory (`Ram`), so a contract with a frame is one of the bare
machine's VM; a process's would need atoms over its kernel data.
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift
open Prelude.Execution.CallingConvention (mxcsrControlBits SysVCalleeReturn)

/-! ## Frames -/

/-- A process frame records where MXCSR bits 6–15 equal their activation's entry value.
SIMD exception status flags may accumulate independently in bits 0–5. -/
structure MxcsrControlFrame where
  blocks : List Nat := []
  returns : Bool := false

/-- The MXCSR clause of a process frame at block `b`. -/
def MxcsrControlFrame.AtBlock (f : MxcsrControlFrame) (b : Nat) (entry current : BitVec 32) : Prop :=
  b ∈ f.blocks → mxcsrControlBits current = mxcsrControlBits entry

/-- The MXCSR clause of a process frame at return. -/
def MxcsrControlFrame.AtReturn (f : MxcsrControlFrame) (entry current : BitVec 32) : Prop :=
  f.returns = true → mxcsrControlBits current = mxcsrControlBits entry


/-- What a frame analysis finds about a function, with no address: its frame size
(the largest depth below `rsp₀`), its stack bound (the frame or, over its calls, the depth there
plus 8 plus the callee's bound; `none` when a callee's is unknown or it is recursive), the slots
`(r, k)` where it saves callee-saved register `r` at `rsp₀ - k`, the callee-saved registers it
restores, which of MXCSR (39), the x87 tag word (50) and the x87 control word (51) hold their entry
values at every return, and the registers it may change. -/
structure FrameInfo where
  frameBytes : Nat
  stackBytes : Option Nat
  slots : List (Fin Reg.count × Nat)
  preserved : List (Fin Reg.count)
  fpPreserved : List (Fin Reg.count)
  clobbers : List (Fin Reg.count)
  mxcsrControls : MxcsrControlFrame := {}

/-- One activation of a function: the memory at its entry, the entry RSP `rsp₀`, the return
address at `rsp₀` (the guard of the VM frame its caller pushed), the lowest address it and its
callees may write, and the entry values of the callee-saved registers RBX, RBP, R12–R15, of the
argument registers RDI, RSI, RDX, RCX, R8, R9, of MXCSR, of the x87 tag and control words and of
FS. -/
structure Activation where
  original : Ram
  rsp : BitVec 64
  ret : BitVec 64
  low : BitVec 64
  rbx : BitVec 64
  rbp : BitVec 64
  r12 : BitVec 64
  r13 : BitVec 64
  r14 : BitVec 64
  r15 : BitVec 64
  rdi : BitVec 64
  rsi : BitVec 64
  rdx : BitVec 64
  rcx : BitVec 64
  r8 : BitVec 64
  r9 : BitVec 64
  mxcsr : BitVec 32
  ftw : BitVec 16
  fcw : BitVec 16
  fs : X86.Helpers.Segment

namespace Activation

/-- The entry value of register `r` (by number; RSP is `rsp₀`; 0 for a register not tracked). -/
def entryReg (fr : Activation) : Nat → BitVec 64
  | 1 => fr.rcx
  | 2 => fr.rdx
  | 3 => fr.rbx
  | 4 => fr.rsp
  | 5 => fr.rbp
  | 6 => fr.rsi
  | 7 => fr.rdi
  | 8 => fr.r8
  | 9 => fr.r9
  | 12 => fr.r12
  | 13 => fr.r13
  | 14 => fr.r14
  | 15 => fr.r15
  | _ => 0

/-- The entry value of register `r` (`Lift.Reg` position) as a lifted value: MXCSR's (39), the x87
tag word's (50), the x87 control word's (51), else the general-purpose register's
(`entryReg`). -/
def entryValue (fr : Activation) : Nat → Value
  | 39 => ⟨32, fr.mxcsr⟩
  | 50 => ⟨16, fr.ftw⟩
  | 51 => ⟨16, fr.fcw⟩
  | r => ⟨64, fr.entryReg r⟩

/-- The stack an activation and its callees may write: from `low` to `rsp₀` (the return slot is
outside). -/
def region (fr : Activation) : Prelude.MemoryRegion :=
  ⟨fr.low.toNat, fr.rsp.toNat - fr.low.toNat⟩

/-- RSP `d` bytes below `rsp₀`. -/
def below (fr : Activation) (d : Nat) : BitVec 64 :=
  if d = 0 then fr.rsp else fr.rsp - BitVec.ofNat 64 d

/-- The registers whose entry values a frame holds, by number: RSP, the callee-saved and the
argument registers. -/
def entryNumbers : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15]

/-- System V's callee-saved general-purpose registers other than RSP, by number: RBX, RBP,
R12–R15. -/
def calleeSavedNumbers : List Nat := [3, 5, 12, 13, 14, 15]

/-- System V's integer argument registers, in order, by number: RDI, RSI, RDX, RCX, R8, R9. -/
def argumentNumbers : List Nat := [7, 6, 2, 1, 8, 9]

/-- A frame holds the entry value of every callee-saved register. -/
theorem calleeSavedNumbers_sub : ∀ r ∈ calleeSavedNumbers, r ∈ entryNumbers := by decide

end Activation

attribute [refine_layout] Activation.region

/-- Where the entry values are at the start of one block: RSP `depth` bytes below `rsp₀`, the
registers `(r, e)` holding the entry value of register `e` (`Activation.entryValue`), and the
slots `(k, e)` at `rsp₀ - k` holding it (a general-purpose register's). -/
structure BlockFrame where
  depth : Nat
  regs : List (Fin Reg.count × Nat)
  slots : List (Nat × Nat)

namespace FrameInfo

/-- The bytes below `rsp₀` its frame atoms state writable: the stack bound, or its own frame when
that is unknown. -/
def window (m : FrameInfo) : Nat := m.stackBytes.getD m.frameBytes

/-- The return slot and the return address in it (below 4 GiB, as `ret` asks), the window, its
room above `low`, RSP's alignment. -/
def stackAtoms (m : FrameInfo) (fr : Activation) : List Refine.Atom :=
  [.readable fr.rsp 8, .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ 32)] ++
  (if m.window = 0 then [.fact (fr.low.toNat ≤ fr.rsp.toNat)] else
    [.writable (fr.rsp - BitVec.ofNat 64 m.window) m.window,
      .fact (fr.low.toNat + m.window ≤ fr.rsp.toNat)]) ++
  [.fact (fr.rsp.toNat % 16 = 8)]

/-- The frame atoms at the start of a block with frame `bf`, in this order: RSP
(`.gpr 4 (fr.below depth)`), DF clear (`.reg 22 ⟨1, 0⟩`), each register holding an entry value by
register number (`.reg r (fr.entryValue e)`), each stack slot holding one by increasing address
(`.mem (fr.rsp - k) 64 (fr.entryReg e)`), then `stackAtoms`. -/
def frameAtoms (m : FrameInfo) (bf : BlockFrame) (fr : Activation) : List Refine.Atom :=
  .gpr 4 (fr.below bf.depth) :: .reg 22 ⟨1, 0⟩ ::
    (bf.regs.map fun x => .reg x.1 (fr.entryValue x.2)) ++
    (bf.slots.map fun x => .mem (fr.rsp - BitVec.ofNat 64 x.1) 64 (fr.entryReg x.2)) ++
    m.stackAtoms fr

/-- The frame atoms of a block the analysis reaches, none for another. -/
def atomsAt (m : FrameInfo) : Option BlockFrame → Activation → List Refine.Atom
  | some bf, fr => m.frameAtoms bf fr
  | none, _ => []

/-- The registers holding their own entry value at a function's entry, by register number: the
argument registers and the callee-saved ones, MXCSR, the x87 tag word and the x87 control word. -/
def entryRegs : List (Fin Reg.count × Nat) :=
  [(1, 1), (2, 2), (3, 3), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14),
    (15, 15), (39, 39), (50, 50), (51, 51)]

/-- The frame of a function's entry: depth 0, every register its own entry value. -/
def entryFrame : BlockFrame := ⟨0, entryRegs, []⟩

/-- The frame atoms at a function's entry. -/
def entryAtoms (m : FrameInfo) (fr : Activation) : List Refine.Atom := m.frameAtoms entryFrame fr

/-- The frame atoms at a function's return: RSP past the return address, DF clear, the preserved
registers and those of `fpPreserved` their entry values. -/
def doneAtoms (m : FrameInfo) (fr : Activation) : List Refine.Atom :=
  .gpr 4 (fr.rsp + 8) :: .reg 22 ⟨1, 0⟩ :: (m.preserved.map fun r => .gpr r (fr.entryReg r)) ++
    m.fpPreserved.map fun r => .reg r (fr.entryValue r)

end FrameInfo

/-! ## Contracts with a frame -/

/-- A contract without its frame: what the code computes. Given its own context and the
activation, what holds of the arguments and the memory at the entry besides the frame (`pre`), of
the output besides the frame (`post`), and where the activation writes besides its stack region
(`footprint`). -/
structure FnCore where
  Ctx : Type
  pre : Ctx → Activation → CFG.Values Value Reg.count → Ram → Prop
  post : Ctx → Activation → CFG.Output Value Ram Reg.count → Prop
  footprint : Ctx → Activation → List Prelude.MemoryRegion

/-- The entry of an activation `fr` of a function with frame `m`, on code `code`, with the core's
context `c`: the memory is the activation's, the frame's entry atoms hold of the arguments, and
the core's `pre`. -/
structure FrameInfo.Called (m : FrameInfo) (code : CodeMap) (core : FnCore) (fr : Activation)
    (c : core.Ctx) (args : CFG.Values Value Reg.count) (mem : Ram) : Prop where
  original : mem = fr.original
  frame : Refine.Atom.All code args mem (m.entryAtoms fr)
  core : core.pre c fr args mem

/-- The return of an activation `fr` of a function with frame `m`, on code `code`, with the
core's context `c`: to the activation's return address, the frame's return atoms holding of the
values, the memory as at entry outside the stack region and the core's footprint, and the core's
`post`. -/
structure FrameInfo.Returned (m : FrameInfo) (code : CodeMap) (core : FnCore) (fr : Activation)
    (c : core.Ctx) (o : CFG.Output Value Ram Reg.count) : Prop where
  tag : o.tag = some ⟨64, fr.ret⟩
  frame : Refine.Atom.All code o.values o.store (m.doneAtoms fr)
  written : Refine.RamWriteFrame fr.original o.store (fr.region :: core.footprint c fr)
  core : core.post c fr o

/-- The contract of a function with frame `m` and core `core`, on the image's code `code`: its
context an activation and the core's; its entry `FrameInfo.Called`, its return
`FrameInfo.Returned`. -/
def FrameInfo.withFrame (m : FrameInfo) (code : CodeMap) (core : FnCore) : FnSpec Ram where
  Ctx := Activation × core.Ctx
  pre c args mem := m.Called code core c.1 c.2 args mem
  post c o := m.Returned code core c.1 c.2 o

/-! ## On the machine -/

/-- The ABI half of a call of a function with frame `m` (on code `code`) at machine state `s`,
with activation `fr`: the registers and the memory `fr`'s, the return address at `rsp₀`, below
4 GiB and outside the code, the return slot readable, the window writable with `m.window` bytes of
room above `low`, RSP aligned, DF clear, MXCSR, the x87 tag and control words and FS `fr`'s
(nothing is assumed of them: `fr` records them). RIP is the caller's to state: the function's entry
address, its placement's. -/
structure FrameInfo.Pre (m : FrameInfo) (code : CodeMap) (fr : Activation) (s : RamState) :
    Prop where
  original : s.external = fr.original
  regs : ∀ r ∈ Activation.entryNumbers, (Reg.ofIndex r).read s = ⟨64, fr.entryReg r⟩
  ret : memLoad fr.original fr.rsp 64 = fr.ret
  retLow : fr.ret.toNat < 2 ^ 32
  retOutside : ∀ x ∈ code, x.1 ≠ fr.ret
  slot : Refine.Readable fr.original fr.rsp 8
  window : 0 < m.window →
    Refine.Writable code fr.original (fr.rsp - BitVec.ofNat 64 m.window) m.window
  room : fr.low.toNat + m.window ≤ fr.rsp.toNat
  align : fr.rsp.toNat % 16 = 8
  df : Prelude.RFLAGS.DirectionFlagClear s.RFLAGS
  mxcsr : (Reg.ofIndex 39).read s = ⟨32, fr.mxcsr⟩
  ftw : (Reg.ofIndex 50).read s = ⟨16, fr.ftw⟩
  fcw : (Reg.ofIndex 51).read s = ⟨16, fr.fcw⟩
  fs : s.FS = fr.fs

/-- A call of a function with frame `m` that wrote only its stack region and `footprint` has
returned at `t`: RIP the return address, RSP past it, each preserved register its entry value, DF
clear, the System V MXCSR control bits (the entire word when 39 belongs to `fpPreserved`),
the x87 tag and control words and FS as at entry, and the memory as at entry outside the stack
region and `footprint`. -/
structure FrameInfo.Post (m : FrameInfo) (fr : Activation)
    (footprint : List Prelude.MemoryRegion) (t : RamState) : Prop where
  rip : t.RIP = fr.ret
  rsp : (Reg.ofIndex 4).read t = ⟨64, fr.rsp + 8⟩
  preserved : ∀ r ∈ m.preserved, (Reg.ofIndex r).read t = ⟨64, fr.entryReg r⟩
  df : Prelude.RFLAGS.DirectionFlagClear t.RFLAGS
  mxcsrControl : mxcsrControlBits (((Reg.ofIndex 39).read t).get 32) = mxcsrControlBits fr.mxcsr
  mxcsrWhole : 39 ∈ m.fpPreserved → (Reg.ofIndex 39).read t = ⟨32, fr.mxcsr⟩
  ftw : (Reg.ofIndex 50).read t = ⟨16, fr.ftw⟩
  fcw : (Reg.ofIndex 51).read t = ⟨16, fr.fcw⟩
  fs : t.FS = fr.fs
  frame : Refine.RamWriteFrame fr.original t.external (fr.region :: footprint)

/-- The registers of a machine state as a thread's arguments, each its value in `s`. -/
def regsOf {σ : Type} [PhysicalMemory σ] (s : X86.State σ) : CFG.Values Value Reg.count :=
  Vector.ofFn fun i => (Reg.ofIndex i).read s

/-- A register of `regsOf s` is its value in `s`. -/
@[simp] theorem regsOf_get {σ : Type} [PhysicalMemory σ] (s : X86.State σ) (i : Nat)
    (hi : i < Reg.count) : (regsOf s)[i] = (Reg.ofIndex i).read s :=
  Vector.getElem_ofFn _

section Entry

variable {m : FrameInfo} {code : CodeMap} {fr : Activation} {s : RamState}

/-- RSP at a machine state with `Pre`: the entry RSP. -/
theorem FrameInfo.Pre.stackPtr_eq (h : m.Pre code fr s) : stackPtr s = fr.rsp :=
  Value.eq_bits (h.regs 4 (by decide))

/-- The return slot and address, the window and RSP's alignment at a machine state with `Pre`. -/
theorem FrameInfo.Pre.stackAtoms (h : m.Pre code fr s) (args : CFG.Values Value Reg.count) :
    Refine.Atom.All code args s.external (m.stackAtoms fr) := by
  unfold FrameInfo.stackAtoms
  rw [Refine.Atom.all_append, Refine.Atom.all_append, h.original]
  refine ⟨⟨⟨h.slot, h.ret, h.retLow, trivial⟩, ?_⟩, h.align, trivial⟩
  have hroom := h.room
  split
  · exact ⟨show fr.low.toNat ≤ fr.rsp.toNat by omega, trivial⟩
  · exact ⟨h.window (by omega), hroom, trivial⟩

/-- General-purpose register `r` of `Activation.entryNumbers` (RCX, RDX, RBX, RSP, RBP, RSI, RDI,
R8, R9, R12–R15) holds its entry value at a machine state with `Pre`, on its registers: a core's
entry atom such as `.gpr 7 fr.rdi` (`hpre.gpr 7`). -/
theorem FrameInfo.Pre.gpr (h : m.Pre code fr s) (r : Fin Reg.count)
    (hr : r.val ∈ Activation.entryNumbers := by decide) :
    (Refine.Atom.gpr r (fr.entryReg r)).Holds code (regsOf s) s.external :=
  (regsOf_get s r r.isLt).trans (h.regs r hr)

/-- The low `w` bits of such a register: a core's entry atom such as
`.low 6 32 (fr.rsi.setWidth 32)` (`hpre.low 6 32`). -/
theorem FrameInfo.Pre.low (h : m.Pre code fr s) (r : Fin Reg.count) (w : Nat)
    (hr : r.val ∈ Activation.entryNumbers := by decide) :
    (Refine.Atom.low r w ((fr.entryReg r).setWidth w)).Holds code (regsOf s) s.external :=
  congrArg (Value.get w) (h.gpr r hr)

/-- A function's entry frame atoms (`FrameInfo.entryAtoms`) at a machine state with `Pre`, on its
registers. -/
theorem FrameInfo.Pre.entryAtoms (h : m.Pre code fr s) :
    Refine.Atom.All code (regsOf s) s.external (m.entryAtoms fr) := by
  have hr : ∀ r ∈ Activation.entryNumbers, ∀ hr : r < Reg.count,
      (regsOf s)[r] = ⟨64, fr.entryReg r⟩ := fun r hm hr =>
    (regsOf_get s r hr).trans (h.regs r hm)
  unfold FrameInfo.entryAtoms FrameInfo.frameAtoms FrameInfo.entryFrame
  rw [Refine.Atom.all_append, Refine.Atom.all_append]
  refine ⟨⟨⟨hr 4 (by decide) (by decide),
    (regsOf_get s 22 (by decide)).trans (Reg.read_df_iff.2 h.df), ?_⟩, trivial⟩, h.stackAtoms _⟩
  simp only [FrameInfo.entryRegs, List.map_cons, List.map_nil, Refine.Atom.All,
    Refine.Atom.Holds]
  exact ⟨hr 1 (by decide) (by decide), hr 2 (by decide) (by decide),
    hr 3 (by decide) (by decide), hr 5 (by decide) (by decide), hr 6 (by decide) (by decide),
    hr 7 (by decide) (by decide), hr 8 (by decide) (by decide), hr 9 (by decide) (by decide),
    hr 12 (by decide) (by decide), hr 13 (by decide) (by decide),
    hr 14 (by decide) (by decide), hr 15 (by decide) (by decide),
    (regsOf_get s 39 (by decide)).trans h.mxcsr, (regsOf_get s 50 (by decide)).trans h.ftw,
    (regsOf_get s 51 (by decide)).trans h.fcw, trivial⟩

/-- The return slot readable at a machine state with `Pre`. -/
theorem FrameInfo.Pre.memReadable (h : m.Pre code fr s) : MemReadable s (stackPtr s) 8 := by
  rw [h.stackPtr_eq]
  have hslot := h.slot
  rw [← h.original] at hslot
  exact ⟨hslot.low, fun i hi => hslot.present i hi⟩

/-- The return boundary of a call with `Pre`: the return address and RSP past it. -/
theorem FrameInfo.Pre.returnBoundary (h : m.Pre code fr s) :
    (returnBoundary s).rip = fr.ret ∧ (returnBoundary s).rsp = fr.rsp + 8 := by
  refine ⟨?_, by simp only [X86Proofs.returnBoundary, h.stackPtr_eq]⟩
  show memLoad s.external (stackPtr s) 64 = fr.ret
  rw [h.stackPtr_eq, h.original, h.ret]

end Entry

/-- What a function's return atoms say of a machine state whose registers of `base` are the
return's values (`RegsAt`, as `ThreadRetRel` states them), when RSP, DF, MXCSR, the x87 tag and
control words and the preserved registers are among `base` and the function keeps the three
floating-point ones (`fpPreserved`). -/
theorem FrameInfo.doneAtoms_regsAt {code : CodeMap} {m : FrameInfo} {fr : Activation}
    {base : Nat} {values : CFG.Values Value Reg.count} {mem : Ram} {t : RamState}
    (hregs : RegsAt base values t) (h : Refine.Atom.All code values mem (m.doneAtoms fr))
    (hfp : m.fpPreserved = [39, 50, 51])
    (hlive : ∀ r ∈ [4, 22, 39, 50, 51] ++ m.preserved.map Fin.val, Live base r) :
    (Reg.ofIndex 4).read t = ⟨64, fr.rsp + 8⟩ ∧ Prelude.RFLAGS.DirectionFlagClear t.RFLAGS ∧
      (∀ r ∈ m.preserved, (Reg.ofIndex r).read t = ⟨64, fr.entryReg r⟩) ∧
      (Reg.ofIndex 39).read t = ⟨32, fr.mxcsr⟩ ∧ (Reg.ofIndex 50).read t = ⟨16, fr.ftw⟩ ∧
      (Reg.ofIndex 51).read t = ⟨16, fr.fcw⟩ := by
  obtain ⟨h4, h22, hrest⟩ := h
  obtain ⟨hp, hfpAtoms⟩ := (Refine.Atom.all_append _ _).1 hrest
  rw [hfp] at hfpAtoms
  obtain ⟨h39, h50, h51, -⟩ := hfpAtoms
  have hread : ∀ r : Fin Reg.count, r.val ∈ [4, 22, 39, 50, 51] ++ m.preserved.map Fin.val →
      values[r] = (Reg.ofIndex r).read t := fun r hr => by
    have hm := (Reg.slotMatches_of_lt r.isLt).mp (hregs r.val (Nat.lt_trans r.isLt (by decide)) (hlive r hr))
    have hsi : Reg.slotIndex r.val = r.val := by simp [Reg.slotIndex, r.isLt]
    simp only [hsi] at hm
    exact hm
  refine ⟨(hread 4 (List.mem_append_left _ (by decide))).symm.trans h4,
    Reg.read_df_iff.1 ((hread 22 (List.mem_append_left _ (by decide))).symm.trans h22),
    fun r hr => ?_, (hread 39 (List.mem_append_left _ (by decide))).symm.trans h39,
    (hread 50 (List.mem_append_left _ (by decide))).symm.trans h50,
    (hread 51 (List.mem_append_left _ (by decide))).symm.trans h51⟩
  have hall : ∀ rs : List (Fin Reg.count), (∀ r ∈ rs, r ∈ m.preserved) →
      Refine.Atom.All code values mem (rs.map fun r => .gpr r (fr.entryReg r)) →
      ∀ r ∈ rs, (Reg.ofIndex r).read t = ⟨64, fr.entryReg r⟩ := by
    intro rs
    induction rs with
    | nil => intro _ _ _ h; exact absurd h List.not_mem_nil
    | cons r rs ih =>
      intro hsub ha x hx
      obtain ⟨hx0, hrest⟩ := ha
      rcases List.mem_cons.1 hx with rfl | hx
      · exact (hread x (List.mem_append_right _ (List.mem_map_of_mem
          (hsub x List.mem_cons_self)))).symm.trans hx0
      · exact ih (fun y hy => hsub y (List.mem_cons_of_mem r hy)) hrest x hx
  exact hall m.preserved (fun _ h => h) hp r hr

/-- lean-x86's System V callee return (`Prelude.Execution.CallingConvention.SysVCalleeReturn`)
between a call's entry state `s` and its return state `t`, to the activation's return address
`fr.ret`, from the frame's contract at both, when the function preserves every callee-saved
general-purpose register: RIP at the return address, RBX, RBP and R12–R15, DF, MXCSR's control
bits, the x87 control word and FS from `Post` and `Pre`, RSP past the return address, and x87 mode
from the x87 tag word, which `Post` keeps as at entry. -/
theorem FrameInfo.Post.sysVCalleeReturn {m : FrameInfo} {code : CodeMap} {fr : Activation}
    {footprint : List Prelude.MemoryRegion} {s t : RamState} (hpost : m.Post fr footprint t)
    (hpre : m.Pre code fr s)
    (hpreserved : ∀ r : Fin Reg.count, r.val ∈ Activation.calleeSavedNumbers → r ∈ m.preserved) :
    SysVCalleeReturn s t fr.ret := by
  have gpr (r : Fin Reg.count) (hr : r.val ∈ Activation.calleeSavedNumbers) :
      (Reg.ofIndex r).read t = (Reg.ofIndex r).read s :=
    (hpost.preserved r (hpreserved r hr)).trans
      (hpre.regs r (Activation.calleeSavedNumbers_sub _ hr)).symm
  have hrsp : s.regValue .rsp = fr.rsp := Value.eq_bits (hpre.regs 4 (by decide))
  have hmxcsr : s.MXCSR = fr.mxcsr := Value.eq_bits hpre.mxcsr
  have hftw : s.FP87_Tag_Word = fr.ftw := Value.eq_bits hpre.ftw
  have hftw' : t.FP87_Tag_Word = fr.ftw := Value.eq_bits hpost.ftw
  exact {
    rip := hpost.rip
    rspPopped := (Value.eq_bits hpost.rsp).trans (by rw [hrsp])
    rbx := Value.eq_bits (gpr 3 (by decide))
    rbp := Value.eq_bits (gpr 5 (by decide))
    r12 := Value.eq_bits (gpr 12 (by decide))
    r13 := Value.eq_bits (gpr 13 (by decide))
    r14 := Value.eq_bits (gpr 14 (by decide))
    r15 := Value.eq_bits (gpr 15 (by decide))
    directionFlag := hpost.df
    mxcsrControl := hpost.mxcsrControl.trans (by rw [hmxcsr])
    x87Control := (Value.eq_bits hpost.fcw).trans (Value.eq_bits hpre.fcw).symm
    x87Mode := x87StackEmpty_of_ftw (hftw'.trans hftw.symm)
    fs := hpost.fs.trans hpre.fs.symm }

/-- The entry MXCSR at return for a frame preserving register 39. -/
theorem FrameInfo.Post.mxcsr {m : FrameInfo} {fr : Activation}
    {footprint : List Prelude.MemoryRegion} {t : RamState} (h : m.Post fr footprint t)
    (hwhole : 39 ∈ m.fpPreserved := by decide) : (Reg.ofIndex 39).read t = ⟨32, fr.mxcsr⟩ :=
  h.mxcsrWhole hwhole

/-- A frame that lists MXCSR among its preserved registers returns the entire entry word,
including the exception flags. -/
theorem FrameInfo.Post.mxcsr_eq {m : FrameInfo} {code : CodeMap} {fr : Activation}
    {footprint : List Prelude.MemoryRegion} {s t : RamState} (hpost : m.Post fr footprint t)
    (hpre : m.Pre code fr s) (hwhole : 39 ∈ m.fpPreserved := by decide) : t.MXCSR = s.MXCSR :=
  (Value.eq_bits (hpost.mxcsrWhole hwhole)).trans (Value.eq_bits hpre.mxcsr).symm

/-- The x87 control word at a return with `Post` from an entry with `Pre`: as at entry. -/
theorem FrameInfo.Post.fcw_eq {m : FrameInfo} {code : CodeMap} {fr : Activation}
    {footprint : List Prelude.MemoryRegion} {s t : RamState} (hpost : m.Post fr footprint t)
    (hpre : m.Pre code fr s) : t.FP87_Control = s.FP87_Control :=
  (Value.eq_bits hpost.fcw).trans (Value.eq_bits hpre.fcw).symm

/-- A `RamWriteFrame` of the machine's memory over `rs` is lean-x86's `MemoryWriteFrame` over
regions outside of which `rs` lies. -/
theorem memoryWriteFrame_of_ramWriteFrame {initial t : RamState}
    {rs : List Prelude.MemoryRegion} {n : Nat} {regions : Vector Prelude.MemoryRegion n}
    (h : Refine.RamWriteFrame initial.external t.external rs)
    (hregions : ∀ x, (∀ r ∈ regions, ¬ r.Contains x) → ∀ r ∈ rs, ¬ r.Contains x) :
    Prelude.MemoryWriteFrame initial t regions := by
  intro a ha
  refine h.outside a ⟨by omega, fun r hr => ?_⟩
  have hc := hregions a.toNat ha r hr
  simp only [Refine.contains_iff, not_and, Nat.not_lt] at hc
  omega

/-- A machine that runs from `initial`, returning either way (`machineAnyReturn`), to a state at
the boundary of the call at `initial` that has the routine invariant: the routine's result. -/
theorem routineResult_of_anyReturn [bindings : Bindings] {initial t : RamState} {n : Nat}
    {regions : Vector Prelude.MemoryRegion n} {boundary : ReturnBoundary}
    (hb : Prelude.nearReturn64Boundary initial = .ok boundary)
    (he : (machineAnyReturn boundary).Exec initial t) (hat : AtBoundary boundary t)
    (hinv : MachineInvariant initial regions t) {post : RamState → Prop} (hpost : post t) :
    RoutineResult bindings initial regions post := by
  obtain ⟨u, hu, k, hret⟩ := Semantics.exec_iff.mp he
  have he' : (machine boundary).Exec initial t :=
    Semantics.Reaches.exec (L := machine boundary) hu
      (.ret ⟨k, hret.resolve_left fun h => h.2 hat⟩)
  obtain ⟨k', hk'⟩ := machine_exec_iff.mp he'
  obtain ⟨fuel, hunique⟩ := Returns.unique_of_boundary hb hk'
  exact ⟨fuel, t, hunique, hinv.supported, hinv.written, hinv.direction, hpost⟩

theorem regsAt_regsOf (m : Nat) (s : RamState) : RegsAt m (regsOf s) s := by
  intro i hi _
  by_cases hilt : i < Reg.count
  · rw [Reg.slotMatches_of_lt hilt]
    have hsi : Reg.slotIndex i = i := by simp [Reg.slotIndex, hilt]
    simpa only [hsi] using regsOf_get s i hilt
  · have hrc : Reg.count = 55 := rfl
    have hg : i - Reg.count < 16 := by omega
    have hg_lt : i - Reg.count < Reg.count := by omega
    have hsi : Reg.slotIndex i = i - Reg.count := by simp [Reg.slotIndex, hilt]
    have hadd : Reg.count + (i - Reg.count) = i := by omega
    have h : Reg.slotMatches (Reg.count + (i - Reg.count)) (regsOf s)[i - Reg.count] s :=
      Reg.slotMatches_low8_of_eq hg (regsOf_get s (i - Reg.count) hg_lt)
    rw [hadd] at h
    simpa only [hsi] using h

/-- `Satisfies.routine` with the fixed part the run keeps, which `Satisfies.routine_exit` states. -/
private theorem routine_fixed [bindings : Bindings] {img : Image Ram}
    (G : Image.Instrs bareMachine img) {f : Sym} {e : Entry Ram} (he : img.entry f = some e)
    {m : FrameInfo} {core : FnCore} (hS : Satisfies img f (m.withFrame img.code core))
    {initial : RamState} {fr : Activation} {c : core.Ctx} {n : Nat}
    {regions : Vector Prelude.MemoryRegion n}
    (hready : EntryReady img.code initial) (hrip : initial.RIP = e.addr)
    (hpre : m.Pre img.code fr initial) (hcore : core.pre c fr (regsOf initial) initial.external)
    (hregions : ∀ x, (∀ r ∈ regions, ¬ r.Contains x) →
      ∀ r ∈ fr.region :: core.footprint c fr, ¬ r.Contains x)
    (hfp : m.fpPreserved = [39, 50, 51])
    (hpreserved : ∀ r : Fin Reg.count, r.val ∈ Activation.calleeSavedNumbers → r ∈ m.preserved)
    (hlive : ∀ r ∈ [4, 22, 39, 50, 51] ++ m.preserved.map Fin.val, Live e.fn.sig.ret r) :
    RoutineResult bindings initial regions fun t => SysVCalleeReturn initial t fr.ret ∧
      fixedPart t = fixedPart initial ∧ m.Post fr (core.footprint c fr) t ∧
        ∃ o, ThreadRetRel bareMachine img e.fn.sig.ret o t ∧ core.post c fr o := by
  have hb := hpre.returnBoundary
  have hout : ReturnOutside (returnBoundary initial) img.code :=
    fun x hx he => hpre.retOutside x hx (he.trans hb.1)
  -- the contract's run from the machine's registers and memory
  obtain ⟨t, o, hent, hexec, hpost⟩ := hS (fr, c) (regsOf initial) initial.external
    ⟨hpre.original, hpre.entryAtoms, hcore⟩
  have hsig := G.fnSig f e he
  have hrel : FixedRel G e.fn.sig.ret initial t initial := by
    refine ⟨ThreadRel.enterFn he hent hrip (regsAt_regsOf _ initial) rfl
      ⟨hready.ready, hready.sse⟩ hready.code (.nil ?_), rfl⟩
    rw [hsig]
    exact maskLe_of_testBit fun _ h => h
  obtain ⟨u, hu, hret, hfixed⟩ :=
    (Image.blockSimulationFixed G e.fn.sig.ret hout initial).exec hexec.sem hrel
  obtain ⟨htag, hatoms, hwritten, hcorePost⟩ := hpost
  obtain ⟨hrsp, hdf, hpres, hmxcsr, hftw, hfcw⟩ :=
    FrameInfo.doneAtoms_regsAt hret.regs hatoms hfp hlive
  have hrip' : u.RIP = fr.ret :=
    (Value.eq_bits (Option.some.inj (htag.symm.trans hret.rip))).symm
  have hframe : Refine.RamWriteFrame fr.original u.external (fr.region :: core.footprint c fr) := by
    rw [← hret.store]
    exact hwritten
  -- FS: the run keeps what no instruction's effect writes (`fixedPart`)
  have hfs : u.FS = initial.FS := congrArg (·.FS) hfixed
  have hcontrol : mxcsrControlBits (((Reg.ofIndex 39).read u).get 32) = mxcsrControlBits fr.mxcsr := by
    simpa only [Value.get, BitVec.setWidth_eq] using
      congrArg (fun v : Value => mxcsrControlBits (v.get 32)) hmxcsr
  have hPost : m.Post fr (core.footprint c fr) u :=
    ⟨hrip', hrsp, hpres, hdf, hcontrol, fun _ => hmxcsr, hftw, hfcw, hfs.trans hpre.fs, hframe⟩
  have hnear : Prelude.nearReturn64Boundary initial = .ok (returnBoundary initial) :=
    nearReturn64Boundary_eq initial hready.ready.dataReady hready.ready.ram.cpu.ss
      hpre.memReadable
  refine routineResult_of_anyReturn hnear hu ⟨hrip'.trans hb.1.symm,
      (Value.eq_bits hrsp).trans hb.2.symm⟩
    ⟨hret.ready.1, hret.ready.2,
      memoryWriteFrame_of_ramWriteFrame (hpre.original ▸ hframe) hregions, hdf⟩
    ⟨hPost.sysVCalleeReturn hpre hpreserved, hfixed, hPost, o, hret, hcorePost⟩

/-- **A contract with a frame, on the bare machine.** Function `f` of an image certified at the
bare machine (`G`), registered as `e`, satisfies the contract of its frame `m` and core `core` on
the image's code. Called from a machine state `initial` at its entry address, with the library's
entry assumptions (`EntryReady`), `m.Pre` of the activation `fr` and the core's `pre` of `c` at the
machine's registers and memory: the runner returns at a unique final state, a supported machine
state whose memory outside `regions` is as in `initial`, with DF clear, where lean-x86's System V
callee return to `fr.ret` and `m.Post` hold (all of MXCSR as at entry among it), and the VM's
output, related to the final state by `ThreadRetRel` (its registers of `f`'s signature's returns
the machine's, its store the memory), satisfies the core's `post`. The caller also gives that the
stack region and the core's footprint lie in `regions`, and, on literals, that `m` keeps MXCSR and
the x87 tag and control words and preserves every callee-saved general-purpose register, and that
`f`'s signature's returns fix RSP, DF, those three and the preserved registers. FS is kept by the
run (`fixedPart`). `Satisfies.routine_exit` gives more: the fixed part the run keeps, and a routine
statement's exit clause. -/
theorem Satisfies.routine [bindings : Bindings] {img : Image Ram}
    (G : Image.Instrs bareMachine img) {f : Sym} {e : Entry Ram} (he : img.entry f = some e)
    {m : FrameInfo} {core : FnCore} (hS : Satisfies img f (m.withFrame img.code core))
    {initial : RamState} {fr : Activation} {c : core.Ctx} {n : Nat}
    {regions : Vector Prelude.MemoryRegion n}
    (hready : EntryReady img.code initial) (hrip : initial.RIP = e.addr)
    (hpre : m.Pre img.code fr initial) (hcore : core.pre c fr (regsOf initial) initial.external)
    (hregions : ∀ x, (∀ r ∈ regions, ¬ r.Contains x) →
      ∀ r ∈ fr.region :: core.footprint c fr, ¬ r.Contains x)
    (hfp : m.fpPreserved = [39, 50, 51])
    (hpreserved : ∀ r : Fin Reg.count, r.val ∈ Activation.calleeSavedNumbers → r ∈ m.preserved)
    (hlive : ∀ r ∈ [4, 22, 39, 50, 51] ++ m.preserved.map Fin.val, Live e.fn.sig.ret r) :
    RoutineResult bindings initial regions fun t => SysVCalleeReturn initial t fr.ret ∧
      m.Post fr (core.footprint c fr) t ∧
        ∃ o, ThreadRetRel bareMachine img e.fn.sig.ret o t ∧ core.post c fr o :=
  (routine_fixed G he hS hready hrip hpre hcore hregions hfp hpreserved hlive).mono
    fun _ ⟨hsys, _, hpost, hout⟩ => ⟨hsys, hpost, hout⟩

/-- **A contract with a frame, on the bare machine, as a routine statement's exit.**
`Satisfies.routine` (the same hypotheses), concluding what lean-x86's routine statements ask of the
final state, in their order: a unique return (`Prelude.UniqueExecution`), a supported machine state,
`Prelude.MachineRamUnitStrideDecodable` again (the initial state's, `hdecodable`, carried by the
fixed part the run keeps), RBX, RBP and R12–R15 as at entry, DF clear, memory outside `regions` as at
entry, all of MXCSR and the x87 control word as at entry; then the fixed part kept (for the other
facts of the controls: `ReportsCPUFeature.of_fixedPart`, `SMRRUnblocked.of_fixedPart`,
`WriteBackMemoryType.of_fixedPart`), System V's callee return, the frame's `Post`, and the core's
`post` of the VM's output related to the final state. -/
theorem Satisfies.routine_exit [bindings : Bindings] {img : Image Ram}
    (G : Image.Instrs bareMachine img) {f : Sym} {e : Entry Ram} (he : img.entry f = some e)
    {m : FrameInfo} {core : FnCore} (hS : Satisfies img f (m.withFrame img.code core))
    {initial : RamState} {fr : Activation} {c : core.Ctx} {n : Nat}
    {regions : Vector Prelude.MemoryRegion n}
    (hready : EntryReady img.code initial) (hrip : initial.RIP = e.addr)
    (hpre : m.Pre img.code fr initial) (hcore : core.pre c fr (regsOf initial) initial.external)
    (hregions : ∀ x, (∀ r ∈ regions, ¬ r.Contains x) →
      ∀ r ∈ fr.region :: core.footprint c fr, ¬ r.Contains x)
    (hfp : m.fpPreserved = [39, 50, 51])
    (hpreserved : ∀ r : Fin Reg.count, r.val ∈ Activation.calleeSavedNumbers → r ∈ m.preserved)
    (hlive : ∀ r ∈ [4, 22, 39, 50, 51] ++ m.preserved.map Fin.val, Live e.fn.sig.ret r)
    (hdecodable : Prelude.MachineRamUnitStrideDecodable bindings initial) :
    ∃ fuel final, Prelude.UniqueExecution initial fuel final ∧
      Prelude.SupportedIntegerMachineState bindings.processor final ∧
      Prelude.MachineRamUnitStrideDecodable bindings final ∧
      (∀ register ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15],
        final.regValue register = initial.regValue register) ∧
      Prelude.RFLAGS.DirectionFlagClear final.RFLAGS ∧
      Prelude.MemoryWriteFrame initial final regions ∧
      final.MXCSR = initial.MXCSR ∧ final.FP87_Control = initial.FP87_Control ∧
      fixedPart final = fixedPart initial ∧ SysVCalleeReturn initial final fr.ret ∧
      m.Post fr (core.footprint c fr) final ∧
      ∃ o, ThreadRetRel bareMachine img e.fn.sig.ret o final ∧ core.post c fr o := by
  obtain ⟨fuel, final, hu, hs, hw, hdf, hsys, hfixed, hpost, hout⟩ :=
    routine_fixed G he hS hready hrip hpre hcore hregions hfp hpreserved hlive
  refine ⟨fuel, final, hu, hs, hdecodable.of_fixedPart hfixed,
    ?_, hdf, hw, hpost.mxcsr_eq hpre (by rw [hfp]; decide), hpost.fcw_eq hpre, hfixed, hsys, hpost, hout⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro r (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact hsys.rbx
  · exact hsys.rbp
  · exact hsys.r12
  · exact hsys.r13
  · exact hsys.r14
  · exact hsys.r15

/-- **A contract on the bare machine, without a frame.** Function `f` of an image certified at the
bare machine (`G`), registered as `e`, satisfies `S`. Called from a machine state `s` at its entry
address, with the library's entry assumptions and `S`'s precondition at the machine's registers and
memory, at any return boundary outside the image's code: the machine runs (returning either way,
`machineAnyReturn`, as a lifted function's `ret` pops whatever is on the stack) to a state related
to the VM's output by `ThreadRetRel` (its registers of `f`'s signature's returns the output's, its
memory the store), keeping what no instruction writes (`fixedPart`), and the output satisfies `S`'s
postcondition. A contract with a frame gives more: `Satisfies.routine`. -/
theorem Satisfies.machine [Bindings] {img : Image Ram} (G : Image.Instrs bareMachine img)
    {f : Sym} {e : Entry Ram} (he : img.entry f = some e) {S : FnSpec Ram}
    (hS : Satisfies img f S) {s : RamState} {c : S.Ctx} {boundary : ReturnBoundary}
    (hready : EntryReady img.code s) (hrip : s.RIP = e.addr)
    (hpre : S.pre c (regsOf s) s.external) (hout : ReturnOutside boundary img.code) :
    ∃ o t, (machineAnyReturn boundary).Exec s t ∧ ThreadRetRel bareMachine img e.fn.sig.ret o t ∧
      fixedPart t = fixedPart s ∧ S.post c o := by
  obtain ⟨th, o, hent, hexec, hpost⟩ := hS c (regsOf s) s.external hpre
  have hrel : FixedRel G e.fn.sig.ret s th s := by
    refine ⟨ThreadRel.enterFn he hent hrip (regsAt_regsOf _ s) rfl
      ⟨hready.ready, hready.sse⟩ hready.code (.nil ?_), rfl⟩
    rw [G.fnSig f e he]
    exact maskLe_of_testBit fun _ h => h
  obtain ⟨t, ht, hret, hfixed⟩ :=
    (Image.blockSimulationFixed G e.fn.sig.ret hout s).exec hexec.sem hrel
  exact ⟨o, t, ht, hret, hfixed, hpost⟩

/-! ## A call in lean-x86's terms -/

/-- The activation of a call at machine state `s` with `stackBytes` bytes of stack below RSP and
return address `ret`: every entry value `s`'s, `low` RSP less `stackBytes`. -/
def Activation.ofEntry (s : RamState) (stackBytes : Nat) (ret : BitVec 64) : Activation where
  original := s.external
  rsp := s.regValue .rsp
  ret := ret
  low := BitVec.ofNat 64 ((s.regValue .rsp).toNat - stackBytes)
  rbx := s.regValue .rbx
  rbp := s.regValue .rbp
  r12 := s.regValue .r12
  r13 := s.regValue .r13
  r14 := s.regValue .r14
  r15 := s.regValue .r15
  rdi := s.regValue .rdi
  rsi := s.regValue .rsi
  rdx := s.regValue .rdx
  rcx := s.regValue .rcx
  r8 := s.regValue .r8
  r9 := s.regValue .r9
  mxcsr := (Operand.mxcsr : Operand 32).read s
  ftw := (Operand.ftw : Operand 16).read s
  fcw := (Operand.fcw : Operand 16).read s
  fs := s.FS

namespace Activation

variable {s : RamState} {stackBytes : Nat} {ret : BitVec 64}

/-- The registers whose entry values a frame holds are `s`'s. -/
theorem ofEntry_regs : ∀ r ∈ entryNumbers,
    (Reg.ofIndex r).read s = ⟨64, (ofEntry s stackBytes ret).entryReg r⟩ := by
  intro r hr
  simp only [entryNumbers, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl

/-- `low`, as a number: RSP less `stackBytes` (0 below it). -/
theorem ofEntry_low_toNat :
    (ofEntry s stackBytes ret).low.toNat = (s.regValue .rsp).toNat - stackBytes := by
  change (BitVec.ofNat 64 ((s.regValue .rsp).toNat - stackBytes)).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (s.regValue .rsp).isLt; omega)]

/-- The stack the activation may write lies inside the statement's stack region. -/
theorem ofEntry_region_within (x : Nat) (hx : (ofEntry s stackBytes ret).region.Contains x) :
    (Prelude.Stack.region s stackBytes).Contains x := by
  simp only [Activation.region, Refine.contains_iff, ofEntry_low_toNat] at hx
  rw [Refine.contains_iff]
  change (s.regValue .rsp).toNat - stackBytes ≤ x ∧
    x < (s.regValue .rsp).toNat - stackBytes +
      ((s.regValue .rsp).toNat + 8 - ((s.regValue .rsp).toNat - stackBytes))
  change _ ≤ x ∧ x < _ + ((s.regValue .rsp).toNat - _) at hx
  omega

end Activation

/-- The return address a `Word64At` of the return slot states, as the slot's load. -/
theorem memLoad_returnSlot {s : RamState} {ret : BitVec 64}
    (h : (Prelude.Stack.returnSlot s).Word64At s.external ret) :
    memLoad s.external (s.regValue .rsp) 64 = ret := by
  have h' := Refine.memLoad_of_word64At h
  rwa [show (Prelude.Stack.returnSlot s).start = (s.regValue .rsp).toNat from rfl,
    BitVec.ofNat_toNat, BitVec.setWidth_eq] at h'

/-- `Pre` of a function with frame `m`, on code `code`, of the activation
`Activation.ofEntry s stackBytes ret` of a System V call at `s`, from lean-x86's predicates:

- the stack valid for `stackBytes` (`Stack.Valid`), at least the frame's window (`hwindow`), and
  avoiding the addresses `forbidden` holds of (`havoid`), which holds of the code (`hcode`) and of
  every address not apart from the page-table entries (`htables`;
  `Refine.not_pageTableEntriesApart_frames` for a caller that forbids their frames);
- the return address `ret` the slot at RSP holds (`hret`: from a `Word64At` of `Stack.returnSlot`
  by `memLoad_returnSlot`), below 4 GiB and outside the code;
- DF clear (`hdf`). -/
theorem FrameInfo.Pre.of_sysV {m : FrameInfo} {code : CodeMap} {s : RamState} {stackBytes : Nat}
    {ret : BitVec 64} {forbidden : BitVec 64 → Prop}
    (hstack : Prelude.Stack.Valid s stackBytes) (hwindow : m.window ≤ stackBytes)
    (havoid : (Prelude.Stack.region s stackBytes).Avoids forbidden)
    (hcode : ∀ x ∈ code, forbidden x.1)
    (htables : ∀ b : BitVec 64, ¬ PageTableEntriesApart b.toNat 1 → forbidden b)
    (hret : memLoad s.external (s.regValue .rsp) 64 = ret)
    (hretLow : ret.toNat < 2 ^ 32) (hretOutside : ∀ x ∈ code, x.1 ≠ ret)
    (hdf : Prelude.RFLAGS.DirectionFlagClear s.RFLAGS) :
    m.Pre code (Activation.ofEntry s stackBytes ret) s := by
  have hbound : (Prelude.Stack.region s stackBytes).Bounded := hstack.1
  have halloc : (Prelude.Stack.region s stackBytes).Allocated s.external := hstack.2.1
  have hnu : stackBytes ≤ (s.regValue .rsp).toNat := hstack.2.2.1
  have hstart : (Prelude.Stack.region s stackBytes).start = (s.regValue .rsp).toNat - stackBytes :=
    rfl
  have hend : (Prelude.Stack.region s stackBytes).start + (Prelude.Stack.region s stackBytes).size =
      (s.regValue .rsp).toNat + 8 := by
    change (s.regValue .rsp).toNat - stackBytes +
      ((s.regValue .rsp).toNat + 8 - ((s.regValue .rsp).toNat - stackBytes)) = _
    omega
  have hrsp := (s.regValue .rsp).isLt
  refine
    { original := rfl
      regs := Activation.ofEntry_regs
      ret := hret
      retLow := hretLow
      retOutside := hretOutside
      slot := ?_
      window := fun hpos => ?_
      room := ?_
      align := hstack.2.2.2
      df := hdf
      mxcsr := rfl
      ftw := rfl
      fcw := rfl
      fs := rfl }
  · change Refine.Readable s.external (s.regValue .rsp) 8
    exact Refine.Readable.of_allocated hbound halloc (by rw [hstart]; omega) (by omega)
  · change Refine.Writable code s.external (s.regValue .rsp - BitVec.ofNat 64 m.window) m.window
    have hle : BitVec.ofNat 64 m.window ≤ s.regValue .rsp := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have hw : (s.regValue .rsp - BitVec.ofNat 64 m.window).toNat =
        (s.regValue .rsp).toNat - m.window := by
      rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact Refine.Writable.of_avoids hbound halloc havoid hcode htables (by rw [hw, hstart]; omega)
      (by rw [hw]; omega) hpos
  · change (Activation.ofEntry s stackBytes ret).low.toNat + m.window ≤ (s.regValue .rsp).toNat
    rw [Activation.ofEntry_low_toNat]
    omega

end X86Proofs.VM
