import X86Proofs.Lift.Reg
import X86Proofs.CFG.Machine

/-!
# The lifted IR

A lifted function's blocks are CFG blocks
(`X86Proofs.CFG.Block`) over the operations `OpOn σ` of this file, labeled by the VM's targets
(`VM.Body`, `VM/Func.lean`). Every block takes the `Reg.count` registers of `Lift/Reg.lean` as its
arguments, and every return returns them; the store is the machine's memory. A call by name is the
IR's `call`, guarded by the return address, and x86 `ret` is the IR's `ret`, tagged with the address
it pops.

**Any memory.** The operations, their guard and the dialect are for any memory `σ` (`OpOn σ`,
`dialect`): the store is the memory, and an instruction's `exec` changes it by the effect's writes
applied with the memory's own byte writes. `Op` is `OpOn Ram`, the bare machine's, which the rest
of this page describes; a LinuxUser process's kernel data is another
(`LinuxUserProofs/Lift/Exec.lean`). What differs between memories is one part of the guard, the
class `WriteGuard`: what the memory asks of an instruction's writes so that the code stays in it.

**Operations** (`Op`). Each instruction's operations are the library's own effect for it
(`<encoding>_effect_step`), evaluated at the *instruction state* of their operands (`stateOf`:
lean-x86's default state with the operands' registers written, and the store as memory). A step
theorem that takes the carry-in or a condition as a parameter its precondition fixes (ADC, SBB,
CMOVcc, SETcc) gives the effect at the state's own flags (`atFlags`), whose operations take the
flags it reads as operands (`LocalWith`):

| Op | Operands | Value | Store |
|---|---|---|---|
| `const v` | none | `v` | unchanged |
| `pure f` | `n` values | `f` of them | unchanged |
| `out p e reads o` | the registers `reads` | output `o` of `e` (a register's new value, a flag, the next RIP) | unchanged |
| `exec p pre e reads` | the registers `reads` | 0 | the memory after `e`'s writes |
| `expect v` | a value | 0 | unchanged |
| `cut p` | none | stuck | stuck |

`exec` is the instruction's guard: it is stuck unless the precondition `pre` holds at the
instruction state, the effect writes no byte of the program's code (`Effect.Avoids`), and every
byte it writes is present (`WritesPresent`). An indirect call's or jump's precondition fixes its
target (`GoesTo`), and a `rep` string instruction's effect is its whole loop (`Lift/Rep.lean`).
`expect` is stuck unless its operand is `v`. `cut p` is always stuck: it ends a block at an
instruction `p` the generator does not lift (`cutBlock`, `tools/lift --partial`), so whoever proves
an execution shows that it never gets there. A stuck operation makes the block stuck, so the
machine's simulation of the VM asks nothing of it (`VM/Simulation.lean`): every safety condition of
the machine is a guard here, and the simulation needs no input from a downstream proof. Whoever
proves an execution of a lifted function discharges the guards; a step equation (`Lift/Eval.lean`)
states them on the store: `LoadOk` for the bytes an instruction reads, `StoreOk` for those it
writes, `RepMovsOk` and `RepStosOk` for a `rep` string instruction's. `Live m i`: register position
`i` is in the mask `m` (a block's live registers, a signature's).
-/

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

variable {σ : Type} [PhysicalMemory σ]

/-- Code is placed at address `a`: some byte of `code` is at `a`. -/
def CodeAt (code : CodeMap) (a : BitVec 64) : Prop := ∃ b, (a, b) ∈ code

/-- The registers `rs` with their values in `s`, as entries of an instruction state. -/
def entriesOf (rs : List Reg) (s : X86.State σ) : List (Reg × Value) := rs.map fun r =>
    (r, r.read s)

/-- The effect `e` of the instruction at `p` reads only the registers `R` and memory: at any state it
is the effect at the instruction state of `R`'s values there. -/
def ReadsOnly (p : BitVec 64) (e : X86.State σ → Effect) (R : List Reg) : Prop :=
  ∀ s, e s = e (stateOf p (entriesOf R s) s.external)

/-- States `t` and `t'` agree on the status flags `F`. -/
def FlagsAgree (F : List StatusFlag) (t t' : X86.State σ) : Prop :=
  ∀ f ∈ F, (StatusFlags.ofRFLAGS t.RFLAGS).get f = (StatusFlags.ofRFLAGS t'.RFLAGS).get f

/-- Effect `e` reads only the observable state and the status flags `F` (`Effect.Local` when `F`
is empty): from observationally equal states that agree on `F` it gives the same RIP, the same
writes and the same choice of touching the flags, and each output flag agrees whenever the old
value of that same flag does. All writes have supported sizes (`Write.Full`). -/
structure LocalWith (F : List StatusFlag) (e : X86.State σ → Effect) : Prop where
  rip : ∀ t t', Obs t t' → FlagsAgree F t t' → (e t).rip = (e t').rip
  writes : ∀ t t', Obs t t' → FlagsAgree F t t' → (e t).writes = (e t').writes
  flagsSome : ∀ t t', Obs t t' → FlagsAgree F t t' → (e t).flags.isSome = (e t').flags.isSome
  flag : ∀ t t', Obs t t' → FlagsAgree F t t' → ∀ i,
    (StatusFlags.ofRFLAGS t.RFLAGS).get i = (StatusFlags.ofRFLAGS t'.RFLAGS).get i →
      (e t).flag t i = (e t').flag t' i
  full : ∀ t, ∀ w ∈ (e t).writes, w.Full

/-- The effects `e c` at the parameter `c = f` of the status flags: the effect of an instruction
whose step theorem takes a flag or a condition as a parameter that its precondition fixes (ADC's
and SBB's carry-in `StatusFlags.CF`, CMOVcc's and SETcc's condition `condHolds cc`), at the state's
own (`StepEffect.atFlags`). Its writes read the flags `f` reads (`LocalWith`), which its
operations take as operands. -/
def atFlags {α : Type} (f : StatusFlags → α) (e : α → X86.State σ → Effect)
    (s : X86.State σ) : Effect :=
  e (f (StatusFlags.ofRFLAGS s.RFLAGS)) s

/-- Effect `e` sets flag `f` without reading the status flags but `F`: the flag after it is the
same from observationally equal states (`Obs` does not see the status flags) that agree on `F`, as
a shift's flags are for a nonzero count, though the effect reads the flags (for a count of 0 it
keeps them), and ADC's are from its carry-in (`F` its CF). -/
def FlagFresh (F : List StatusFlag) (e : X86.State σ → Effect) (f : StatusFlag) : Prop :=
  ∀ t t', Obs t t' → FlagsAgree F t t' → (e t).flag t f = (e t').flag t' f

/-- Every byte effect `e` writes is present in memory `mem`. -/
def WritesPresent (e : Effect) (mem : Ram) : Prop :=
  ∀ c ∈ e.components, ∀ x, c.Covers x → (mem[x]?).isSome

/-- What the lifted IR asks of an instruction's memory writes on a memory `σ`, in the guard of its
`exec` (`Guard`) besides the instruction's precondition: what makes the instruction's step leave
the program's code in memory, and the store after it the machine's memory. On the bare machine
(below): the writes are outside the code, on present bytes. -/
class WriteGuard (σ : Type) [PhysicalMemory σ] where
  /-- An effect that changes the components `cs` is allowed on memory `mem` of a program with code
  `code`. It is asked of the components, which an effect has the same at the machine state and at
  an instruction state of its operands. -/
  WritesOk : CodeMap → List Component → σ → Prop
  /-- Components that cover no byte of memory (registers, the flags, RIP) are allowed: a branch's
  step, which the lifted IR runs without an `exec` operation (`InstrLast.jmp`), needs no guard. -/
  writesOk_of_noMem : ∀ (code : CodeMap) (cs : List Component) (mem : σ),
    (∀ c ∈ cs, ∀ x, ¬ c.Covers x) → WritesOk code cs mem

/-- On the bare machine an instruction's writes avoid the program's code (`Effect.Avoids`) and
every byte written is present (`WritesPresent`). -/
instance : WriteGuard Ram where
  WritesOk code cs mem :=
    (∀ x ∈ code, ∀ c ∈ cs, ¬ c.Covers x.1) ∧ ∀ c ∈ cs, ∀ x, c.Covers x → (mem[x]?).isSome
  writesOk_of_noMem _ _ _ h :=
    ⟨fun x _ c hc hx => h c hc x.1 hx, fun c hc x hx => absurd hx (h c hc x)⟩

/-- The bare machine's write guard of an effect, spelled out. -/
theorem writesOk_ram (code : CodeMap) (e : Effect) (mem : Ram) :
    WriteGuard.WritesOk code e.components mem ↔ e.Avoids code ∧ WritesPresent e mem :=
  Iff.rfl

/-- The lifted IR's operations on a memory `σ`, by arity. -/
inductive OpOn (σ : Type) : Nat → Type where
  /-- A constant. -/
  | const (v : Value) : OpOn σ 0
  /-- A function of the operands. -/
  | pure {n : Nat} (f : Vector Value n → Value) : OpOn σ n
  /-- Output `o` of the effect `e` of the instruction at `p`, at the instruction state of the
  operands (the registers `reads`) and the store. -/
  | out (p : BitVec 64) (e : X86.State σ → Effect) (reads : List Reg) (o : EffectPart) :
      OpOn σ reads.length
  /-- The instruction at `p` with precondition `pre` and effect `e`, at the instruction state of
  the operands (the registers `reads`): stuck unless its guard holds; the store becomes the memory
  after the effect's writes. -/
  | exec (p : BitVec 64) (pre : X86.State σ → Prop) (e : X86.State σ → Effect)
      (reads : List Reg) : OpOn σ reads.length
  /-- Stuck unless the operand is `v`. -/
  | expect (v : Value) : OpOn σ 1
  /-- The instruction at `p`, which the generator does not lift: stuck. -/
  | cut (p : BitVec 64) : OpOn σ 0

/-- The lifted IR's operations on the bare machine. -/
abbrev Op : Nat → Type := OpOn Ram

/-- The instruction state of operands `args` for registers `reads`, with memory `mem`. -/
def Op.state (p : BitVec 64) (reads : List Reg) {n : Nat} (args : Values Value n) (mem : σ) :
    X86.State σ :=
  stateOf p (reads.zip args.toList) mem

/-- The guard of an instruction at the instruction state `t` with memory `mem`: its precondition,
and what the memory asks of its writes (`WriteGuard`: on the bare machine, outside the code and
on present bytes). -/
def Guard [WriteGuard σ] (code : CodeMap) (pre : X86.State σ → Prop)
    (e : X86.State σ → Effect) (t : X86.State σ) (mem : σ) : Prop :=
  pre t ∧ WriteGuard.WritesOk code (e t).components mem

/-- The `len` bytes at `a` of memory `mem` can be read (`MemReadable`, on the memory alone): they
lie below 4 GiB and are present. The guard of a load, as a step equation states it
(`Lift/Eval.lean`). -/
structure LoadOk (mem : Ram) (a : BitVec 64) (len : Nat) : Prop where
  low : a.toNat + len ≤ 2^32
  present : ∀ i < len, (mem[a + BitVec.ofNat 64 i]?).isSome

/-- The `len` bytes at `a` of memory `mem` can be written by the instruction of `codeLen` bytes at
`p` of the program `code`: they are writable (`MemWritable`, on the memory alone: below 4 GiB,
present, apart from the page tables; they may cross a page), apart from the instruction
(`RangeApart`), and none is a byte of the code (`Effect.Avoids`). The guard of a store, as a step
equation states it (`Lift/Eval.lean`). -/
structure StoreOk (code : CodeMap) (mem : Ram) (a : BitVec 64) (len : Nat) (p : BitVec 64)
    (codeLen : Nat) : Prop where
  low : a.toNat + len ≤ 2^32
  present : ∀ i < len, (mem[a + BitVec.ofNat 64 i]?).isSome
  tables : PageTableEntriesApart a.toNat len
  apart : RangeApart a len p codeLen
  notCode : ∀ x ∈ code, ∀ i < len, x.1 ≠ a + BitVec.ofNat 64 i

/-- The guard of a `rep movs` of `count` elements of `size` bytes from `src` to `dst`, the
instruction of `codeLen` bytes at `p` of the program `code`, DF `df`, as a step equation states it:
DF clear, both ranges below 4 GiB and present and apart, the destination off the page tables, the
instruction and the code. -/
structure RepMovsOk (code : CodeMap) (mem : Ram) (df : BitVec 1) (src dst count : BitVec 64)
    (size : Nat) (p : BitVec 64) (codeLen : Nat) : Prop where
  df : df = 0
  srcLow : src.toNat + size * count.toNat ≤ 2^32
  dstLow : dst.toNat + size * count.toNat ≤ 2^32
  srcMem : ∀ i < size * count.toNat, (mem[src + BitVec.ofNat 64 i]?).isSome
  dstMem : ∀ i < size * count.toNat, (mem[dst + BitVec.ofNat 64 i]?).isSome
  disjoint : src.toNat + size * count.toNat ≤ dst.toNat ∨ dst.toNat + size * count.toNat ≤ src.toNat
  dstTables : PageTableEntriesApart dst.toNat (size * count.toNat)
  dstCode : RangeApart dst (size * count.toNat) p codeLen
  notCode : ∀ x ∈ code, ∀ i < size * count.toNat, x.1 ≠ dst + BitVec.ofNat 64 i

/-- The guard of a `rep stos` of `count` elements of `size` bytes to `dst`, as `RepMovsOk` without
a source. -/
structure RepStosOk (code : CodeMap) (mem : Ram) (df : BitVec 1) (dst count : BitVec 64)
    (size : Nat) (p : BitVec 64) (codeLen : Nat) : Prop where
  df : df = 0
  dstLow : dst.toNat + size * count.toNat ≤ 2^32
  dstMem : ∀ i < size * count.toNat, (mem[dst + BitVec.ofNat 64 i]?).isSome
  dstTables : PageTableEntriesApart dst.toNat (size * count.toNat)
  dstCode : RangeApart dst (size * count.toNat) p codeLen
  notCode : ∀ x ∈ code, ∀ i < size * count.toNat, x.1 ≠ dst + BitVec.ofNat 64 i

instance (code : CodeMap) (mem : Ram) (df : BitVec 1) (src dst count : BitVec 64) (size : Nat)
    (p : BitVec 64) (codeLen : Nat) :
    Decidable (RepMovsOk code mem df src dst count size p codeLen) :=
  let n := size * count.toNat
  decidable_of_iff (df = 0 ∧ src.toNat + n ≤ 2^32 ∧ dst.toNat + n ≤ 2^32 ∧
      (∀ i < n, (mem[src + BitVec.ofNat 64 i]?).isSome) ∧
      (∀ i < n, (mem[dst + BitVec.ofNat 64 i]?).isSome) ∧
      (src.toNat + n ≤ dst.toNat ∨ dst.toNat + n ≤ src.toNat) ∧
      PageTableEntriesApart dst.toNat n ∧
      (∀ i < n, ∀ j < codeLen, dst + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) ∧
      ∀ x ∈ code, ∀ i < n, x.1 ≠ dst + BitVec.ofNat 64 i)
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩,
      fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩⟩

instance (code : CodeMap) (mem : Ram) (df : BitVec 1) (dst count : BitVec 64) (size : Nat)
    (p : BitVec 64) (codeLen : Nat) : Decidable (RepStosOk code mem df dst count size p codeLen) :=
  let n := size * count.toNat
  decidable_of_iff (df = 0 ∧ dst.toNat + n ≤ 2^32 ∧
      (∀ i < n, (mem[dst + BitVec.ofNat 64 i]?).isSome) ∧
      PageTableEntriesApart dst.toNat n ∧
      (∀ i < n, ∀ j < codeLen, dst + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) ∧
      ∀ x ∈ code, ∀ i < n, x.1 ≠ dst + BitVec.ofNat 64 i)
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩,
      fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩⟩

instance (mem : Ram) (a : BitVec 64) (len : Nat) : Decidable (LoadOk mem a len) :=
  decidable_of_iff (a.toNat + len ≤ 2^32 ∧ ∀ i < len, (mem[a + BitVec.ofNat 64 i]?).isSome)
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

instance (code : CodeMap) (mem : Ram) (a : BitVec 64) (len : Nat) (p : BitVec 64) (codeLen : Nat) :
    Decidable (StoreOk code mem a len p codeLen) :=
  decidable_of_iff (a.toNat + len ≤ 2^32 ∧
      (∀ i < len, (mem[a + BitVec.ofNat 64 i]?).isSome) ∧
      PageTableEntriesApart a.toNat len ∧
      (∀ i < len, ∀ j < codeLen, a + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) ∧
      ∀ x ∈ code, ∀ i < len, x.1 ≠ a + BitVec.ofNat 64 i)
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
      fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

open Classical in
/-- What an operation computes on the program's code `code`: its value and the new store, or `none`
if it is stuck. -/
noncomputable def OpOn.eval [WriteGuard σ] (code : CodeMap) :
    {n : Nat} → OpOn σ n → Values Value n → σ → Option (Value × σ)
  | _, .const v, _, mem => some (v, mem)
  | _, .pure f, args, mem => some (f args, mem)
  | _, .out p e reads o, args, mem =>
      let t := Op.state p reads args mem
      some (o.value (e t) t, mem)
  | _, .exec p pre e reads, args, mem =>
      let t := Op.state p reads args mem
      if Guard code pre e t mem then some (⟨1, 0⟩, (applyWrites t (e t).writes).external) else none
  | _, .expect v, args, mem => if args[0] = v then some (⟨1, 0⟩, mem) else none
  | _, .cut _, _, _ => none

/-- The lifted IR on the program's code `code`. A frame's guard accepts a return tagged with the
same value. -/
noncomputable def dialect [WriteGuard σ] (code : CodeMap) : Dialect (OpOn σ) Value σ where
  eval op args mem := op.eval code args mem
  truth := Value.truth
  key v := (v.get 64).toNat
  accepts guard tag := decide (guard = tag)

namespace Op

export OpOn (const pure out exec expect cut eval)

end Op

/-- The rest of a block from an instruction at `p` that the generator does not lift, whatever its
labels' signature `sig`: stuck (the return after the `cut` operation is never reached). -/
def cutBlock {Label : Type} {sig : Label → Nat} {n : Nat} (p : BitVec 64) :
    Block (OpOn σ) Label sig Reg.count n :=
  .letOp (.cut p) #v[] (.terminate (.ret (Vector.replicate Reg.count (Fin.last n))))

/-- Register position `i` is live in the mask `m`. -/
abbrev Live (m i : Nat) : Prop := m.testBit i = true

end X86Proofs.Lift
