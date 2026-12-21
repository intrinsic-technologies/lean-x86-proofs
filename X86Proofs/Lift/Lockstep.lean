import X86Proofs.Lift.IR
import X86Proofs.Instructions.Branch.Cond

/-!
# Lifting a block in lockstep: the relations

A block of a lifted function is proved against the machine by walking its instructions and its
operations side by side (`Lift/InstrOn.lean`). At every instruction boundary the machine state and
the block's values in scope are related by a register map (`At ρ`): a literal list of the registers
the block knows there, each as its position and the index of the value in scope holding it (a
register it does not know, such as a flag left undefined, is absent). Nothing of the block before
the boundary is carried along, so each instruction costs the same wherever it is.

- `InstrSpec p ib pre e R F cs`: what lockstep needs of an instruction (its specification): its run
  (`RunsEffect`: its step theorem `<encoding>_effect_step`, or a `rep` string instruction's whole
  loop), that it reads only the registers `R` (`ReadsOnly`) and of the status flags only `F`, its
  parameter's, besides those it keeps (`LocalWith`), its precondition carried over from the
  instruction state, and the register components it changes (exactly: an output it keeps is one it
  writes).
- `GoesTo pre e t`: an indirect call's or jump's precondition with its target fixed, the guard that
  it goes to its known target (in a slot of the image, a register a `lea` set); `RepPre p pre`:
  a `rep` string instruction's, its whole loop's or RCX zero.
- The rules' side conditions, decided on literals with `Nat` comparisons and bit operations alone,
  so that they cost little to the elaborator and the kernel: `operandsOk` (operands hold the
  registers an operation reads), `remapOk` (the register map after an instruction, in one pass over
  both maps), `maskLe` (an edge, whose arguments are `RegMap.args`, passes every register live at
  its target).
- A `jcc`'s condition as an operation on the flags it reads: `condFlags`, `condOp`.
- `Runs code k s u`: `k` machine steps from `s` to `u`, every state strictly between them at an
  address of `code` (how a block's instructions run); `onlyAt code a`, the code at address `a`
  alone, for an instruction whose states between machine steps stay at its address.

The rules are in `Lift/InstrOn.lean`, the lemmas they use in `Lift/Lemma/Lockstep.lean`.
-/

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

variable {σ : Type} [PhysicalMemory σ]

/-- `k` machine steps from `s` to `u`, every state strictly between them at an address of
`code`. -/
inductive Runs [Bindings] (code : CodeMap) : Nat → RamState → RamState → Prop
  | refl (s : RamState) : Runs code 0 s s
  | step {k : Nat} {s t u : RamState} (h : X86.Machine.step s = some (.next t))
      (inside : k ≠ 0 → CodeAt code t.RIP) (rest : Runs code k t u) : Runs code (k + 1) s u

/-- The bytes of `code` at address `a` alone. -/
def onlyAt (code : CodeMap) (a : BitVec 64) : CodeMap := code.filter fun x => x.1 == a

/-- An instruction's run with effect `e`: from every ready state with `code` in memory satisfying
`pre`, one or more machine steps, every state between them at the start's address in `code`, to a
state ready to step that is the start state with effect `e s`. One step for most instructions
(their step theorems, `StepEffect.runs`); as many as a `rep` string instruction iterates, at its
address. At least one step, and between them the instruction's address, so that an infinite run of
the lifted IR is one of the machine, at the addresses the lifted IR's run goes through
(`VM/Diverge.lean`). -/
def RunsEffect [Bindings] (pre : RamState → Prop) (code : CodeMap) (e : RamState → Effect) :
    Prop :=
  ∀ s, ReadyToStep s → CodeIn code s → pre s → ∃ m s', Runs (onlyAt code s.RIP) (m + 1) s s' ∧
    ReadyToStep s' ∧ (e s).Holds s s'

/-- The precondition `pre` of an instruction with effect `e` that goes to `t`: the guard of an
indirect call or jump (through a register or memory) whose target is known, from a slot of
the image or from a register a `lea` set. -/
def GoesTo (pre : X86.State σ → Prop) (e : X86.State σ → Effect) (t : BitVec 64)
    (s : X86.State σ) : Prop :=
  pre s ∧ (e s).rip = t

/-- The precondition of a `rep` string instruction at `p` whose whole loop has the precondition
`pre` (the library's `RepMovsbPre p`, …), or RCX zero: the instruction then takes one step that
reads and writes nothing, whatever its pointers (a destination a byte head left unaligned, for
one). -/
def RepPre (p : BitVec 64) (pre : RamState → Prop) (s : RamState) : Prop :=
  (s.RIP = p ∧ (Operand.reg 1 : Operand 64).read s = 0) ∨ pre s

/-- A register map: the registers known at an instruction boundary, each as its position
(`Reg.index`) and the index of the value in scope holding it. -/
abbrev RegMap := List (Nat × Nat)

/-- `ρ` names position `i` as value `j` (decided with `Nat.beq` alone). -/
def RegMap.has (ρ : RegMap) (i j : Nat) : Bool := ρ.any fun e => e.1.beq i && e.2.beq j

/-- At an instruction boundary: each register slot the map `ρ` names matches the value in scope it
names (full width for slots `0 .. Reg.count - 1`, low 8 bits of GPR `i - Reg.count` for slots
`Reg.count .. Reg.count + 15`). -/
def At (ρ : RegMap) {n : Nat} (regs : Values Value n) (t : X86.State σ) : Prop :=
  ∀ i j, (i, j) ∈ ρ → ∃ hj : j < n, Reg.slotMatches i regs[j] t

/-- The operands `args` hold the registers `L` as the map `ρ` names them (decided on literals). -/
def operandsOk (ρ : RegMap) (L : List Reg) {n : Nat} (args : Vector (Fin n) L.length) : Bool :=
  (L.zip args.toList).all fun e => e.1.isTracked && ρ.has e.1.index e.2.val

/-- Drop GPRs in `D` from a register list `L`. -/
def filterDrop (D : List (BitVec 5)) (L : List Reg) : List Reg :=
  L.filter fun r => match r with
    | .gpr g => !D.any (· == g)
    | _ => true

/-- Like `operandsOk`, but for each GPR `g ∈ L8`, accepts either the full-width slot `g` or the
low-8-bit slot `Reg.count + g` in `ρ`. -/
def operandsOkLow8 (ρ : RegMap) (L8 : List (BitVec 5)) (L : List Reg) {n : Nat}
    (args : Vector (Fin n) L.length) : Bool :=
  (L.zip args.toList).all fun e =>
    e.1.isTracked &&
      (ρ.has e.1.index e.2.val ||
        match e.1 with
        | .gpr g => L8.any (· == g) && ρ.has (Reg.count + g.toNat) e.2.val
        | _ => false)

/-- The output a register is: its flag for a status flag, else its value. -/
def EffectPart.ofReg : Reg → EffectPart
  | .flag f => .flag f
  | r => .reg r

/-- The output a register-map position `i` is: full register/flag below `Reg.count`, or
`EffectPart.regLow8 (i - Reg.count)` for low-8-bit GPR slots. -/
def EffectPart.ofSlot (i : Nat) : EffectPart :=
  if i < Reg.count then EffectPart.ofReg (Reg.ofIndex i)
  else .regLow8 (BitVec.ofNat 5 (i - Reg.count))

/-- An output an instruction's operations may keep across its step: a register it writes (not a
status flag or the condition codes), the low 8 bits of a GPR it writes, a flag it defines, or its
next RIP. -/
def EffectPart.Valid (e : X86.State σ → Effect) (cs : List Component) : EffectPart → Prop
  | .reg r => r.isFlag = false ∧ r ≠ .fcc ∧ r.component ∈ cs
  | .flag f => ∀ s, ((e s).flag s f).isSome = true
  | .target => True
  | .regLow8 r => r.toNat < 16 ∧ Component.reg r ∈ cs

/-- The output is register-map position `i` (`EffectPart.ofSlot i`, decided with `Nat` comparisons
alone). -/
def EffectPart.isAt : EffectPart → Nat → Bool
  | .reg r, i => r.isTracked && !r.isFlag && r.index.beq i
  | .flag f, i => (Reg.flag f).index.beq i
  | .target, _ => false
  | .regLow8 r, i => r.toNat.blt 16 && (Reg.count + r.toNat).beq i

/-- The register map after an instruction whose register components are `cs`, whose outputs are
`outs`: a register slot it names is an output with that index, or a register slot the instruction
does not change with the same index as before. -/
def RemapOk (ρ : RegMap) (outs : List (EffectPart × Nat)) (cs : List Component) (ρ' : RegMap) :
    Prop :=
  ∀ i j, (i, j) ∈ ρ' →
    (EffectPart.ofSlot i, j) ∈ outs ∨
      (i < Reg.count + 16 ∧ (Reg.ofIndex (Reg.slotIndex i)).component ∉ cs ∧ (i, j) ∈ ρ)

/-- `RemapOk`, decided on literals with `Nat` comparisons alone, in one pass over `ρ` and `ρ'` when
both are sorted by position (as a lifted program writes them): an entry of `ρ'` that is not an
output is looked up in `ρ` after the entry the previous lookup found. -/
def remapOk (ρ : RegMap) (outs : List (EffectPart × Nat)) (cs : List Component) : RegMap → Bool
  | [] => true
  | (i, j) :: ρ' =>
    bif outs.any (fun o => o.1.isAt i && o.2.beq j) then remapOk ρ outs cs ρ'
    else i.blt (Reg.count + 16) &&
      !cs.any (fun c => (Reg.positions c).any (·.beq (Reg.slotIndex i))) &&
      match ρ.dropWhile (fun e => e.1.blt i) with
      | (i', j') :: ρ => i'.beq i && j'.beq j && remapOk ρ outs cs ρ'
      | [] => false

/-- The positions `ρ` names, as a bit mask; knowing a full-width GPR `g < 16` also sets its
low-8-bit position `Reg.count + g`. -/
def RegMap.mask (ρ : RegMap) : Nat :=
  ρ.foldr (fun e m => m ||| 1 <<< e.1 ||| if e.1 < 16 then 1 <<< (Reg.count + e.1) else 0) 0

/-- Every position of the mask `m` is set in `m'` (decided with `Nat` bit operations alone). -/
def maskLe (m m' : Nat) : Bool := (m &&& m').beq m

/-- The arguments of an edge out of a block with `n` values in scope: at each position `i`, the
value `ρ` names for `i` (or for low-8 GPR `Reg.count + i` when `i < 16` and full `i` is absent), or
the block's own argument `i`. An edge to a label whose live registers `ρ` knows
(`maskLe (P.live l) ρ.mask`) passes each of them. Built from `List.range` (structural recursion),
which the kernel reduces several times faster than `Vector.ofFn` when a step equation reads an
edge's literal arguments. -/
def RegMap.args (ρ : RegMap) (n : Nat) [NeZero n] : Vector (Fin n) Reg.count :=
  ⟨((List.range Reg.count).map fun i =>
    Fin.ofNat n (((ρ.lookup i).orElse fun _ =>
      if i < 16 then ρ.lookup (Reg.count + i) else none).getD i)).toArray, by simp⟩

/-- The register map at a label's entry: each full-width register live there (`m`, bits `0..54`) is
its own argument, and each low-8-bit GPR live there (bits `55..70`) is its GPR's argument slot. -/
def entryMap (m : Nat) : RegMap :=
  (List.range Reg.count).filterMap (fun i => if m.testBit i then some (i, i) else none) ++
  (List.range 16).filterMap (fun g => if m.testBit (Reg.count + g) then some (Reg.count + g, g) else none)

/-- What the lifted IR needs of an instruction's effect `e` and precondition `pre` on any memory,
apart from the machine's run of it (`InstrSpec.run` on the bare machine): the effect reads only
the registers `R` (with all status flags if any) and memory, of the status flags only `F` besides
those it keeps (`LocalWith`); the precondition only the registers of `R`, memory and RIP; and the
components the effect changes, besides memory, are exactly `cs`. -/
structure InstrFacts (p : BitVec 64) (pre : X86.State σ → Prop) (e : X86.State σ → Effect)
    (R : List Reg) (F : List StatusFlag) (cs : List Component) : Prop where
  isLocal : LocalWith F e
  reads : ReadsOnly p e R
  closed : Reg.FlagsClosed R
  params : ∀ f ∈ F, Reg.flag f ∈ R
  pre : ∀ s, s.RIP = p → pre (stateOf p (entriesOf (Reg.operands R F) s) s.external) → pre s
  components : ∀ s c, c.isMem = false → (c ∈ (e s).components ↔ c ∈ cs)

/-- An instruction at `p` of bytes `ib`: its run with precondition `pre` and effect `e`;
its effect reads only the registers `R` (with all status flags if any) and memory, of the status
flags only `F` besides those it keeps (`LocalWith`), and its precondition only the registers of
`R`, memory and RIP; and the components it changes, besides memory, are exactly `cs`. -/
structure InstrSpec [Bindings] (p : BitVec 64) (ib : List UInt8) (pre : RamState → Prop)
    (e : RamState → Effect) (R : List Reg) (F : List StatusFlag) (cs : List Component) :
    Prop where
  run : RunsEffect pre (codeRange p ib) e
  isLocal : LocalWith F e
  reads : ReadsOnly p e R
  closed : Reg.FlagsClosed R
  params : ∀ f ∈ F, Reg.flag f ∈ R
  pre : ∀ s, s.RIP = p → pre (stateOf p (entriesOf (Reg.operands R F) s) s.external) → pre s
  components : ∀ s c, c.isMem = false → (c ∈ (e s).components ↔ c ∈ cs)

/-- An instruction's specification without its run. -/
theorem InstrSpec.facts [Bindings] {p : BitVec 64} {ib : List UInt8} {pre : RamState → Prop}
    {e : RamState → Effect} {R : List Reg} {F : List StatusFlag} {cs : List Component}
    (spec : InstrSpec p ib pre e R F cs) : InstrFacts p pre e R F cs :=
  ⟨spec.isLocal, spec.reads, spec.closed, spec.params, spec.pre, spec.components⟩

/-! ### Branch conditions -/

/-- The status flags condition `cc` reads. -/
def condFlags (cc : BitVec 4) : List StatusFlag :=
  match cc.toNat / 2 with
  | 0 => [.OF]
  | 1 => [.CF]
  | 2 => [.ZF]
  | 3 => [.CF, .ZF]
  | 4 => [.SF]
  | 5 => [.PF]
  | 6 => [.SF, .OF]
  | _ => [.ZF, .SF, .OF]

/-- The registers condition `cc` reads. -/
def condReads (cc : BitVec 4) : List Reg := (condFlags cc).map Reg.flag

/-- Status flags with the flags `fs` set from the values `vs`, the others clear. -/
def flagsOf (fs : List StatusFlag) (vs : List Value) : StatusFlags :=
  (fs.zip vs).foldr (fun fv acc => acc.set fv.1 fv.2.truth) ⟨false, false, false, false, false, false⟩

/-- Condition `cc` of the flags its operands hold, as a value (the `condBr` of a `jcc`). -/
def condOp (cc : BitVec 4) {k : Nat} (v : Vector Value k) : Value :=
  Value.ofBool (condHolds cc (flagsOf (condFlags cc) v.toList))

end X86Proofs.Lift
