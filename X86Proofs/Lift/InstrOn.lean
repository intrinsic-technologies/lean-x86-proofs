import X86Proofs.CFG.Instruction
import X86Proofs.Lift.Literal
import X86Proofs.Lift.Lemma.Lockstep
import X86Proofs.Program.ReadWrite.RepString

/-!
# Lifted blocks stepped by instructions, against any machine

A lifted function's blocks stepped one instruction at a time (`CFG/Instruction.lean`, the VM's
`Thread.step`) are related to a machine one instruction at a time. Which machine is a parameter
(`InstrMachine`): the bare machine (`Lift/BareMachine.lean`, `bareMachine`) and a LinuxUser
process's engine on a `run` decision (`LinuxUserProofs/Lift/Engine.lean`) are its instances, and
every definition and rule here holds for both. The rules for a block's instructions are also
generic in its labels (`Label`, each taking `signature` arguments) and in what a state after the
block's last instruction is (`Reach`): the VM's functions, whose labels are targets, instantiate
them with `ReachedV` (`VM/Reach.lean`).

- **The machine** (`InstrMachine σ`): what holds of its state at every instruction boundary of a
  program whose code is `code` besides RIP, the registers and the code (`Ready code`), and what it
  is to run one instruction from a state to states a predicate holds of (`Step`). An instruction's
  run with its effect is `InstrMachine.RunsEffect`: from a state at the instruction where its
  precondition and its write guard hold, the machine runs it to states ready at a boundary, with
  the code in memory, the effect up to the repeat flag (`Effect.Holds` between the states with it
  cleared, `clearRep`: a `rep` string instruction run one iteration a step leaves it set between
  iterations), and the memory of the start with the effect's writes applied. Each machine proves
  it from the library's theorems for the instruction (on the bare machine its `InstrSpec`, where
  the flag is always clear). The rules read registers and outputs of the states with the flag
  cleared alike (`Reg.read_clearRep`, `At.to_clearRep`, `InstrFacts.effect_clearRep`).
- **One instruction inside a block.** `InstrStepOn M ρ p ib ops ρ' p'`: from every state at the
  boundary `p` related by the register map `ρ` (`InstrStart`), the instruction's code `ib` there,
  if its operations `ops` are not stuck the machine runs it to states at the boundary `p'`, related
  by `ρ'` to the values and the store after the operations. `InstrInsideOn` is the same after the
  operations that computed some of the instruction's outputs. The rules, one per operation, with
  side conditions decided on literals (`Lift/Lockstep.lean`): `InstrInsideOn.out`, `.fresh`,
  `.exec`, and `InstrStepOn.ofInside`.
- **A block's last instruction.** `InstrLast M code blockCode Reach ρ p bytes tail`: from every
  state at the boundary `p`, if the rest of the block `tail` (the instruction's operations and the
  block's terminator) is not stuck, the machine runs the instruction to states that `Reach` holds
  of with the block's transfer. `Reach` depends on the transfer: a transfer to the kernel need not
  leave the machine at an instruction boundary. `InstrTail M code Reach ρ p tail` is the end of a
  block after its last instruction at the instruction's target `p`, with no machine step: what a
  rule asks of `Reach` at the target. The rules: `InstrLast.ofInside`, `InstrLastInside.out`,
  `.fresh`; the last instruction's `exec` and the rest of the block (`InstrLastInside.execWith`,
  the machine's run of it, with any rest; `.exec`, the rest an `InstrTail` at its target, its
  end for a fall-through, a call's or a jump's target, an indirect one's fixed by its precondition,
  `GoesTo`; `.retWith`, a return; `.execBrWith`, a branch on one of its outputs: a `rep` string
  instruction one iteration per step, a block with a back edge to itself); a direct jump
  `InstrLast.jmpWith` and a conditional branch `InstrLast.jccWith`, each to `InstrTail`s at its
  targets; a jump or a call at its target, `InstrTail.brWith`, `InstrTail.callWith`; and an
  instruction that is not lifted, `InstrLast.cut`.
- **A block as its instructions** (`InstrsOn σ Label signature n`): each instruction's register
  map, address, code and operations, the last one's with the rest of the body; the VM's certificate
  puts them in lockstep (`VM.BlockLockstep`, `VM/Instrs.lean`).

A lifted program's certificate discharges the rules' side conditions on literals with
`kernel_decide` and `kernel_rfl` and writes its register maps `rmap%[…]` (`Lift/Literal.lean`), so
that the kernel alone evaluates them.
-/

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

variable {σ : Type}

/-- A machine the lifted IR's instructions are proved against, one at a time: what holds of its
state at every instruction boundary of a program whose code is `code` besides RIP, the registers,
the memory and the code being in memory (`Ready code`), and what it is for the machine to run one
instruction of a block whose code is `c` from `t` to states that `Q` holds of (`Step c t Q`; on a
machine that takes decisions, for every decision). -/
structure InstrMachine (σ : Type) where
  /-- What holds at every instruction boundary of a program whose code is `code`, besides RIP,
  the registers and the code being in memory (a LinuxUser process's: the repeat flag set only at
  one of the program's `rep` string instructions). -/
  Ready : CodeMap → X86.State σ → Prop
  /-- The machine runs one instruction of the block's code `c` from `t` to states `Q` holds of. -/
  Step : CodeMap → X86.State σ → (X86.State σ → Prop) → Prop
  /-- A run to states one predicate holds of is a run to states a weaker one holds of. -/
  mono : ∀ {c : CodeMap} {t : X86.State σ} {Q Q' : X86.State σ → Prop},
    Step c t Q → (∀ u, Q u → Q' u) → Step c t Q'

section Defs

variable [PhysicalMemory σ] [MemoryLayout σ] [WriteGuard σ] (M : InstrMachine σ)
  (code blockCode : CodeMap) {n m : Nat}

/-- The machine runs the instruction at `p` of code `ib` with precondition `pre` and effect `e`,
whose operands are the registers `L`: from every state at `p` ready at a boundary, with the
program's code `code` in memory and `ib` part of the block's code `blockCode`, where `pre` holds at
the state and at the instruction state of `L`, and the effect's writes are allowed
(`WriteGuard`), it runs the instruction to states ready at a boundary, with the code in memory,
the effect up to the repeat flag (`Effect.Holds` between the states with it cleared, `clearRep`:
a `rep` string instruction run one iteration at a time leaves it set between iterations; every
other instruction finds and leaves it clear), and the memory of the start with the effect's writes
applied. -/
def InstrMachine.RunsEffect (p : BitVec 64) (ib : List UInt8) (L : List Reg)
    (pre : X86.State σ → Prop) (e : X86.State σ → Effect) : Prop :=
  ∀ t : X86.State σ, t.RIP = p → M.Ready code t → CodeIn code t →
    (∀ x ∈ codeRange p ib, x ∈ blockCode) → (∀ x ∈ blockCode, x ∈ code) →
    pre t → pre (stateOf p (entriesOf L t) t.external) →
    WriteGuard.WritesOk code (e t).components t.external →
      M.Step blockCode t fun u => M.Ready code u ∧ CodeIn code u ∧
        (e t).Holds (clearRep t) (clearRep u) ∧ u.external = (applyWrites t (e t).writes).external

/-- A state `t` at the boundary `p` of a block whose code `blockCode` lies in the program's `code`,
with the values `regs` in scope related by `ρ`, the store `mem` its memory, ready at a boundary,
with the code in memory, and the code left, `bytes` at `p`, part of the block's. -/
structure InstrStart (ρ : RegMap) (p : BitVec 64) (bytes : List UInt8) (regs : Values Value n)
    (mem : σ) (t : X86.State σ) : Prop where
  rip : t.RIP = p
  related : At ρ regs t
  store : mem = t.external
  ready : M.Ready code t
  codeIn : CodeIn code t
  bytesIn : ∀ x ∈ codeRange p bytes, x ∈ blockCode
  blockIn : ∀ x ∈ blockCode, x ∈ code

/-- One instruction of a block, in lockstep: from every state at the boundary `p` related by `ρ`
to the values in scope, with the instruction's code `ib` and the code `bytes` after it there, if
the instruction's operations `ops` are not stuck the machine runs the instruction to states at the
boundary `p'`, related by `ρ'` to the values and the store after the operations, with `bytes`
there. -/
structure InstrStepOn (ρ : RegMap) (p : BitVec 64) (ib : List UInt8) (ops : Ops (OpOn σ) n m)
    (ρ' : RegMap) (p' : BitVec 64) : Prop where
  run : ∀ (bytes : List UInt8) (regs : Values Value n) (mem : σ) (t : X86.State σ),
    InstrStart M code blockCode ρ p (ib ++ bytes) regs mem t →
    ∀ (regs' : Values Value m) (mem' : σ),
      ops.eval (dialect code) regs mem = some (regs', mem') →
      M.Step blockCode t (InstrStart M code blockCode ρ' p' bytes regs' mem')

/-- `InstrStepOn` inside an instruction with effect `e`, after the operations that computed its
outputs `outs` (each output and the index of the value holding it). -/
structure InstrInsideOn (ρ : RegMap) (e : X86.State σ → Effect) (cs : List Component)
    (outs : List (EffectPart × Nat)) (p : BitVec 64) (ib : List UInt8) (ops : Ops (OpOn σ) n m)
    (ρ' : RegMap) (p' : BitVec 64) : Prop where
  run : ∀ (bytes : List UInt8) (regs : Values Value n) (mem : σ) (t : X86.State σ),
    InstrStart M code blockCode ρ p (ib ++ bytes) regs mem t →
    (∀ oj ∈ outs, EffectPart.Valid e cs oj.1 ∧ ∃ h : oj.2 < n, regs[oj.2] = oj.1.value (e t) t) →
    ∀ (regs' : Values Value m) (mem' : σ),
      ops.eval (dialect code) regs mem = some (regs', mem') →
      M.Step blockCode t (InstrStart M code blockCode ρ' p' bytes regs' mem')

variable {Label : Type} {signature : Label → Nat}
  (Reach : X86.State σ → Transfer Value σ Label signature Reg.count → Prop)

/-- A block's last instruction, at the boundary `p` with its code `bytes` there, and the rest of
the block `tail` (the instruction's operations and the block's terminator, or a cut), for blocks
whose labels are `Label` and take `signature` arguments: from every state at `p` related by `ρ`,
if `tail` is not stuck the machine runs the instruction to states that `Reach` holds of with
`tail`'s transfer. `Reach` says what a state where a transfer leaves the machine is (a lifted
function's `ReachedV`: ready at a boundary, with the code in memory, where the transfer goes); it
depends on the transfer, so a transfer to the kernel can leave the machine somewhere that is not an
instruction boundary. -/
structure InstrLast (ρ : RegMap) (p : BitVec 64) (bytes : List UInt8)
    (tail : Block (OpOn σ) Label signature Reg.count n) : Prop where
  run : ∀ (regs : Values Value n) (mem : σ) (t : X86.State σ),
    InstrStart M code blockCode ρ p bytes regs mem t →
    tail.eval (dialect code) regs mem ≠ .stuck →
      M.Step blockCode t fun u => Reach u (tail.eval (dialect code) regs mem)

/-- `InstrLast` inside the last instruction, with effect `e`, after the operations that computed
its outputs `outs`. -/
structure InstrLastInside (ρ : RegMap) (e : X86.State σ → Effect) (cs : List Component)
    (outs : List (EffectPart × Nat)) (p : BitVec 64) (bytes : List UInt8)
    (tail : Block (OpOn σ) Label signature Reg.count n) : Prop where
  run : ∀ (regs : Values Value n) (mem : σ) (t : X86.State σ),
    InstrStart M code blockCode ρ p bytes regs mem t →
    (∀ oj ∈ outs, EffectPart.Valid e cs oj.1 ∧ ∃ h : oj.2 < n, regs[oj.2] = oj.1.value (e t) t) →
    tail.eval (dialect code) regs mem ≠ .stuck →
      M.Step blockCode t fun u => Reach u (tail.eval (dialect code) regs mem)

/-- The end of a block after its last instruction, at the target `p` of that instruction: from
every state at `p` related by `ρ` to the values in scope, ready at a boundary with the code in
memory, if the rest of the block `tail` (operations that run no instruction, and the terminator) is
not stuck from them and the state's memory, `Reach` holds of the state with its transfer. No
machine step: the block's last instruction has run. This is what a rule for the last instruction
asks at its target. -/
def InstrTail (ρ : RegMap) (p : BitVec 64)
    (tail : Block (OpOn σ) Label signature Reg.count n) : Prop :=
  ∀ (regs : Values Value n) (t : X86.State σ), t.RIP = p → At ρ regs t → M.Ready code t →
    CodeIn code t → tail.eval (dialect code) regs t.external ≠ .stuck →
      Reach t (tail.eval (dialect code) regs t.external)

end Defs

/-! ## Up to the repeat flag -/

section ClearRep

variable [PhysicalMemory σ]

/-- A register reads the same with the repeat flag cleared. -/
@[simp] theorem Reg.read_clearRep (r : Reg) (t : X86.State σ) : r.read (clearRep t) = r.read t := by
  cases r <;> rfl

omit [PhysicalMemory σ] in
/-- An output of an effect reads the same from a state with the repeat flag cleared. -/
theorem EffectPart.value_clearRep (o : EffectPart) (E : Effect) (t : X86.State σ) :
    o.value E (clearRep t) = o.value E t := by
  cases o <;> rfl

/-- The relation at a boundary does not read the repeat flag. -/
theorem At.to_clearRep {ρ : RegMap} {n : Nat} {regs : Values Value n} {t : X86.State σ}
    (h : At ρ regs t) : At ρ regs (clearRep t) := fun i j hj =>
  let ⟨hjn, hval⟩ := h i j hj
  ⟨hjn, Reg.slotMatches_of_read_eq hval fun r => Reg.read_clearRep r t⟩

/-- The relation at a boundary of a state with the repeat flag cleared is the state's. -/
theorem At.of_clearRep {ρ : RegMap} {n : Nat} {regs : Values Value n} {t : X86.State σ}
    (h : At ρ regs (clearRep t)) : At ρ regs t := fun i j hj =>
  let ⟨hjn, hval⟩ := h i j hj
  ⟨hjn, Reg.slotMatches_of_read_eq hval fun r => (Reg.read_clearRep r t).symm⟩

/-- An instruction's effect, which reads registers and memory (`InstrFacts`), does not read the
repeat flag. -/
theorem InstrFacts.effect_clearRep {p : BitVec 64} {pre : X86.State σ → Prop}
    {e : X86.State σ → Effect} {R : List Reg} {F : List StatusFlag} {cs : List Component}
    (facts : InstrFacts p pre e R F cs) (t : X86.State σ) : e (clearRep t) = e t := by
  rw [facts.reads (clearRep t), facts.reads t]
  simp only [entriesOf, Reg.read_clearRep, clearRep_external]

end ClearRep

/-! ## Instructions inside a block -/

section Inside

variable [PhysicalMemory σ] [MemoryLayout σ] [WriteGuard σ] {M : InstrMachine σ}
  {code blockCode : CodeMap} {n m : Nat}

omit [MemoryLayout σ] in
/-- An instruction's `exec` operation that is not stuck: its precondition holds at the instruction
state of its operands. -/
theorem exec_pre_stateOf {ρ : RegMap} {p : BitVec 64} {pre : X86.State σ → Prop}
    {e : X86.State σ → Effect} {L : List Reg} {args : Vector (Fin n) L.length}
    (hargs : operandsOk ρ L args = true) {regs : Values Value n} {t : X86.State σ}
    (hat : At ρ regs t) {v : Value} {mem' : σ}
    (heval : (OpOn.exec p pre e L).eval code (regs.select args) t.external = some (v, mem')) :
    pre (stateOf p (entriesOf L t) t.external) := by
  simp only [OpOn.eval] at heval
  split at heval
  · rename_i hguard
    rw [show Op.state p L (regs.select args) t.external = stateOf p (entriesOf L t) t.external
      from state_operands hargs hat p] at hguard
    exact hguard.1
  · cases heval

/-- An instruction, from its first operation: `InstrInsideOn` with no output computed yet. -/
theorem InstrStepOn.ofInside {ρ ρ' : RegMap} {e : X86.State σ → Effect} {cs : List Component}
    {p p' : BitVec 64} {ib : List UInt8} {ops : Ops (OpOn σ) n m}
    (h : InstrInsideOn M code blockCode ρ e cs [] p ib ops ρ' p') :
    InstrStepOn M code blockCode ρ p ib ops ρ' p' where
  run bytes regs mem t start :=
    h.run bytes regs mem t start (fun _ h => absurd h List.not_mem_nil)

/-- An operation in front of the rest of an instruction with effect `e` that computes the effect's
output `o` at the machine state, the store unchanged (`InstrInsideOn.out`,
`InstrInsideOn.fresh`). -/
theorem InstrInsideOn.push {ρ ρ' : RegMap} {e : X86.State σ → Effect} {cs : List Component}
    {outs : List (EffectPart × Nat)} {p p' : BitVec 64} {ib : List UInt8} {arity : Nat}
    {op : OpOn σ arity} {args : Vector (Fin n) arity} {o : EffectPart}
    (valid : EffectPart.Valid e cs o)
    (hval : ∀ bytes regs mem t, InstrStart M code blockCode ρ p (ib ++ bytes) regs mem t →
      (dialect code).eval op (regs.select args) mem = some (o.value (e t) t, mem))
    {ops : Ops (OpOn σ) (n + 1) m}
    (rest : InstrInsideOn M code blockCode ρ e cs (outs ++ [(o, n)]) p ib ops ρ' p') :
    InstrInsideOn M code blockCode ρ e cs outs p ib (.letOp op args ops) ρ' p' where
  run bytes regs mem t start houts regs' mem' heval := by
    simp only [Ops.eval, hval bytes regs mem t start] at heval
    refine rest.run bytes _ mem t ⟨start.rip, start.related.push _, start.store, start.ready,
      start.codeIn, start.bytesIn, start.blockIn⟩ ?_ regs' mem' heval
    intro oj hoj
    rcases List.mem_append.mp hoj with hoj | hoj
    · obtain ⟨hv, hjn, hj⟩ := houts oj hoj
      exact ⟨hv, Nat.lt_succ_of_lt hjn, by rw [Vector.getElem_push_lt hjn]; exact hj⟩
    · obtain rfl := List.mem_singleton.mp hoj
      exact ⟨valid, Nat.lt_succ_self n, by simp⟩

/-- An `out` operation in front of the rest of an instruction: output `o` of the instruction's
effect, from operands holding the registers it depends on. -/
theorem InstrInsideOn.out {ρ ρ' : RegMap} {p p' : BitVec 64} {ib : List UInt8}
    {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {R : List Reg} {F : List StatusFlag}
    {cs : List Component} {outs : List (EffectPart × Nat)}
    (facts : InstrFacts p pre e R F cs) (o : EffectPart) (valid : EffectPart.Valid e cs o)
    (hsets : o.isFlag = true → R.any Reg.isFlag = false → ∀ s, (e s).flags.isSome = true)
    {args : Vector (Fin n) (o.reads R F).length} (hargs : operandsOk ρ (o.reads R F) args = true)
    {ops : Ops (OpOn σ) (n + 1) m}
    (rest : InstrInsideOn M code blockCode ρ e cs (outs ++ [(o, n)]) p ib ops ρ' p') :
    InstrInsideOn M code blockCode ρ e cs outs p ib (.letOp (.out p e (o.reads R F) o) args ops)
      ρ' p' :=
  InstrInsideOn.push valid (fun bytes regs mem t start => by
    rw [dialect_eval, start.store]
    simp only [OpOn.eval, state_operands hargs start.related p,
      EffectPart.value_congr facts.isLocal facts.reads facts.closed facts.params o hsets t]) rest

/-- An `out` operation of a flag that an instruction reading the flags sets without reading them
but its parameter's, in front of the rest of the instruction. -/
theorem InstrInsideOn.fresh {ρ ρ' : RegMap} {p p' : BitVec 64} {ib : List UInt8}
    {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {R : List Reg} {F : List StatusFlag}
    {cs : List Component} {outs : List (EffectPart × Nat)}
    (facts : InstrFacts p pre e R F cs) (f : StatusFlag)
    (valid : EffectPart.Valid e cs (.flag f)) (fresh : FlagFresh F e f)
    (hR : R.any Reg.isFlag = true) {args : Vector (Fin n) (Reg.operands R F).length}
    (hargs : operandsOk ρ (Reg.operands R F) args = true)
    {ops : Ops (OpOn σ) (n + 1) m}
    (rest : InstrInsideOn M code blockCode ρ e cs (outs ++ [(.flag f, n)]) p ib ops ρ' p') :
    InstrInsideOn M code blockCode ρ e cs outs p ib
      (.letOp (.out p e (Reg.operands R F) (.flag f)) args ops) ρ' p' :=
  InstrInsideOn.push valid (fun bytes regs mem t start => by
    rw [dialect_eval, start.store]
    simp only [OpOn.eval, state_operands hargs start.related p,
      EffectPart.value_fresh facts.reads facts.closed facts.params hR fresh t]) rest

/-- An instruction's `exec` operation that is not stuck, at a state related to the values in
scope, and the machine's run of the instruction (`RunsEffect`): the machine runs to states ready
at a boundary, with the code in memory, whose memory is the operation's store and whose RIP is the
effect's, related by the register map after the instruction to the values in scope with the
operation's. -/
theorem exec_step {ρ ρ' : RegMap} {p : BitVec 64} {ib : List UInt8}
    {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {R : List Reg} {F : List StatusFlag}
    {cs : List Component} {outs : List (EffectPart × Nat)}
    (facts : InstrFacts p pre e R F cs)
    (run : M.RunsEffect code blockCode p ib (Reg.operands R F) pre e)
    {args : Vector (Fin n) (Reg.operands R F).length}
    (hargs : operandsOk ρ (Reg.operands R F) args = true) (remap : remapOk ρ outs cs ρ' = true)
    {regs : Values Value n} {t : X86.State σ} (hrip : t.RIP = p) (hat : At ρ regs t)
    (hready : M.Ready code t) (hcode : CodeIn code t) (hib : ∀ x ∈ codeRange p ib, x ∈ blockCode)
    (hblock : ∀ x ∈ blockCode, x ∈ code)
    (houts : ∀ oj ∈ outs,
      EffectPart.Valid e cs oj.1 ∧ ∃ h : oj.2 < n, regs[oj.2] = oj.1.value (e t) t)
    {v : Value} {mem' : σ}
    (heval : (OpOn.exec p pre e (Reg.operands R F)).eval code (regs.select args) t.external =
      some (v, mem')) :
    pre t ∧ M.Step blockCode t fun u => M.Ready code u ∧ CodeIn code u ∧ u.external = mem' ∧
      u.RIP = (e t).rip ∧ At ρ' (regs.push v) u := by
  have he := facts.effect_clearRep t
  obtain ⟨-, hok, hmem, hrel⟩ := exec_holds facts hargs (remapOk_spec remap)
    (t := clearRep t) hrip hat.to_clearRep (fun oj hoj => by
      rw [he, EffectPart.value_clearRep]
      exact houts oj hoj) heval
  rw [he] at hok hmem hrel
  have hpre' := exec_pre_stateOf hargs hat heval
  have hpre := facts.pre t hrip hpre'
  refine ⟨hpre, M.mono (run t hrip hready hcode hib hblock hpre hpre' hok) ?_⟩
  rintro u ⟨hready', hcode', hholds, hext⟩
  refine ⟨hready', hcode', ?_, hholds.rip, At.of_clearRep (hrel _ hholds)⟩
  rw [hext, hmem]
  exact applyWrites_external_congr (show t.external = (clearRep t).external from rfl) _

/-- An instruction's `exec` operation, its last, and the machine's run of it: to the next
boundary `p'`, its end, with the register map after it. -/
theorem InstrInsideOn.exec {ρ ρ' : RegMap} {p p' : BitVec 64} {ib : List UInt8}
    {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {R : List Reg} {F : List StatusFlag}
    {cs : List Component} {outs : List (EffectPart × Nat)}
    (facts : InstrFacts p pre e R F cs)
    (run : M.RunsEffect code blockCode p ib (Reg.operands R F) pre e)
    (hrip : ∀ s, pre s → (e s).rip = p') (next : p + BitVec.ofNat 64 ib.length = p')
    {args : Vector (Fin n) (Reg.operands R F).length}
    (hargs : operandsOk ρ (Reg.operands R F) args = true) (remap : remapOk ρ outs cs ρ' = true) :
    InstrInsideOn M code blockCode ρ e cs outs p ib
      (.letOp (.exec p pre e (Reg.operands R F)) args .nil : Ops (OpOn σ) n (n + 1)) ρ' p' where
  run bytes regs mem t start houts regs' mem' heval := by
    have hcodes := start.bytesIn
    rw [codeRange_append, next] at hcodes
    have hib : ∀ x ∈ codeRange p ib, x ∈ blockCode :=
      fun x hx => hcodes x (List.mem_append_left _ hx)
    have hbytes : ∀ x ∈ codeRange p' bytes, x ∈ blockCode :=
      fun x hx => hcodes x (List.mem_append_right _ hx)
    cases hex : (OpOn.exec p pre e (Reg.operands R F)).eval code (regs.select args) mem with
    | none => simp [Ops.eval, hex] at heval
    | some vm =>
      obtain ⟨v, mem₁⟩ := vm
      simp only [Ops.eval, dialect_eval, hex, Option.some.injEq, Prod.mk.injEq] at heval
      obtain ⟨rfl, rfl⟩ := heval
      rw [start.store] at hex
      obtain ⟨hpre, hstep⟩ := exec_step facts run hargs remap start.rip start.related start.ready
        start.codeIn hib start.blockIn houts hex
      refine M.mono hstep ?_
      rintro u ⟨hready', hcode', hext, hrip', hat'⟩
      exact ⟨hrip'.trans (hrip t hpre), hat', hext.symm, hready', hcode', hbytes, start.blockIn⟩

end Inside

/-! ## A block's last instruction

The rules hold for any labels, signature and reach predicate `Reach`. A rule that ends the block
with a particular transfer takes, as a hypothesis, what `Reach` asks of a state at the transfer's
target (an `InstrTail`, or for a return the state the return leaves); the machine's run of the
instruction is proved here once (`InstrLastInside.execWith`, `InstrLast.jmpWith`,
`InstrLast.jccWith`). -/

section Last

variable [PhysicalMemory σ] [MemoryLayout σ] [WriteGuard σ] {M : InstrMachine σ}
  {code blockCode : CodeMap} {Label : Type} {signature : Label → Nat}
  {Reach : X86.State σ → Transfer Value σ Label signature Reg.count → Prop} {n : Nat}

/-- The last instruction, from its first operation: `InstrLastInside` with no output computed
yet. -/
theorem InstrLast.ofInside {ρ : RegMap} {e : X86.State σ → Effect} {cs : List Component}
    {p : BitVec 64} {bytes : List UInt8} {tail : Block (OpOn σ) Label signature Reg.count n}
    (h : InstrLastInside M code blockCode Reach ρ e cs [] p bytes tail) :
    InstrLast M code blockCode Reach ρ p bytes tail where
  run regs mem t start hns := h.run regs mem t start (fun _ h => absurd h List.not_mem_nil) hns

/-- An operation in front of the rest of the last instruction with effect `e` that computes the
effect's output `o` at the machine state, the store unchanged. -/
theorem InstrLastInside.push {ρ : RegMap} {e : X86.State σ → Effect} {cs : List Component}
    {outs : List (EffectPart × Nat)} {p : BitVec 64} {bytes : List UInt8} {arity : Nat}
    {op : OpOn σ arity} {args : Vector (Fin n) arity} {o : EffectPart}
    (valid : EffectPart.Valid e cs o)
    (hval : ∀ regs mem t, InstrStart M code blockCode ρ p bytes regs mem t →
      (dialect code).eval op (regs.select args) mem = some (o.value (e t) t, mem))
    {tail : Block (OpOn σ) Label signature Reg.count (n + 1)}
    (rest : InstrLastInside M code blockCode Reach ρ e cs (outs ++ [(o, n)]) p bytes tail) :
    InstrLastInside M code blockCode Reach ρ e cs outs p bytes (.letOp op args tail) where
  run regs mem t start houts hns := by
    have heval : (Block.letOp op args tail : Block (OpOn σ) Label signature Reg.count n).eval
        (dialect code) regs mem = tail.eval (dialect code) (regs.push (o.value (e t) t)) mem := by
      simp only [Block.eval, hval regs mem t start]
    rw [heval] at hns ⊢
    refine rest.run _ mem t ⟨start.rip, start.related.push _, start.store, start.ready,
      start.codeIn, start.bytesIn, start.blockIn⟩ ?_ hns
    intro oj hoj
    rcases List.mem_append.mp hoj with hoj | hoj
    · obtain ⟨hv, hjn, hj⟩ := houts oj hoj
      exact ⟨hv, Nat.lt_succ_of_lt hjn, by rw [Vector.getElem_push_lt hjn]; exact hj⟩
    · obtain rfl := List.mem_singleton.mp hoj
      exact ⟨valid, Nat.lt_succ_self n, by simp⟩

/-- An `out` operation in front of the rest of the last instruction (`InstrInsideOn.out`). -/
theorem InstrLastInside.out {ρ : RegMap} {p : BitVec 64} {bytes : List UInt8}
    {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {R : List Reg} {F : List StatusFlag}
    {cs : List Component} {outs : List (EffectPart × Nat)}
    (facts : InstrFacts p pre e R F cs) (o : EffectPart) (valid : EffectPart.Valid e cs o)
    (hsets : o.isFlag = true → R.any Reg.isFlag = false → ∀ s, (e s).flags.isSome = true)
    {args : Vector (Fin n) (o.reads R F).length} (hargs : operandsOk ρ (o.reads R F) args = true)
    {tail : Block (OpOn σ) Label signature Reg.count (n + 1)}
    (rest : InstrLastInside M code blockCode Reach ρ e cs (outs ++ [(o, n)]) p bytes tail) :
    InstrLastInside M code blockCode Reach ρ e cs outs p bytes
      (.letOp (.out p e (o.reads R F) o) args tail) :=
  InstrLastInside.push valid (fun regs mem t start => by
    rw [dialect_eval, start.store]
    simp only [OpOn.eval, state_operands hargs start.related p,
      EffectPart.value_congr facts.isLocal facts.reads facts.closed facts.params o hsets t]) rest

/-- An `out` operation of a flag the last instruction sets without reading the flags but its
parameter's (`InstrInsideOn.fresh`). -/
theorem InstrLastInside.fresh {ρ : RegMap} {p : BitVec 64} {bytes : List UInt8}
    {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {R : List Reg} {F : List StatusFlag}
    {cs : List Component} {outs : List (EffectPart × Nat)}
    (facts : InstrFacts p pre e R F cs) (f : StatusFlag)
    (valid : EffectPart.Valid e cs (.flag f)) (fresh : FlagFresh F e f)
    (hR : R.any Reg.isFlag = true) {args : Vector (Fin n) (Reg.operands R F).length}
    (hargs : operandsOk ρ (Reg.operands R F) args = true)
    {tail : Block (OpOn σ) Label signature Reg.count (n + 1)}
    (rest : InstrLastInside M code blockCode Reach ρ e cs (outs ++ [(.flag f, n)]) p bytes tail) :
    InstrLastInside M code blockCode Reach ρ e cs outs p bytes
      (.letOp (.out p e (Reg.operands R F) (.flag f)) args tail) :=
  InstrLastInside.push valid (fun regs mem t start => by
    rw [dialect_eval, start.store]
    simp only [OpOn.eval, state_operands hargs start.related p,
      EffectPart.value_fresh facts.reads facts.closed facts.params hR fresh t]) rest

/-- The last instruction's `exec` operation, the machine's run of it, and the rest of the block
`tail` after it: the machine runs to states ready at a boundary, with the code in memory, whose
memory is the operation's store and whose RIP is the effect's, related by the register map after
the instruction to the values in scope with the operation's; `rest` says that `Reach` holds there,
from what is known of the instruction's start state `t` (its precondition, the outputs computed
before the `exec`) and of the state `u` it runs to. Every rule for a last instruction that ends in
an `exec` is this one with the machine's run proved here. -/
theorem InstrLastInside.execWith {ρ ρ' : RegMap} {p : BitVec 64} {ib : List UInt8}
    {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {R : List Reg} {F : List StatusFlag}
    {cs : List Component} {outs : List (EffectPart × Nat)}
    (facts : InstrFacts p pre e R F cs)
    (run : M.RunsEffect code blockCode p ib (Reg.operands R F) pre e)
    {args : Vector (Fin n) (Reg.operands R F).length}
    (hargs : operandsOk ρ (Reg.operands R F) args = true) (remap : remapOk ρ outs cs ρ' = true)
    {tail : Block (OpOn σ) Label signature Reg.count (n + 1)}
    (rest : ∀ (regs : Values Value n) (v : Value) (t u : X86.State σ), pre t →
      (∀ oj ∈ outs, EffectPart.Valid e cs oj.1 ∧ ∃ h : oj.2 < n, regs[oj.2] = oj.1.value (e t) t) →
      u.RIP = (e t).rip → At ρ' (regs.push v) u → M.Ready code u → CodeIn code u →
      tail.eval (dialect code) (regs.push v) u.external ≠ .stuck →
        Reach u (tail.eval (dialect code) (regs.push v) u.external)) :
    InstrLastInside M code blockCode Reach ρ e cs outs p ib
      (.letOp (.exec p pre e (Reg.operands R F)) args tail) where
  run regs mem t start houts hns := by
    cases hex : (OpOn.exec p pre e (Reg.operands R F)).eval code (regs.select args) mem with
    | none =>
      exact absurd (by simp only [Block.eval, dialect_eval, hex]) hns
    | some vm =>
      obtain ⟨v, mem'⟩ := vm
      have heval : (Block.letOp (.exec p pre e (Reg.operands R F)) args tail :
          Block (OpOn σ) Label signature Reg.count n).eval (dialect code) regs mem =
          tail.eval (dialect code) (regs.push v) mem' := by
        simp only [Block.eval, dialect_eval, hex]
      rw [heval] at hns ⊢
      rw [start.store] at hex
      obtain ⟨hpre, hstep⟩ := exec_step facts run hargs remap start.rip start.related start.ready
        start.codeIn start.bytesIn start.blockIn houts hex
      refine M.mono hstep ?_
      rintro u ⟨hready', hcode', hext, hrip', hat'⟩
      rw [← hext] at hns ⊢
      exact rest regs v t u hpre houts hrip' hat' hready' hcode' hns

/-- The last instruction's `exec` operation, the machine's run of it, and the end of the block
from the boundary `p'` it goes to (its end for a fall-through, a call's or a jump's target, which
an indirect one's precondition fixes, `GoesTo`), with the register map after the instruction. -/
theorem InstrLastInside.exec {ρ ρ' : RegMap} {p p' : BitVec 64} {ib : List UInt8}
    {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {R : List Reg} {F : List StatusFlag}
    {cs : List Component} {outs : List (EffectPart × Nat)}
    (facts : InstrFacts p pre e R F cs)
    (run : M.RunsEffect code blockCode p ib (Reg.operands R F) pre e)
    (hrip : ∀ s, pre s → (e s).rip = p')
    {args : Vector (Fin n) (Reg.operands R F).length}
    (hargs : operandsOk ρ (Reg.operands R F) args = true) (remap : remapOk ρ outs cs ρ' = true)
    {tail : Block (OpOn σ) Label signature Reg.count (n + 1)}
    (rest : InstrTail M code Reach ρ' p' tail) :
    InstrLastInside M code blockCode Reach ρ e cs outs p ib
      (.letOp (.exec p pre e (Reg.operands R F)) args tail) :=
  InstrLastInside.execWith facts run hargs remap fun _ _ t u hpre _ hrip' hat hready hcode hns =>
    rest _ u (hrip'.trans (hrip t hpre)) hat hready hcode hns

/-- The last instruction ending the block with a return (`ret`): its `exec` operation, the
machine's run of it, and the block's `ret` of the values `rets`, tagged with the instruction's next
RIP (its `target` output, the value `jt`). `hreach` is what `Reach` asks of the return: at every
state ready at a boundary, with the code in memory, related by the register map after the
instruction to the values in scope, the return of `rets` tagged with RIP, the state's memory its
store. -/
theorem InstrLastInside.retWith {ρ ρ' : RegMap} {p : BitVec 64} {ib : List UInt8}
    {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {R : List Reg} {F : List StatusFlag}
    {cs : List Component} {outs : List (EffectPart × Nat)} {jt : Nat}
    (facts : InstrFacts p pre e R F cs)
    (run : M.RunsEffect code blockCode p ib (Reg.operands R F) pre e)
    (htarget : (EffectPart.target, jt) ∈ outs) {args : Vector (Fin n) (Reg.operands R F).length}
    (hargs : operandsOk ρ (Reg.operands R F) args = true) (remap : remapOk ρ outs cs ρ' = true)
    (hjt : jt < n + 1) {rets : Vector (Fin (n + 1)) Reg.count}
    (hreach : ∀ (vals : Values Value (n + 1)) (u : X86.State σ), At ρ' vals u → M.Ready code u →
      CodeIn code u → Reach u (.returned ⟨vals.select rets, some ⟨64, u.RIP⟩, u.external⟩)) :
    InstrLastInside M code blockCode Reach ρ e cs outs p ib
      (.letOp (.exec p pre e (Reg.operands R F)) args
        (.terminate (.ret rets (some ⟨jt, hjt⟩)))) :=
  InstrLastInside.execWith facts run hargs remap
    fun regs v t u _ houts hrip hat hready hcode _ => by
    obtain ⟨-, hjn, hj⟩ := houts _ htarget
    have htag : (regs.push v)[jt] = ⟨64, u.RIP⟩ := by
      rw [Vector.getElem_push_lt hjn, hj, hrip]
      rfl
    have heval : (Block.terminate (.ret rets (some ⟨jt, hjt⟩)) :
        Block (OpOn σ) Label signature Reg.count (n + 1)).eval (dialect code) (regs.push v)
          u.external =
        .returned ⟨Values.select (regs.push v) rets, some ⟨64, u.RIP⟩, u.external⟩ := by
      rw [← htag]
      rfl
    rw [heval]
    exact hreach _ u hat hready hcode

/-- The last instruction's `exec` operation followed by a branch on one of its outputs `o` (held by
the value `jc`, computed before the `exec`): the machine's run of the instruction goes to `taken`
or to `fall` as the operation `f` of `o` says, and the block to label `lt` or `lf`, each an end of
the block at its target (`htaken`, `hfall`). A `rep` string instruction lifted one iteration per
step is such a block, with a back edge to itself: one iteration, then a branch on RCX after it (`f`
of RCX's output: not zero), its effect's next RIP the instruction while RCX is not zero, else past
it. -/
theorem InstrLastInside.execBrWith {ρ ρ' : RegMap} {p : BitVec 64} {ib : List UInt8}
    {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {R : List Reg} {F : List StatusFlag}
    {cs : List Component} {outs : List (EffectPart × Nat)} {o : EffectPart} {jc : Nat}
    {f : Vector Value 1 → Value}
    (facts : InstrFacts p pre e R F cs)
    (run : M.RunsEffect code blockCode p ib (Reg.operands R F) pre e)
    (hjo : (o, jc) ∈ outs) {taken fall : BitVec 64}
    (hrip : ∀ s, pre s → (e s).rip = if (f #v[o.value (e s) s]).truth then taken else fall)
    {args : Vector (Fin n) (Reg.operands R F).length}
    (hargs : operandsOk ρ (Reg.operands R F) args = true) (remap : remapOk ρ outs cs ρ' = true)
    (hjc : jc < n + 1) {lt lf : Label} {targs : Vector (Fin (n + 2)) (signature lt)}
    {fargs : Vector (Fin (n + 2)) (signature lf)}
    (htaken : InstrTail M code Reach ρ' taken (.terminate (.br ⟨lt, targs⟩)))
    (hfall : InstrTail M code Reach ρ' fall (.terminate (.br ⟨lf, fargs⟩))) :
    InstrLastInside M code blockCode Reach ρ e cs outs p ib
      (.letOp (.exec p pre e (Reg.operands R F)) args
        (.letOp (.pure f) #v[⟨jc, hjc⟩]
          (.terminate (.condBr (Fin.last (n + 1)) ⟨lt, targs⟩ ⟨lf, fargs⟩)))) :=
  InstrLastInside.execWith facts run hargs remap
    fun regs v t u hpre houts hrip' hat hready hcode _ => by
    obtain ⟨-, hjn, hj⟩ := houts _ hjo
    have hsel : Values.select (regs.push v) #v[⟨jc, hjc⟩] = #v[o.value (e t) t] := by
      apply Vector.ext
      intro i hi
      obtain rfl : i = 0 := by omega
      simp [Values.select, Vector.getElem_push_lt hjn, hj]
    have hat' := hat.push (f #v[o.value (e t) t])
    have heval : (Block.letOp (.pure f) #v[⟨jc, hjc⟩]
        (.terminate (.condBr (Fin.last (n + 1)) ⟨lt, targs⟩ ⟨lf, fargs⟩)) :
          Block (OpOn σ) Label signature Reg.count (n + 1)).eval (dialect code) (regs.push v)
          u.external =
        if (f #v[o.value (e t) t]).truth then
          .jump ⟨lt, Values.select ((regs.push v).push (f #v[o.value (e t) t])) targs, u.external⟩
        else
          .jump ⟨lf, Values.select ((regs.push v).push (f #v[o.value (e t) t])) fargs,
            u.external⟩ := by
      have htruth : (dialect (σ := σ) code).truth
          ((regs.push v).push (f #v[o.value (e t) t]))[Fin.last (n + 1)] =
          (f #v[o.value (e t) t]).truth := by
        show Value.truth _ = _
        rw [show ((regs.push v).push (f #v[o.value (e t) t]))[Fin.last (n + 1)] =
          f #v[o.value (e t) t] from Vector.getElem_push_eq]
      simp only [Block.eval, dialect_eval]
      simp only [OpOn.eval, hsel, Terminator.eval, htruth]
      rfl
    rw [heval]
    rw [hrip t hpre] at hrip'
    split
    · rename_i hc
      simp only [hc, ↓reduceIte] at hrip'
      exact htaken _ u hrip' hat' hready hcode nofun
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at hrip'
      exact hfall _ u hrip' hat' hready hcode nofun

/-- A fall-through or a jump that ends the block, at its target `p`: what `Reach` asks of the jump
to `target` with the arguments `args` from every state at `p` related by `ρ`, ready at a boundary,
with the code in memory, the state's memory the store. -/
theorem InstrTail.brWith {ρ : RegMap} {p : BitVec 64} {target : Label}
    {args : Vector (Fin n) (signature target)}
    (h : ∀ (regs : Values Value n) (t : X86.State σ), t.RIP = p → At ρ regs t → M.Ready code t →
      CodeIn code t → Reach t (.jump ⟨target, regs.select args, t.external⟩)) :
    InstrTail M code Reach ρ p (.terminate (.br ⟨target, args⟩)) :=
  fun regs t hrip hat hready hcode _ => h regs t hrip hat hready hcode

/-- A call that ends the block, at the callee's entry `p` (after the call instruction): the return
address `ret` as a constant, and the IR's `call` of `callee` with the arguments `args`, resuming at
`cont` with no value kept, guarded by the return address. `h` is what `Reach` asks of the call from
every state at `p` related by `ρ`, ready at a boundary, with the code in memory: the callee's
location, the state's memory its store, and the frame of `cont` guarded by `ret`. -/
theorem InstrTail.callWith {ρ : RegMap} {p ret : BitVec 64} {callee cont : Label}
    {args : Vector (Fin (n + 1)) (signature callee)} (harity : Reg.count + 0 = signature cont)
    (h : ∀ (regs : Values Value n) (t : X86.State σ), t.RIP = p → At ρ regs t → M.Ready code t →
      CodeIn code t →
        Reach t (.call ⟨callee, Values.select (regs.push ⟨64, ret⟩) args, t.external⟩
          ⟨cont, #v[], harity, some ⟨64, ret⟩⟩)) :
    InstrTail M code Reach ρ p
      (.letOp (.const ⟨64, ret⟩) #v[] (.terminate (.call ⟨callee, args⟩
        { target := cont, kept := #v[], arity := harity, guard := some (Fin.last n) }))) := by
  intro regs t hrip hat hready hcode _
  have hframe : (⟨cont, Values.select (regs.push ⟨64, ret⟩) #v[], harity,
      some (regs.push ⟨64, ret⟩)[n]⟩ : StackFrame Value Label signature Reg.count) =
      ⟨cont, #v[], harity, some ⟨64, ret⟩⟩ := by
    simp only [Vector.getElem_push_eq, StackFrame.mk.injEq, heq_eq_eq, true_and, and_true]
    exact Vector.ext fun i hi => absurd hi (Nat.not_lt_zero i)
  have heval : (Block.letOp (.const ⟨64, ret⟩) #v[] (.terminate (.call ⟨callee, args⟩
      { target := cont, kept := #v[], arity := harity, guard := some (Fin.last n) })) :
        Block (OpOn σ) Label signature Reg.count n).eval (dialect code) regs t.external =
      .call ⟨callee, Values.select (regs.push ⟨64, ret⟩) args, t.external⟩
        ⟨cont, Values.select (regs.push ⟨64, ret⟩) #v[], harity,
          some (regs.push ⟨64, ret⟩)[n]⟩ := rfl
  rw [heval, hframe]
  exact h regs t hrip hat hready hcode

/-- The effect of an instruction that writes neither registers nor memory nor the flags (a
branch) has RIP for its only component. -/
theorem components_of_branch {E : Effect} (hw : E.writes = []) (hf : E.flags = none) :
    E.components = [.rip] := by
  simp [Effect.components, hw, hf]

omit [MemoryLayout σ] in
/-- A branch, whose effect has RIP for its only component, is allowed on any memory. -/
theorem writesOk_of_branch {E : Effect} (hw : E.writes = []) (hf : E.flags = none)
    (mem : σ) : WriteGuard.WritesOk code E.components mem :=
  WriteGuard.writesOk_of_noMem code _ mem fun c hc x => by
    rw [components_of_branch hw hf] at hc
    obtain rfl := List.mem_singleton.mp hc
    exact id

/-- A branch's run (`RunsEffect` of an effect with RIP for its only component) from a state at
`p`: to states ready at a boundary, with the code in memory, the memory and the registers of the
start, and RIP the effect's. -/
theorem branch_step {p : BitVec 64} {ib : List UInt8} {L : List Reg}
    {pre : X86.State σ → Prop} {e : X86.State σ → Effect}
    (run : M.RunsEffect code blockCode p ib L pre e) (hpre : ∀ t : X86.State σ, t.RIP = p → pre t)
    (hw : ∀ t, (e t).writes = []) (hf : ∀ t, (e t).flags = none)
    {t : X86.State σ} (hrip : t.RIP = p) (hready : M.Ready code t) (hcode : CodeIn code t)
    (hib : ∀ x ∈ codeRange p ib, x ∈ blockCode) (hblock : ∀ x ∈ blockCode, x ∈ code) :
    M.Step blockCode t fun u => M.Ready code u ∧ CodeIn code u ∧ u.external = t.external ∧
      u.RIP = (e t).rip ∧ ∀ r : Reg, r.read u = r.read t := by
  refine M.mono (run t hrip hready hcode hib hblock (hpre t hrip)
    (hpre _ (stateOf_RIP _ _ _)) (writesOk_of_branch (hw t) (hf t) _)) ?_
  rintro u ⟨hready', hcode', hholds, hext⟩
  refine ⟨hready', hcode', by rw [hext, hw t]; rfl, hholds.rip, fun r => ?_⟩
  rw [← Reg.read_clearRep r u, ← Reg.read_clearRep r t]
  refine Reg.read_of_agreesExcept hholds.agrees ?_
  rw [components_of_branch (hw t) (hf t)]
  simp [Reg.component_ne_rip]

omit [MemoryLayout σ] [WriteGuard σ] in
/-- The relation at a boundary holds of a state whose registers read as those of a related one. -/
theorem At.of_read_eq {ρ : RegMap} {regs : Values Value n} {t u : X86.State σ} (hat : At ρ regs t)
    (hregs : ∀ r : Reg, r.read u = r.read t) : At ρ regs u := fun i j hj =>
  let ⟨hjn, hval⟩ := hat i j hj
  ⟨hjn, Reg.slotMatches_of_read_eq hval hregs⟩

/-- A direct jump ends the block: the machine's run of it (a branch: no write, the flags kept) to
its target, and the rest of the block `tail` there (`rest`, an end of the block at the target). -/
theorem InstrLast.jmpWith {ρ : RegMap} {p : BitVec 64} {ib : List UInt8} {L : List Reg}
    {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {target : BitVec 64}
    (run : M.RunsEffect code blockCode p ib L pre e) (hpre : ∀ t : X86.State σ, t.RIP = p → pre t)
    (hw : ∀ t, (e t).writes = []) (hf : ∀ t, (e t).flags = none)
    (hrip : ∀ t, (e t).rip = target) {tail : Block (OpOn σ) Label signature Reg.count n}
    (rest : InstrTail M code Reach ρ target tail) :
    InstrLast M code blockCode Reach ρ p ib tail where
  run regs mem t start hns := by
    refine M.mono (branch_step run hpre hw hf start.rip start.ready start.codeIn start.bytesIn
      start.blockIn) ?_
    rintro u ⟨hready', hcode', hext, hrip', hregs⟩
    have hmem : mem = u.external := by rw [start.store, hext]
    rw [hmem] at hns ⊢
    exact rest regs u (hrip'.trans (hrip t)) (start.related.of_read_eq hregs) hready' hcode' hns

/-- A conditional branch ends the block: the condition of the flags it reads, the machine's run of
it (a branch to the taken target if the condition holds, else to the fall-through), and the taken
or the fall-through label, each an end of the block at its target (`htaken`, `hfall`). -/
theorem InstrLast.jccWith {ρ : RegMap} {p : BitVec 64} {ib : List UInt8} {L : List Reg}
    {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {cc : BitVec 4} {taken fall : BitVec 64}
    (run : M.RunsEffect code blockCode p ib L pre e) (hpre : ∀ t : X86.State σ, t.RIP = p → pre t)
    (hw : ∀ t, (e t).writes = []) (hf : ∀ t, (e t).flags = none)
    (hrip : ∀ t, (e t).rip =
      if condHolds cc (StatusFlags.ofRFLAGS t.RFLAGS) then taken else fall)
    {cargs : Vector (Fin n) (condReads cc).length} (hc : operandsOk ρ (condReads cc) cargs = true)
    {lt lf : Label} {targs : Vector (Fin (n + 1)) (signature lt)}
    {fargs : Vector (Fin (n + 1)) (signature lf)}
    (htaken : InstrTail M code Reach ρ taken (.terminate (.br ⟨lt, targs⟩)))
    (hfall : InstrTail M code Reach ρ fall (.terminate (.br ⟨lf, fargs⟩))) :
    InstrLast M code blockCode Reach ρ p ib
      (.letOp (.pure (condOp cc)) cargs
        (.terminate (.condBr (Fin.last n) ⟨lt, targs⟩ ⟨lf, fargs⟩))) where
  run regs mem t start _ := by
    have hcond := condOp_operands hc start.related
    have htruth : (dialect (σ := σ) code).truth
        (regs.push (condOp cc (regs.select cargs)))[Fin.last n] =
        condHolds cc (StatusFlags.ofRFLAGS t.RFLAGS) := by
      show Value.truth _ = _
      rw [show (regs.push (condOp cc (regs.select cargs)))[Fin.last n] =
        condOp cc (regs.select cargs) from Vector.getElem_push_eq]
      exact hcond
    have heval : (Block.letOp (.pure (condOp cc)) cargs
        (.terminate (.condBr (Fin.last n) ⟨lt, targs⟩ ⟨lf, fargs⟩)) :
          Block (OpOn σ) Label signature Reg.count n).eval (dialect code) regs mem =
        if (dialect code).truth (regs.push (condOp cc (regs.select cargs)))[Fin.last n] then
          .jump ⟨lt, Values.select (regs.push (condOp cc (regs.select cargs))) targs, mem⟩
        else
          .jump ⟨lf, Values.select (regs.push (condOp cc (regs.select cargs))) fargs, mem⟩ :=
      rfl
    rw [htruth] at heval
    rw [heval]
    refine M.mono (branch_step run hpre hw hf start.rip start.ready start.codeIn start.bytesIn
      start.blockIn) ?_
    rintro u ⟨hready', hcode', hext, hrip', hregs⟩
    have hmem : mem = u.external := by rw [start.store, hext]
    have hat := (start.related.push (condOp cc (regs.select cargs))).of_read_eq hregs
    rw [hrip t] at hrip'
    rw [hmem]
    split
    · rename_i hc'
      simp only [hc', ↓reduceIte] at hrip'
      exact htaken _ u hrip' hat hready' hcode' nofun
    · rename_i hc'
      simp only [hc', Bool.false_eq_true, ↓reduceIte] at hrip'
      exact hfall _ u hrip' hat hready' hcode' nofun

/-- An instruction that is not lifted ends the block: stuck, so it asks nothing. -/
theorem InstrLast.cut {ρ : RegMap} {p : BitVec 64} {ib : List UInt8} :
    InstrLast M code blockCode Reach ρ p ib
      (cutBlock p : Block (OpOn σ) Label signature Reg.count n) where
  run _ _ _ _ hns := absurd rfl hns

end Last

/-! ## A block as its instructions -/

/-- A block from an instruction boundary on, with `n` values in scope there, as its instructions,
for a program on the memory `σ` whose labels are `Label` and take `signature` arguments: each
one's register map, address, code and operations, and the last one's with the rest of the body
(its operations and the block's terminator, or a cut) and how many instructions it counts (`left`:
one, or none for a cut). -/
inductive InstrsOn (σ : Type) (Label : Type) (signature : Label → Nat) : Nat → Type where
  | last {n : Nat} (map : RegMap) (address : BitVec 64) (bytes : List UInt8) (left : Nat)
      (body : Block (OpOn σ) Label signature Reg.count n) : InstrsOn σ Label signature n
  | cons {n m : Nat} (map : RegMap) (address : BitVec 64) (bytes : List UInt8)
      (ops : Ops (OpOn σ) n m) (rest : InstrsOn σ Label signature m) :
      InstrsOn σ Label signature n

namespace InstrsOn

variable {Label : Type} {signature : Label → Nat} {n : Nat}

/-- The register map at the boundary. -/
def map : InstrsOn σ Label signature n → RegMap
  | .last map _ _ _ _ => map
  | .cons map _ _ _ _ => map

/-- The boundary's address. -/
def address : InstrsOn σ Label signature n → BitVec 64
  | .last _ address _ _ _ => address
  | .cons _ address _ _ _ => address

/-- The code from the boundary on. -/
def code : {n : Nat} → InstrsOn σ Label signature n → List UInt8
  | _, .last _ _ bytes _ _ => bytes
  | _, .cons _ _ bytes _ rest => bytes ++ rest.code

/-- The body from the boundary on. -/
def block : {n : Nat} → InstrsOn σ Label signature n → Block (OpOn σ) Label signature Reg.count n
  | _, .last _ _ _ _ body => body
  | _, .cons _ _ _ ops rest => ops.append rest.block

/-- How many operations each instruction has, in order: `Program.instrStep`'s counts. -/
def counts : {n : Nat} → InstrsOn σ Label signature n → List Nat
  | _, .last _ _ _ _ body => [body.opCount]
  | _, .cons _ _ _ ops rest => ops.length :: rest.counts

theorem counts_ne_nil (is : InstrsOn σ Label signature n) : is.counts ≠ [] := by
  cases is <;> simp [counts]

/-- The addresses of the instructions, in order. -/
def addresses : {n : Nat} → InstrsOn σ Label signature n → List (BitVec 64)
  | _, .last _ address _ _ _ => [address]
  | _, .cons _ address _ _ rest => address :: rest.addresses

/-- The instructions from the `k`-th on, with the number of values in scope there; the last
instruction past the end. -/
def drop : {n : Nat} → InstrsOn σ Label signature n → Nat → Σ m, InstrsOn σ Label signature m
  | n, is, 0 => ⟨n, is⟩
  | n, .last map address bytes left body, _ + 1 => ⟨n, .last map address bytes left body⟩
  | _, .cons _ _ _ _ rest, k + 1 => rest.drop k

/-- The instructions from the `0`-th on are all of them. -/
@[simp] theorem drop_zero (is : InstrsOn σ Label signature n) : is.drop 0 = ⟨n, is⟩ := by
  cases is <;> rfl

/-- The instructions after one that is not the last are the rest. -/
theorem drop_succ {m k : Nat} {is : InstrsOn σ Label signature n} {map : RegMap}
    {address : BitVec 64} {bytes : List UInt8} {m' : Nat}
    {ops : Ops (OpOn σ) m m'} {rest : InstrsOn σ Label signature m'}
    (h : is.drop k = ⟨m, .cons map address bytes ops rest⟩) : is.drop (k + 1) = ⟨m', rest⟩ := by
  induction is generalizing k with
  | last =>
    cases k <;>
    · simp only [drop, Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      cases eq_of_heq h
  | cons map₀ address₀ bytes₀ ops₀ rest₀ ih =>
    cases k with
    | zero =>
      simp only [drop, Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      cases eq_of_heq h
      simp only [drop, drop_zero]
    | succ k => exact ih h

/-- The address of the `k`-th instruction, for instructions whose addresses are `f 0`, `f 1`, …,
`k` below their number. -/
theorem drop_address {is : InstrsOn σ Label signature n} {f : Nat → BitVec 64}
    (h : is.addresses = (List.range is.counts.length).map f) {k : Nat}
    (hk : k < is.counts.length) : (is.drop k).2.address = f k := by
  induction is generalizing k f with
  | last map address bytes left body =>
    obtain rfl : k = 0 := by simp only [counts, List.length_cons, List.length_nil] at hk; omega
    exact (List.cons.inj (h : [address] = [f 0])).1
  | cons map address bytes ops rest ih =>
    have h' : address :: rest.addresses =
        f 0 :: (List.range rest.counts.length).map (f ∘ Nat.succ) := by
      rw [← List.map_map, ← List.map_cons, ← List.range_succ_eq_map]
      exact h
    obtain ⟨h0, hrest⟩ := List.cons.inj h'
    cases k with
    | zero => exact h0
    | succ k =>
      simp only [counts, List.length_cons] at hk
      exact ih hrest (by omega)

/-- The first address is the address. -/
theorem addresses_head (is : InstrsOn σ Label signature n) :
    is.addresses = is.address :: is.addresses.tail := by
  cases is <;> rfl

end InstrsOn

end X86Proofs.Lift
