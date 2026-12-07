import X86Proofs.Step.ReadyToStep
import X86Proofs.Core.Operand

/-!
# Per-step housekeeping, and what a step preserves

`afterStep s length form` is the state `step s` ends in for an instruction of `length` bytes
decoded through `Decode_Legacy_0` whose form's code does `form`. It hides the housekeeping that
is the same for every such instruction: the bookkeeping reset at the start of the step, the oracle
bits the byte fetches use up, and RIP := `Next_IP` at the end. Step theorems state their result as
`afterStep s length (fun t => writeOutputs t …)`, where `fun t => writeOutputs t …` is the form
lemma's result on the state `t` the form starts from.

`ReadyToStep.afterStep_writeOutputs`: after a register-destination form, `ReadyToStep` still holds;
`ReadyToStep.afterStep_writeFlagsOutputs`: the same after a flags-only form (`writeFlagsOutputs`, CMP and TEST).
Both follow from the fixed part of the state being unchanged (`fixedPart_afterStep_writeOutputs`,
`fixedPart_afterStep_writeFlagsOutputs`) and `ReadyToStep.of_fixedPart`, so they hold for any
machine.
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type}

/--
The state `step s` ends in when the instruction at RIP is `length` bytes long, is decoded by
`Decode_Legacy_0` (any prefixes, then a one-byte opcode, then ModRM and further bytes), and its
form's code turns the state `t` it starts from into `form t`:

1. the per-step bookkeeping fields are reset (`beforeFetch`);
2. the fetches use up their oracle bits: one fetch per instruction byte, plus one because the
   prefix scan and the decoder both read the opcode byte;
3. the form runs;
4. RIP := `Next_IP` (`finishStep`).
-/
def afterStep (s : X86.State σ) (length : Nat) (form : X86.State σ → X86.State σ) : X86.State σ :=
  finishStep (form (afterFetches (beforeFetch s) (length + 1)))

/-! ### Frame facts: what the housekeeping leaves alone -/

@[simp] theorem afterFetches_external (s : X86.State σ) (k : Nat) :
    (afterFetches s k).external = s.external := rfl

@[simp] theorem beforeFetch_external (s : X86.State σ) : (beforeFetch s).external = s.external := rfl

@[simp] theorem finishStep_external (s : X86.State σ) : (finishStep s).external = s.external := rfl

/-- The fetches leave RFLAGS alone (the flags an instruction reads, e.g. ADC's carry-in, are those
before the step). -/
@[simp] theorem afterFetches_RFLAGS (s : X86.State σ) (k : Nat) : (afterFetches s k).RFLAGS = s.RFLAGS :=
  rfl

@[simp] theorem beforeFetch_RFLAGS (s : X86.State σ) : (beforeFetch s).RFLAGS = s.RFLAGS := rfl

/-- Memory after a step is memory after its form; the housekeeping does not touch it. -/
theorem afterStep_external (s : X86.State σ) (length : Nat) (form : X86.State σ → X86.State σ) :
    (afterStep s length form).external =
      (form (afterFetches (beforeFetch s) (length + 1))).external := rfl

/-- A step whose form ends in `writeFlagsOutputs` leaves memory unchanged. -/
@[simp] theorem afterStep_writeFlagsOutputs_external (s : X86.State σ) (length : Nat)
    (f : X86.State σ → StatusFlags) (oracleUsed : Nat) (nextIP : BitVec 64) :
    (afterStep s length fun t => writeFlagsOutputs t (f t) oracleUsed nextIP).external = s.external := rfl

/-- A step whose form ends in `writeFlagsOutputs` keeps the fixed part of the state. -/
theorem fixedPart_afterStep_writeFlagsOutputs (s : X86.State σ) (length : Nat)
    (f : X86.State σ → StatusFlags) (oracleUsed : Nat) (nextIP : BitVec 64) :
    fixedPart (afterStep s length fun t => writeFlagsOutputs t (f t) oracleUsed nextIP) =
      fixedPart s := by
  simp only [fixedPart, afterStep, finishStep, writeFlagsOutputs, setFlags, afterFetches,
    beforeFetch, resetStepFields, clearStatusFlags_store]

section Memory

variable [PhysicalMemory σ]

@[simp] theorem Operand.read_afterFetches {n : Nat} (s : X86.State σ) (k : Nat) (op : Operand n) :
    op.read (afterFetches s k) = op.read s :=
  Operand.read_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl op

@[simp] theorem Operand.read_beforeFetch {n : Nat} (s : X86.State σ) (op : Operand n) :
    op.read (beforeFetch s) = op.read s :=
  Operand.read_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl op

/-- Operand reads after a step are operand reads after its form; the housekeeping does not
touch the general-purpose registers or memory. -/
theorem Operand.read_afterStep {n : Nat} (s : X86.State σ) (length : Nat) (form : X86.State σ → X86.State σ)
    (op : Operand n) :
    op.read (afterStep s length form) = op.read (form (afterFetches (beforeFetch s) (length + 1))) :=
  Operand.read_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl op

/-- A step whose form ends in `writeOutputs` to a register leaves memory unchanged. -/
@[simp] theorem afterStep_writeOutputs_external (s : X86.State σ) (length : Nat) {n : Nat} (r : BitVec 5)
    (out : X86.State σ → BitVec n × StatusFlags) (oracleUsed : Nat) (nextIP : BitVec 64) :
    (afterStep s length fun t => writeOutputs t (.reg r) (out t) oracleUsed nextIP).external =
      s.external := rfl

/-- A step whose form ends in `writeOutputs` to a register keeps the fixed part of the state. -/
theorem fixedPart_afterStep_writeOutputs (s : X86.State σ) (length : Nat) {n : Nat} (r : BitVec 5)
    (out : X86.State σ → BitVec n × StatusFlags) (oracleUsed : Nat) (nextIP : BitVec 64) :
    fixedPart (afterStep s length fun t => writeOutputs t (.reg r) (out t) oracleUsed nextIP) =
      fixedPart s := by
  simp only [fixedPart, afterStep, finishStep, writeOutputs, Operand.write, setFlags, afterFetches,
    beforeFetch, resetStepFields, clearStatusFlags_store]

/-- Storing status flags keeps TF (bit 8) clear. -/
theorem StatusFlags.trapFlagClear_store (f : StatusFlags) {r : BitVec 64}
    (h : Prelude.RFLAGS.TrapFlagClear r) : Prelude.RFLAGS.TrapFlagClear (f.store r) :=
  ⟨(StatusFlags.extractLsb'_store f r 8 (by decide)).trans h.tf⟩

/-- Storing status flags keeps RF (bit 16) clear. -/
theorem StatusFlags.resumeFlagClear_store (f : StatusFlags) {r : BitVec 64}
    (h : Prelude.RFLAGS.ResumeFlagClear r) : Prelude.RFLAGS.ResumeFlagClear (f.store r) :=
  ⟨(StatusFlags.extractLsb'_store f r 16 (by decide)).trans h.rf⟩

variable [Bindings] [Translate_Linear_To_Physical.Semantics σ]
  [Handle_Vectored_Event.Semantics σ] [MemoryModel σ]

/-- Code bytes survive a step whose form ends in `writeOutputs` to a register. -/
theorem BytesAt.afterStep_writeOutputs {s : X86.State σ} {addr : BitVec 64}
    {bytes : List UInt8}
    (h : BytesAt s addr bytes) (length : Nat) {n : Nat} (r : BitVec 5)
    (out : X86.State σ → BitVec n × StatusFlags) (oracleUsed : Nat) (nextIP : BitVec 64) :
    BytesAt (afterStep s length fun t => writeOutputs t (.reg r) (out t) oracleUsed nextIP) addr
      bytes :=
  BytesAt.of_external_eq rfl h

/-- After a form that ends in `writeOutputs … nextIP`, RIP is `nextIP`. -/
theorem afterStep_writeOutputs_rip {s : X86.State σ} (h : ReadyToStep s) (length : Nat)
    {n : Nat} (dst : Operand n) (out : X86.State σ → BitVec n × StatusFlags) (oracleUsed : Nat)
    (nextIP : BitVec 64) :
    (afterStep s length fun t => writeOutputs t dst (out t) oracleUsed nextIP).RIP = nextIP := by
  cases dst <;>
  simp [afterStep, finishStep, writeOutputs, Operand.write, setFlags, afterFetches, beforeFetch,
    resetStepFields, h.ready.repeatClear, h.ready.msr]

/-- After a form that ends in `writeFlagsOutputs … nextIP`, RIP is `nextIP`. -/
theorem afterStep_writeFlagsOutputs_rip {s : X86.State σ} (h : ReadyToStep s) (length : Nat)
    (f : X86.State σ → StatusFlags) (oracleUsed : Nat) (nextIP : BitVec 64) :
    (afterStep s length fun t => writeFlagsOutputs t (f t) oracleUsed nextIP).RIP = nextIP := by
  simp [afterStep, finishStep, writeFlagsOutputs, setFlags, afterFetches, beforeFetch, resetStepFields,
    h.ready.repeatClear, h.ready.msr]

/--
Preservation. If `s` is ready to step and the instruction's form ends in `writeOutputs` to a
register, the state after the step is ready to step again. Only general-purpose registers, the status
flags, the oracle, `Next_IP`, RIP and per-step bookkeeping change, and none of `ReadyToStep`'s
facts depend on them; TF and RF are not status flags, so they stay clear.
-/
theorem ReadyToStep.afterStep_writeOutputs {s : X86.State σ} (h : ReadyToStep s)
    (length : Nat) {n : Nat} (r : BitVec 5) (out : X86.State σ → BitVec n × StatusFlags)
    (oracleUsed : Nat) (nextIP : BitVec 64) :
    ReadyToStep (afterStep s length fun t => writeOutputs t (.reg r) (out t) oracleUsed nextIP) :=
  h.of_fixedPart (fixedPart_afterStep_writeOutputs s length r out oracleUsed nextIP) rfl

/-- Preservation for a form that ends in `writeOutputs` to a no-REX byte register (AL–BL,
AH–BH): it writes register `byteRegGpr r` (`writeOutputs_byteReg`). -/
theorem ReadyToStep.afterStep_writeOutputs_byteReg {s : X86.State σ} (h : ReadyToStep s)
    (length : Nat) (r : BitVec 3) (out : X86.State σ → BitVec 8 × StatusFlags) (oracleUsed : Nat)
    (nextIP : BitVec 64) :
    ReadyToStep (afterStep s length fun t =>
      writeOutputs t (Operand.byteReg r) (out t) oracleUsed nextIP) := by
  simp only [writeOutputs_byteReg]
  exact ReadyToStep.afterStep_writeOutputs h length _ _ oracleUsed nextIP

/--
Preservation for flags-only forms. If `s` is ready to step and the instruction's form ends in
`writeFlagsOutputs`, the state after the step is ready to step again: as for `afterStep_writeOutputs`, with
no register written.
-/
theorem ReadyToStep.afterStep_writeFlagsOutputs {s : X86.State σ} (h : ReadyToStep s)
    (length : Nat) (f : X86.State σ → StatusFlags) (oracleUsed : Nat) (nextIP : BitVec 64) :
    ReadyToStep (afterStep s length fun t => writeFlagsOutputs t (f t) oracleUsed nextIP) :=
  h.of_fixedPart (fixedPart_afterStep_writeFlagsOutputs s length f oracleUsed nextIP) rfl

end Memory

end X86Proofs
