import X86Proofs.Program.ReadWrite.Load
import X86Proofs.Step.AfterStep
import X86Proofs.Step.Address
import X86Proofs.Program.Effect

/-!
# Loads with flags: a memory read, then `writeOutputs` to a register

For the forms that read a memory operand and combine it with a register into a register and the
status flags (`xor r, m`; later `add r, m`, …): their form result is
`writeOutputs (dataAccess t "load") (.reg r) out oracleUsed nextIP`, the read's bookkeeping followed
by the write-back. The step facts are those of `writeOutputs` (`Step/AfterStep.lean`,
`Program/Agrees.lean`) with the load's bookkeeping in front:

- `afterStep_loadWriteOutputs_rip`: RIP after the step is `nextIP`;
- `ReadyToStep.afterStep_loadWriteOutputs`: the state after the step is ready to step again;
- `AgreesExcept.afterStep_loadWriteOutputs`: only the register, the flags and RIP change.

The same for a memory compare (`cmp r, m`), whose form result is
`writeFlagsOutputs (dataAccess t "load") f oracleUsed nextIP`: `afterStep_loadFlags_rip`,
`ReadyToStep.afterStep_loadFlags`, `AgreesExcept.afterStep_loadFlags` (`Program/ReadWrite/Rmw.lean`
has the bare machine's, `…loadWriteFlagsOutputs…`). All of them hold for any machine.

`movLoadLen_low`: the length bound of an `AddrMode` instruction with a one-byte prefix, from its
bytes placed in memory.
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

section Model

variable {σ : Type} [PhysicalMemory σ]

/-- A load into a register with flags keeps the fixed part of the state. -/
theorem fixedPart_afterStep_loadWriteOutputs (s : X86.State σ) (length : Nat) {n : Nat}
    (r : BitVec 5) (out : X86.State σ → BitVec n × StatusFlags) (oracleUsed : Nat)
    (nextIP : BitVec 64) :
    fixedPart (afterStep s length fun t =>
      writeOutputs (dataAccess t "load") (.reg r) (out t) oracleUsed nextIP) = fixedPart s := by
  simp only [fixedPart, afterStep, finishStep, writeOutputs, Operand.write, setFlags, dataAccess,
    afterFetches, beforeFetch, resetStepFields, clearStatusFlags_store]

omit [PhysicalMemory σ] in
/-- A memory read that only sets the flags (a compare) keeps the fixed part of the state. -/
theorem fixedPart_afterStep_loadFlags (s : X86.State σ) (length : Nat)
    (f : X86.State σ → StatusFlags) (oracleUsed : Nat) (nextIP : BitVec 64) :
    fixedPart (afterStep s length fun t =>
      writeFlagsOutputs (dataAccess t "load") (f t) oracleUsed nextIP) = fixedPart s := by
  simp only [fixedPart, afterStep, finishStep, writeFlagsOutputs, setFlags, dataAccess,
    afterFetches, beforeFetch, resetStepFields, clearStatusFlags_store]

variable [Bindings] [Translate_Linear_To_Physical.Semantics σ]
  [Handle_Vectored_Event.Semantics σ] [MemoryModel σ]

/-- After a load form ending in `writeOutputs … nextIP`, RIP is `nextIP`. -/
theorem afterStep_loadWriteOutputs_rip {s : X86.State σ} (h : ReadyToStep s) (length : Nat)
    {n : Nat} (dst : Operand n) (out : X86.State σ → BitVec n × StatusFlags) (oracleUsed : Nat)
    (nextIP : BitVec 64) :
    (afterStep s length fun t =>
      writeOutputs (dataAccess t "load") dst (out t) oracleUsed nextIP).RIP = nextIP := by
  cases dst <;>
  simp [afterStep, finishStep, writeOutputs, Operand.write, setFlags, dataAccess, afterFetches,
    beforeFetch, resetStepFields, h.ready.repeatClear, h.ready.msr]

/-- Preservation for a load into a register with flags: only that register, the status flags,
the oracle, the trace, `Next_IP`, RIP and per-step bookkeeping change. -/
theorem ReadyToStep.afterStep_loadWriteOutputs {s : X86.State σ} (h : ReadyToStep s)
    (length : Nat) {n : Nat} (r : BitVec 5) (out : X86.State σ → BitVec n × StatusFlags)
    (oracleUsed : Nat) (nextIP : BitVec 64) :
    ReadyToStep (afterStep s length fun t =>
      writeOutputs (dataAccess t "load") (.reg r) (out t) oracleUsed nextIP) :=
  h.of_fixedPart (fixedPart_afterStep_loadWriteOutputs s length r out oracleUsed nextIP) rfl

/-- After a memory compare, a form ending in `writeFlagsOutputs (dataAccess t "load") … nextIP`,
RIP is `nextIP`, on any machine (`afterStep_loadWriteFlagsOutputs_rip` is the bare machine's). -/
theorem afterStep_loadFlags_rip {s : X86.State σ} (h : ReadyToStep s) (length : Nat)
    (f : X86.State σ → StatusFlags) (oracleUsed : Nat) (nextIP : BitVec 64) :
    (afterStep s length fun t =>
      writeFlagsOutputs (dataAccess t "load") (f t) oracleUsed nextIP).RIP = nextIP := by
  simp [afterStep, finishStep, writeFlagsOutputs, setFlags, dataAccess, afterFetches, beforeFetch,
    resetStepFields, h.ready.repeatClear, h.ready.msr]

/-- Preservation for a memory compare, on any machine: only the flags, the oracle, the trace,
`Next_IP`, RIP and per-step bookkeeping change (`ReadyToStep.afterStep_loadWriteFlagsOutputs` is
the bare machine's). -/
theorem ReadyToStep.afterStep_loadFlags {s : X86.State σ} (h : ReadyToStep s) (length : Nat)
    (f : X86.State σ → StatusFlags) (oracleUsed : Nat) (nextIP : BitVec 64) :
    ReadyToStep (afterStep s length fun t =>
      writeFlagsOutputs (dataAccess t "load") (f t) oracleUsed nextIP) :=
  h.of_fixedPart (fixedPart_afterStep_loadFlags s length f oracleUsed nextIP) rfl

end Model

/-- A load into register `r` with flags changes only `r`, the status flags and RIP (besides the
per-step bookkeeping). -/
theorem AgreesExcept.afterStep_loadWriteOutputs {σ : Type} [PhysicalMemory σ] [MemoryLayout σ]
    (s : X86.State σ) (length : Nat) {n : Nat} (r : BitVec 5)
    (out : X86.State σ → BitVec n × StatusFlags) (oracleUsed : Nat) (nextIP : BitVec 64) :
    AgreesExcept [.reg r, .flags, .rip] s
      (afterStep s length fun t =>
        writeOutputs (dataAccess t "load") (.reg r) (out t) oracleUsed nextIP) := by
  refine ⟨fun c hc _ => ?_, fun _ _ => rfl, ?_, MemoryLayout.grows_refl _⟩
  · cases c with
    | reg r' =>
      have hne : r ≠ r' := fun h => hc (h ▸ List.mem_cons_self)
      have := (Operand.read_afterStep s length
        (fun t => writeOutputs (dataAccess t "load") (.reg r) (out t) oracleUsed nextIP)
        (.reg r' : Operand 64)).trans
        (Operand.read_writeOutputs_of_ne (m := 64) _ hne _ _ _)
      simp only [Operand.read_reg64] at this
      exact this
    | flags => exact absurd (by simp) hc
    | rip => exact absurd (by simp) hc
    | mem addr len => exact fun _ _ => rfl
    | xmm x => exact Component.agrees_xmm_of_zmm rfl x
    | mxcsr => rfl
    | fpr x => exact Component.agrees_fpr_of_fp87 rfl x
    | fsw => rfl
    | fcc => rfl
    | ftw => rfl
    | fcw => rfl
    | fsBase => rfl
    | gsBase => rfl
    | fpuPtr => rfl
    | df => exact dfBit_store _ _
  · simp only [fixedPart, afterStep, finishStep, writeOutputs, Operand.write, setFlags, dataAccess,
      afterFetches, beforeFetch, resetStepFields, clearStatusFlags_store]

/-- A memory compare changes only the flags and RIP (besides the per-step bookkeeping), on any
machine (`AgreesExcept.afterStep_loadWriteFlagsOutputs` is the bare machine's). -/
theorem AgreesExcept.afterStep_loadFlags {σ : Type} [PhysicalMemory σ] [MemoryLayout σ]
    (s : X86.State σ) (length : Nat) (f : X86.State σ → StatusFlags) (oracleUsed : Nat)
    (nextIP : BitVec 64) :
    AgreesExcept [.flags, .rip] s
      (afterStep s length fun t =>
        writeFlagsOutputs (dataAccess t "load") (f t) oracleUsed nextIP) := by
  refine ⟨fun c hc _ => ?_, fun _ _ => rfl, ?_, MemoryLayout.grows_refl _⟩
  · cases c with
    | reg r => rfl
    | flags => exact absurd (by simp) hc
    | rip => exact absurd (by simp) hc
    | mem addr len => exact fun _ _ => rfl
    | xmm x => exact Component.agrees_xmm_of_zmm rfl x
    | mxcsr => rfl
    | fpr x => exact Component.agrees_fpr_of_fp87 rfl x
    | fsw => rfl
    | fcc => rfl
    | ftw => rfl
    | fcw => rfl
    | fsBase => rfl
    | gsBase => rfl
    | fpuPtr => rfl
    | df => exact dfBit_store _ _
  · simp only [fixedPart, afterStep, finishStep, writeFlagsOutputs, setFlags, dataAccess,
      afterFetches, beforeFetch, resetStepFields, clearStatusFlags_store]

/-- The length bound a load triple needs, from the code being in memory below 4 GiB. -/
theorem movLoadLen_low {s : RamState} {p : BitVec 64} {b0 op modrm : UInt8}
    (hp : s.RIP = p) (am : AddrMode) (hcode : CodeIn (codeRange p (b0 :: op :: modrm :: am.tail)) s) :
    s.RIP.toNat + (3 + am.tail.length) ≤ 2^32 := by
  subst hp
  have := am.tail_length_le
  have := hcode.low (by simp) (by simp; omega)
  simp only [List.length_cons] at this
  omega

end X86Proofs
