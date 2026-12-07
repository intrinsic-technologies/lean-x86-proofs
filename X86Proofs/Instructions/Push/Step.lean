import X86Proofs.Step.AfterStep
import X86Proofs.Step.LegacyStep
import X86Proofs.Instructions.Push.Decode
import X86Proofs.Instructions.Push.Form

/-!
# Layer 3: PUSH r64 step theorems

- `push_r64_step`: `50+r` with no prefix, registers 0–7 (`push rbp` = `55`, `push rbx` = `53`).
- `push_r64_rex_step`: `REX 50+r`, any of the 16 registers (`push r15` = `41 57`). Any REX byte:
  the operand size is 64 with or without REX.W.

Each result is `afterStep s len fun t => pushState { t with Next_IP := RIP + len } v` with `v` the
register's value in the start state `s`; the precondition beyond the code is that the 8 bytes at
RSP - 8 can be written in place (`DataWritable s (pushAddr s) 8`). Both hold on any machine with a
data and a stack model. Preservation and frame: `Program/ReadWrite/Stack.lean`.
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

/--
Layer 3 for `push r64` (`50+r` with no prefix), for any of the registers 0–7, on any machine with
a data and a stack model. If the machine is ready to step, the opcode byte is at RIP below the
model's limit and the 8 bytes at RSP - 8 can be written in place, then one `step` runs normally and
its result is the layer-2 result (push of register `op & 7`) with `Next_IP` = RIP + 1, plus the
per-step housekeeping.
-/
theorem push_r64_step [Bindings] [MemoryModel σ] [DataModel σ] [StackModel σ] (s : X86.State σ)
    (h : ReadyToStep s) (op : UInt8)
    (hop : PushOpcode op) (hcode : BytesAt s s.RIP [op]) (hlow : s.RIP.toNat + 1 ≤ memoryLimit σ)
    (hw : DataWritable s (pushAddr s) 8) :
    let src : Operand 64 := .reg (gprNumber 0 0 (opcodeReg op))
    X86.Machine.step s translation events = some (.next (afterStep s 1 fun t =>
      pushState { t with Next_IP := BitVec.add s.RIP 1#64 } (src.read s))) := by
  have hdecode := decodeLegacy0_run_of_push s h op hop hcode hlow
  have hmode : In64BitMode (afterFetches (beforeFetch s) 2) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  rw [push_r_form _ _ _ _ rfl rfl rfl hmode (h.dataReadyAt 2) h.stackAt.1
    (hw.of_external_eq rfl)] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_none_legacy0 s _ h op [] hop.legacyOpcode hcode hlow hdecode (hmode.of_cs_lma_eq rfl rfl)

/--
Layer 3 for `push r64` (`REX 50+r`), for any REX byte and any of the 16 registers, on any machine
with a data and a stack model: as `push_r64_step`, with the register extended by REX.B and
`Next_IP` = RIP + 2.
-/
theorem push_r64_rex_step [Bindings] [MemoryModel σ] [DataModel σ] [StackModel σ]
    (s : X86.State σ) (h : ReadyToStep s) (rex op : UInt8)
    (hrex : RexPrefix rex.toBitVec) (hop : PushOpcode op) (hcode : BytesAt s s.RIP [rex, op])
    (hlow : s.RIP.toNat + 2 ≤ memoryLimit σ) (hw : DataWritable s (pushAddr s) 8) :
    let src : Operand 64 := .reg (gprNumber 0 (rexB rex.toBitVec) (opcodeReg op))
    X86.Machine.step s translation events = some (.next (afterStep s 2 fun t =>
      pushState { t with Next_IP := BitVec.add s.RIP 2#64 } (src.read s))) := by
  have hdecode := decodeLegacy0_run_of_rex_push s h rex op hop hcode hlow
  have hmode : In64BitMode (afterFetches (beforeFetch s) 3) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  rw [push_r_form _ _ _ _ rfl rfl rfl hmode (h.dataReadyAt 3) h.stackAt.1
    (hw.of_external_eq rfl)] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_rex_legacy0 s _ h rex op [] hrex hop.legacyOpcode hcode hlow hdecode
    (hmode.of_cs_lma_eq rfl rfl)

end X86Proofs
