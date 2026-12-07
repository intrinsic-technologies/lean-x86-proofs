import X86Proofs.Step.AfterStep
import X86Proofs.Instructions.MovLoad.Step
import X86Proofs.Instructions.Lea.Decode
import X86Proofs.Instructions.Lea.Form

/-!
# Layer 3: `lea r64, [mem]` step theorem

`REX.W 8D /r` with an addressing shape `am` (any of `[base + disp]`, `[base + index * 2^scale +
disp]`, `[rip + disp32]`), the instruction `rex, 8D, am.modrm reg, am.tail`, `3 + am.tail.length`
bytes long, on any memory model:

- `lea_r64_step`: the result is `afterStep s len fun t => writeResult t dst (am.addrAt s (3 +
  am.tail.length)) (RIP + len)`. No memory is read: the only hypotheses are the code bytes.

Preservation: `ReadyToStep.afterStep_writeResult` (`Program/ReadWrite/WriteResult.lean`).
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

/--
Layer 3 for `lea r64, [mem]` (`REX.W 8D /r`, `mod ≠ 3`), for any destination of the 16 registers
and any addressing shape `am` (REX.X and REX.B as `am` needs), on any memory model. If the machine
is ready to step and the instruction is at RIP below the model's limit, one `step` writes
`am.addrAt s (3 + am.tail.length)` to the `reg` register (extended by REX.R), with `Next_IP` = RIP
+ `3 + am.tail.length`. Flags and memory are untouched.
-/
theorem lea_r64_step [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB)
    (hcode : BytesAt s s.RIP (rex :: 0x8D :: am.modrm reg :: am.tail))
    (hlow : s.RIP.toNat + (3 + am.tail.length) ≤ memoryLimit σ) :
    let dst : Operand 64 := .reg (gprNumber 0 (rexR rex.toBitVec) reg)
    X86.Machine.step s translation events = some (.next (afterStep s (3 + am.tail.length) fun t =>
      writeResult t dst (am.addrAt s (3 + am.tail.length))
        (BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length))))) := by
  intro dst
  have hlow' : s.RIP.toNat + (rex :: 0x8D :: am.modrm reg :: am.tail).length ≤ memoryLimit σ := by
    simp only [List.length_cons]; omega
  have hdecode := decodeLegacy0_run_of_rex_8D s h rex (am.modrm reg)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) am.tail hcode hlow'
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmReg_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP (rex :: 0x8D :: am.modrm reg :: am.tail) :=
    hcode
  have hea := effectiveAddress_run_data (beforeFetch s) 4 h.fetchReady am hv
    (rexContext s.DS rex.toBitVec) (AddrContext.rex _ _ am hx hb) hc hlow' 3
    (fun j _ => getElem?_cons3 _ _ _ _ j) (by simp; omega) (by have := am.tail_length_le; omega)
  rw [show 4 + am.tail.length = 3 + am.tail.length + 1 by omega] at hea
  replace hea : (Effective_Address 64 (rexContext s.DS rex.toBitVec) am.mod am.rm 1
      (BitVec.add s.RIP 3#64)).run (afterFetches (beforeFetch s) 4) =
      (.ok (am.offset (beforeFetch s), nullDataSegment (if am.isStack = true then s.SS else s.DS),
        BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length)), am.isRip, am.baseUsesRsp),
        afterFetches (beforeFetch s) (3 + am.tail.length + 1)) := hea
  let t := afterFetches (beforeFetch s) (3 + am.tail.length + 1)
  have hmode : In64BitMode t := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have haddr : am.addr (beforeFetch s) (BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length))) =
      am.addrAt s (3 + am.tail.length) := AddrMode.addr_of_gpr rfl _
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length)))
  rw [haddr] at hrip
  rw [lea_r_m_form _ t _ _ _ _ _ (hrex.operand_size s.DS) rfl rfl _ _ _ _ _ hea hrip hmode]
    at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_rex_legacy0 s _ h rex 0x8D _ hrex.rexPrefix
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow' hdecode (hmode.of_cs_lma_eq rfl rfl)

end X86Proofs
