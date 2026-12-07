import X86Proofs.Step.AfterStep
import X86Proofs.Instructions.Nop.Step
import X86Proofs.Instructions.NopMem.Decode

/-!
# Layer 3: multi-byte NOP step theorem

`pre 0F 1F /0` with a memory operand given by an `AddrMode` `am` (without REX.B/X) and `pre` any
run of `66` / `2E` prefixes (at most 7), the instruction `pre, 0F, 1F, am.modrm 0, am.tail`,
`pre.length + 3 + am.tail.length` bytes long, on any memory model:

- `nop_m_step`: the result is `afterStep s len fun t => withNextIP t (RIP + len)`, as for the
  register NOPs. No memory is read and the address is never translated, so the only hypotheses
  are the code bytes.

Preservation and frame: `ReadyToStep.afterStep_withNextIP`, `AgreesExcept.afterStep_withNextIP`
(`Instructions/Nop/Step.lean`).
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

/-- The length of `pre 0F 1F modrm tail`. -/
abbrev nopMemLen (pre : List UInt8) (am : AddrMode) : Nat := pre.length + 3 + am.tail.length

theorem getElem?_nopMem (pre : List UInt8) (modrm : UInt8) (tail : List UInt8) (j : Nat) :
    (pre ++ 0x0F :: 0x1F :: modrm :: tail)[pre.length + 3 + j]? = tail[j]? := by
  rw [List.getElem?_append_right (by omega), show pre.length + 3 + j - pre.length = j + 1 + 1 + 1
    by omega]
  rfl

/--
Layer 3 for the multi-byte NOP `pre 0F 1F /0` (`nop r/m`, `mod ≠ 3`), for any run `pre` of `66` /
`2E` prefixes (at most 7) and any addressing shape `am` without REX.B/X, on any memory model. If
the machine is ready to step and the instruction is at RIP below the model's limit, one `step`
only moves RIP to RIP + its length.
-/
theorem nop_m_step [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s)
    (pre : List UInt8)
    (hpre : ∀ p ∈ pre, NopPrefix p) (hlen : pre.length ≤ 7) (am : AddrMode) (hv : am.Valid)
    (hb : am.rexB = 0) (hx : am.rexX = 0)
    (hcode : BytesAt s s.RIP (pre ++ 0x0F :: 0x1F :: am.modrm 0 :: am.tail))
    (hlow : s.RIP.toNat + nopMemLen pre am ≤ memoryLimit σ) :
    X86.Machine.step s translation events = some (.next (afterStep s (nopMemLen pre am) fun t =>
      withNextIP t (BitVec.add s.RIP (BitVec.ofNat 64 (nopMemLen pre am))))) := by
  have hlowN : s.RIP.toNat + (pre.length + 3 + am.tail.length) ≤ memoryLimit σ := hlow
  have hlow' : s.RIP.toNat + (pre ++ 0x0F :: 0x1F :: am.modrm 0 :: am.tail).length ≤
      memoryLimit σ := by
    simp only [List.length_append, List.length_cons]; omega
  have hdecode := decodeLegacy1_run_of_0F_1F_memory s h pre hpre (by omega) (am.modrm 0)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) (by rw [AddrMode.modrmReg_modrm]) am.tail hcode
    hlow'
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP
      (pre ++ 0x0F :: 0x1F :: am.modrm 0 :: am.tail) := hcode
  have hctx := nopContext_scan s.DS (PrefixSegments.ofState s) pre hpre
  have hea := effectiveAddress_run_data (beforeFetch s) (pre.length + 4) h.fetchReady
    am hv (scanContext s.DS (PrefixSegments.ofState s) pre) (hctx.addrContext am hb hx) hc hlow' (pre.length + 3)
    (fun j _ => getElem?_nopMem _ _ _ j) (by simp; omega)
    (by have := am.tail_length_le; omega)
  rw [show pre.length + 4 + am.tail.length = nopMemLen pre am + 1 by simp only [nopMemLen]; omega]
    at hea
  replace hea : (Effective_Address 64 (scanContext s.DS (PrefixSegments.ofState s) pre) am.mod am.rm 1
      (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3)))).run
        (afterFetches (beforeFetch s) (pre.length + 4)) =
      (.ok (am.offset (beforeFetch s), nullDataSegment (if am.isStack = true then s.SS else s.DS),
        BitVec.add s.RIP (BitVec.ofNat 64 (nopMemLen pre am)), am.isRip, am.baseUsesRsp),
        afterFetches (beforeFetch s) (nopMemLen pre am + 1)) := hea
  rw [nop_m_form _ _ _ _ _ _ hctx.addr hctx.lock _ _ _ _ hea] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_scan_legacy1 s _ h pre 0x1F (am.modrm 0 :: am.tail) (nopPrefix_scanPrefix hpre)
    (by decide) (by omega) hcode hlow' hdecode
    (in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma)

end X86Proofs
