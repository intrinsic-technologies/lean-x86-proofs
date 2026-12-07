
import X86Proofs.Step.AfterStep
import X86Proofs.Instructions.Clc.Generated.Flags.Decode
import X86Proofs.Instructions.Clc.Generated.Flags.Form

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem clc_step [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 13)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (hcode : BytesAt s s.RIP (pre ++ [0xF8]))
    (hlow : s.RIP.toNat + (pre.length + 1) ≤ memoryLimit σ) :
    X86.Machine.step s translation events = some (.next (afterStep s (pre.length + 1) fun t =>
      writeFlagsOutputs t (clcSpec (StatusFlags.ofRFLAGS s.RFLAGS)) 0
        (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 1))))) := by
  have hlen' : (pre ++ [0xF8]).length = pre.length + 1 := by simp
  have hlow' : s.RIP.toNat + (pre ++ [0xF8]).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hdecode := decodeLegacy0_run_of_F8_clc s h _ hrex2 _ pre.length (by omega)
    (by simp) hcode hlow'
  rw [clc_form _ _ _ hlock] at hdecode
  simp only [afterFetches_RFLAGS, beforeFetch_RFLAGS] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_scan_legacy0 s _ h pre 0xF8 [] hpre
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) (by omega) hcode hlow' hdecode
    ((hmode (pre.length + 2)).of_cs_lma_eq rfl rfl)

end X86Proofs
