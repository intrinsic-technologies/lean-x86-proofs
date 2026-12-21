import X86Proofs.Step.AfterStep
import X86Proofs.Instructions.Pause.Decode

/-!
# PAUSE: step theorems

`pause_step`: on any machine with a memory model, for a prefix list of at most 13 bytes that the
scan covers, whose repeat prefix in effect is `F3` (`rep_prefix = 243`) and that has no LOCK and no
REX2, outside VMX non-root operation, one `step` only moves RIP past the instruction (as a NOP:
`withNextIP`, whose step facts are `Instructions/Nop/Step.lean`'s).
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

/-- The step of `PAUSE` (`90` under a prefix list of at most 13 bytes that scans to
`rep_prefix = 243`, no LOCK and no REX2, outside VMX non-root operation): one `step` only moves
RIP. -/
theorem pause_step {σ : Type} [PhysicalMemory σ] [Bindings]
    [translation : Translate_Linear_To_Physical.Semantics σ]
    [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] (s : X86.State σ)
    (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 13)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hrep : (scanContext s.DS (PrefixSegments.ofState s) pre).rep_prefix = 243)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (hvmx : s.VMX_Operation_Mode ≠ VMX_Operation_Type.VMX_Non_Root)
    (hcode : BytesAt s s.RIP (pre ++ [0x90]))
    (hlow : s.RIP.toNat + (pre.length + 1) ≤ memoryLimit σ) :
    X86.Machine.step s translation events = some (.next (afterStep s (pre.length + 1) fun t =>
      withNextIP t (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 1))))) := by
  have hlen' : (pre ++ [0x90]).length = pre.length + 1 := by simp
  have hlow' : s.RIP.toNat + (pre ++ [0x90]).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hdecode := decodeLegacy0_run_of_90_pause s h _ hrex2 hrep _ pre.length (by omega)
    (by simp) hcode hlow'
  rw [pause_form (afterFetches (beforeFetch s) (pre.length + 2)) _ _ hlock hvmx] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_scan_legacy0 s _ h pre 0x90 [] hpre
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) (by omega) hcode hlow' hdecode
    ((hmode (pre.length + 2)).of_cs_lma_eq rfl rfl)

end X86Proofs
