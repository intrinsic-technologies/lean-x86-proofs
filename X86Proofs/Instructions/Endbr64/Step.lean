import X86Proofs.Step.AfterStep
import X86Proofs.Step.LegacyStep
import X86Proofs.Instructions.Nop.Step
import X86Proofs.Instructions.Endbr64.Decode
import X86Proofs.Instructions.Endbr64.Model

/-!
# ENDBR64: step theorems

`endbr64_step`: on any machine whose ready states have end-branch tracking off
(`EndBranchModel`), for a prefix list `pre` of at most 12 bytes that the scan covers and that
scans to `rep_prefix = 243` (the last of `F2`/`F3` in it is `F3`), no LOCK and no REX2, one `step`
only moves RIP past `pre 0F 1E FA`, whether CPUID reports CET_SS (`ENDBR64`, with
end-branch tracking off: `CR4.CET` is clear in a ready state) or not (a reserved NOP). The step
facts are `withNextIP`'s (`Instructions/Nop/Step.lean`).
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

/-- The step of `ENDBR64` (`pre 0F 1E FA`, for a prefix list `pre` of at most 12 bytes that the
scan covers and that scans to `rep_prefix = 243`, no LOCK and no REX2), on any machine with
end-branch tracking off in its ready states: one `step` only moves RIP. -/
theorem endbr64_step [Bindings] [MemoryModel σ] [EndBranchModel σ] (s : X86.State σ)
    (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 12)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hrep : (scanContext s.DS (PrefixSegments.ofState s) pre).rep_prefix = 243)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (hcode : BytesAt s s.RIP (pre ++ [0x0F, 0x1E, 0xFA]))
    (hlow : s.RIP.toNat + (pre.length + 3) ≤ memoryLimit σ) :
    X86.Machine.step s translation events = some (.next (afterStep s (pre.length + 3) fun t =>
      withNextIP t (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3))))) := by
  have hlen' : (pre ++ [0x0F, 0x1E, 0xFA]).length = pre.length + 3 := by simp
  have hlow' : s.RIP.toNat + (pre ++ [0x0F, 0x1E, 0xFA]).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  obtain ⟨cet, hc⟩ := h.features.cetSS
  have hdecode := decodeLegacy1_run_of_endbr64 s h cet hc _ (pre.length + 1) hcode hlow'
    (getElem?_pre_esc_op _ _ _ _) (getElem?_pre_esc_modrm _ _ _ _) (by omega) _ hrex2 hrep
  have hform : (if cet then
      X86.Instructions.ENDBR64 (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 1 + 2)))
        (scanContext s.DS (PrefixSegments.ofState s) pre)
    else X86.Instructions.NOP_GPRv_GPRv_0F1E
      (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 1 + 2)))
        (scanContext s.DS (PrefixSegments.ofState s) pre)).run
      (afterFetches (beforeFetch s) (pre.length + 1 + 3)) =
      (.ok (), withNextIP (afterFetches (beforeFetch s) (pre.length + 1 + 3))
        (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 1 + 2)))) := by
    cases cet
    · exact nop_0F1E_form _ _ _ hlock
    · exact endbr64_form_of_cet _ _ _ hlock
        (reportsCPUFeature_of_sameControls (s := s)
          (t := afterFetches (beforeFetch s) (pre.length + 1 + 3))
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hc)
        (show 0 ≤ s.CPL ∧ s.CPL ≤ 3 from EndBranchModel.modelReady_cpl h.model)
        (show s.CR4.extractLsb' 23 1 = 0 from EndBranchModel.modelReady_cet h.model)
  rw [hform, show pre.length + 1 + 2 = pre.length + 3 by omega] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_scan_legacy1 s _ h pre 0x1E [0xFA] hpre ⟨by decide, by decide⟩ (by omega) hcode
    hlow' hdecode ((hmode (pre.length + 1 + 3)).of_cs_lma_eq rfl rfl)

end X86Proofs
