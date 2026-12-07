import X86Proofs.Step.AfterStep
import X86Proofs.Program.ReadWrite.Sse
import X86Proofs.Instructions.Maskmovdqu.Generated.XX.Decode
import X86Proofs.Instructions.Maskmovdqu.Generated.XX.Form

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

theorem maskmovdqu_xmm_xmm_step [Bindings] (s : RamState) (h : ReadyToStep s)
    (hsse : Prelude.SupportedSSE Bindings.processor s)
    (hfeat : Prelude.ReportsCPUFeature Bindings.processor s CPUID_SSE2_Encoding true)
    (pre : List UInt8) (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 8)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hosz : (scanContext s.DS (PrefixSegments.ofState s) pre).osz_prefix_present = true)
    (hrep : (scanContext s.DS (PrefixSegments.ofState s) pre).rep_prefix = 0)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (hevex : (scanContext s.DS (PrefixSegments.ofState s) pre).evex_prefix_present = false)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hm64 : (scanContext s.DS (PrefixSegments.ofState s) pre).is_mode64 = true)
    (hsr : (scanContext s.DS (PrefixSegments.ofState s) pre).seg_prefix_present = true →
      SegReady (scanContext s.DS (PrefixSegments.ofState s) pre).segment)
    (modrm : UInt8) (hmod : modrmMod modrm = 3)
    (hcode : BytesAt s s.RIP (pre ++ [0x0F, 0xF7, modrm]))
    (hlow : s.RIP.toNat + (pre.length + 3) ≤ 2^32)
    (hw : MemWritable s (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (rdi.read s)) 16) :
    let ctx := scanContext s.DS (PrefixSegments.ofState s) pre
    let src : Operand 128 := .xmm (gprNumber ctx.rex_r4 ctx.rex_r3 (modrmReg modrm))
    let mask : Operand 128 := .xmm (gprNumber ctx.rex_b4 ctx.rex_b3 (modrmRm modrm))
    X86.Machine.step s = some (.next (afterStep s (pre.length + 3)
      (maskmovState (segAddr ctx (rdi.read s)) (src.read s) (mask.read s)
        (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3)))))) := by
  intro ctx src mask
  have hlen' : (pre ++ [0x0F, 0xF7, modrm]).length = pre.length + 3 := by simp
  have hlow' : s.RIP.toNat + (pre ++ [0x0F, 0xF7, modrm]).length ≤ 2^32 := by
    rw [hlen']; exact hlow
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hsse' (k : Nat) :
      Prelude.SupportedSSE Bindings.processor (afterFetches (beforeFetch s) k) :=
    SupportedSSE.of_sameControls (s := s)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hsse
  have hdecode := decodeLegacy1_run_of_F7_66_register s h hfeat _ (pre.length + 1) modrm hmod hcode
    hlow' (getElem?_pre_esc_op _ _ _ _) (getElem?_pre_esc_modrm _ _ _ _) (by omega) _
    hrex2 hosz
  rw [show modrmMod modrm = 3 from hmod,
    maskmovdqu_xmm_xmm_form _ _ _ _ _ (hmode _) (hsse' _) hrep hlock hevex haddr hm64 hsr
      (memAlu_dataReady h _) h.ram.cpu.ds h.ram.cpu.ss (hw.of_external_eq rfl),
    show pre.length + 1 + 2 = pre.length + 3 by omega] at hdecode
  simp only [Operand.read_afterFetches, Operand.read_beforeFetch] at hdecode
  apply eq_of_finishDecoded (fun t : RamState => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_scan_legacy1 s _ h pre 0xF7 [modrm] hpre ⟨by decide, by decide⟩ (by omega)
    hcode hlow' hdecode ((hmode (pre.length + 1 + 3)).of_cs_lma_eq rfl rfl)

end X86Proofs
