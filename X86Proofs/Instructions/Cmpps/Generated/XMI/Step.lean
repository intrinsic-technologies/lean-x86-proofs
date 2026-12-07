import X86Proofs.Step.AfterStep
import X86Proofs.Step.FetchImm
import X86Proofs.Program.ReadWrite.Float
import X86Proofs.Instructions.Cmpps.Generated.XMI.Decode
import X86Proofs.Instructions.Cmpps.Generated.XMI.Form

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : X86.Helpers.Translate_Linear_To_Physical.Semantics σ]
  [events : X86.Helpers.Handle_Vectored_Event.Semantics σ]

theorem cmpps_xmm_m128_imm8_step [Bindings] [MemoryModel σ] [DataModel σ] (s : X86.State σ) (h : ReadyToStep s)
    (hsse : Prelude.SupportedSSE Bindings.processor s)
    (hfeat : Prelude.ReportsCPUFeature Bindings.processor s CPUID_SSE_Encoding true)
    (pre : List UInt8) (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 6)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hosz : (scanContext s.DS (PrefixSegments.ofState s) pre).osz_prefix_present = false)
    (hrep : (scanContext s.DS (PrefixSegments.ofState s) pre).rep_prefix = 0)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (hvex : (scanContext s.DS (PrefixSegments.ofState s) pre).vex_prefix_present = false)
    (hevex : (scanContext s.DS (PrefixSegments.ofState s) pre).evex_prefix_present = false)
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hctx : SegAddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am) (imm : BitVec 8)
    (hcode : BytesAt s s.RIP (pre ++ 0x0F :: 0xC2 :: am.modrm reg :: (am.tail ++ immBytes 8 imm)))
    (hlow : s.RIP.toNat + (pre.length + 4 + am.tail.length) ≤ memoryLimit σ)
    (halign : (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt s (pre.length + 4 + am.tail.length))).toNat % 16 = 0)
    (hread : DataReadable s (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt s (pre.length + 4 + am.tail.length))) 16)
    (hm : MxcsrPre s)
    (hok : cmpfpOk 32 s.MXCSR
      ((Operand.xmm (gprNumber (scanContext s.DS (PrefixSegments.ofState s) pre).rex_r4 (scanContext s.DS (PrefixSegments.ofState s) pre).rex_r3 reg) : Operand 128).read s)
      ((Operand.mem (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt s (pre.length + 4 + am.tail.length))) : Operand 128).read s) imm) :
    let ctx := scanContext s.DS (PrefixSegments.ofState s) pre
    let addr := segAddr ctx (am.addrAt s (pre.length + 4 + am.tail.length))
    let dst : Operand 128 := .xmm (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
    X86.Machine.step s translation events = some (.next (afterStep s (pre.length + 4 + am.tail.length) fun t =>
      writeResult ((Operand.mxcsr : Operand 32).write (dataAccess t "load")
          (mxOr t.MXCSR (cmpfpFlags 32 t.MXCSR (dst.read s)
            ((Operand.mem addr : Operand 128).read s) imm)))
        dst (cmpfpSpec 32 t.MXCSR (dst.read s) ((Operand.mem addr : Operand 128).read s) imm)
        (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 4 + am.tail.length))))) := by
  intro ctx addr dst
  have h5 := am.tail_length_le
  have hlen' : (pre ++ 0x0F :: 0xC2 :: am.modrm reg :: (am.tail ++ immBytes 8 imm)).length =
      pre.length + 4 + am.tail.length := by simp; omega
  have hlow' : s.RIP.toNat +
      (pre ++ 0x0F :: 0xC2 :: am.modrm reg :: (am.tail ++ immBytes 8 imm)).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have hcode2 : BytesAt s s.RIP
      ((pre ++ [0x0F]) ++ 0xC2 :: am.modrm reg :: (am.tail ++ immBytes 8 imm)) := by
    simpa using hcode
  have hlen2 : ((pre ++ [0x0F]) ++ 0xC2 :: am.modrm reg :: (am.tail ++ immBytes 8 imm)).length =
      pre.length + 4 + am.tail.length := by simp; omega
  have hlow2 : s.RIP.toNat +
      ((pre ++ [0x0F]) ++ 0xC2 :: am.modrm reg :: (am.tail ++ immBytes 8 imm)).length ≤ memoryLimit σ := by
    rw [hlen2]; exact hlow
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hsse' (k : Nat) : Prelude.SupportedSSE Bindings.processor (afterFetches (beforeFetch s) k) :=
    SupportedSSE.of_sameControls (s := s) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      hsse
  have hdecode := decodeLegacy1_run_of_C2_memory s h hfeat _ (pre.length + 1) (am.modrm reg)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) hcode hlow'
    (getElem?_pre_esc_op _ _ _ _) (getElem?_pre_esc_modrm _ _ _ _) (by omega) _
    hrex2 hosz hrep
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmReg_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hea := memAlu_ea_seg_data s h (pre ++ [0x0F]) 0xC2 reg am hv (immBytes 8 imm) _ hctx
    hcode2 hlow2 (by simp; omega)
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP
      ((pre ++ [0x0F]) ++ 0xC2 :: am.modrm reg :: (am.tail ++ immBytes 8 imm)) := hcode2
  have hfetch := memFetch_run_of_bytesAt_imm (beforeFetch s)
    ((pre ++ [0x0F]).length + 3 + am.tail.length) h.fetchReady hc hlow2 8 (by decide) imm
    ((pre ++ [0x0F]).length + 2 + am.tail.length)
    (getElem?_pre_imm (pre ++ [0x0F]) 0xC2 (am.modrm reg) am.tail imm)
    (by rw [hlen2]; simp; omega) (by simp; omega)
  simp only [show (pre ++ [(0x0F : UInt8)]).length = pre.length + 1 by simp] at hea hfetch
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 4 + am.tail.length)))
  rw [AddrMode.addr_of_gpr rfl] at hrip
  have hrip' : Handle_RIP_Relative_Address 64 am.isRip (am.offset (beforeFetch s))
      (BitVec.add (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 1 + 2 + am.tail.length))) 1#64) =
        .ok (am.addrAt s (pre.length + 4 + am.tail.length)) := by
    rw [add_ofNat_add,
      show pre.length + 1 + 2 + am.tail.length + 1 = pre.length + 4 + am.tail.length by omega]
    exact hrip
  rw [cmpps_xmm_m128_imm8_form _ _ _ _ _ _ _ _ haddr hlock hosz hrep hvex hevex
    _ _ _ _ _ _ hea hfetch hrip' _ (memAlu_segAccess_data h hctx _) (memAlu_dataReady_data h _)
    (hmode _) (hmode _) (hsse' _) halign hread.low hread.mem hm hok,
    add_ofNat_add,
    show pre.length + 1 + 2 + am.tail.length + 1 = pre.length + 4 + am.tail.length by omega,
    show pre.length + 1 + 3 + am.tail.length + 8 / 8 = pre.length + 4 + am.tail.length + 1 by omega]
    at hdecode
  simp only [Operand.read_afterFetches, Operand.read_beforeFetch] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_scan_legacy1 s _ h pre 0xC2 _ hpre ⟨by decide, by decide⟩ (by omega) hcode
    hlow' hdecode ((hmode (pre.length + 4 + am.tail.length + 1)).of_cs_lma_eq rfl rfl)

theorem cmpps_xmm_m128_imm8_a32_step [Bindings] [MemoryModel σ] [DataModel σ] (s : X86.State σ) (h : ReadyToStep s)
    (hsse : Prelude.SupportedSSE Bindings.processor s)
    (hfeat : Prelude.ReportsCPUFeature Bindings.processor s CPUID_SSE_Encoding true)
    (pre : List UInt8) (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 6)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 32)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hosz : (scanContext s.DS (PrefixSegments.ofState s) pre).osz_prefix_present = false)
    (hrep : (scanContext s.DS (PrefixSegments.ofState s) pre).rep_prefix = 0)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (hvex : (scanContext s.DS (PrefixSegments.ofState s) pre).vex_prefix_present = false)
    (hevex : (scanContext s.DS (PrefixSegments.ofState s) pre).evex_prefix_present = false)
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hctx : SegAddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am) (imm : BitVec 8)
    (hcode : BytesAt s s.RIP (pre ++ 0x0F :: 0xC2 :: am.modrm reg :: (am.tail ++ immBytes 8 imm)))
    (hlow : s.RIP.toNat + (pre.length + 4 + am.tail.length) ≤ memoryLimit σ)
    (halign : (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt32 s (pre.length + 4 + am.tail.length))).toNat % 16 = 0)
    (hread : DataReadable s (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt32 s (pre.length + 4 + am.tail.length))) 16)
    (hm : MxcsrPre s)
    (hok : cmpfpOk 32 s.MXCSR
      ((Operand.xmm (gprNumber (scanContext s.DS (PrefixSegments.ofState s) pre).rex_r4 (scanContext s.DS (PrefixSegments.ofState s) pre).rex_r3 reg) : Operand 128).read s)
      ((Operand.mem (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt32 s (pre.length + 4 + am.tail.length))) : Operand 128).read s) imm) :
    let ctx := scanContext s.DS (PrefixSegments.ofState s) pre
    let addr := segAddr ctx (am.addrAt32 s (pre.length + 4 + am.tail.length))
    let dst : Operand 128 := .xmm (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
    X86.Machine.step s translation events = some (.next (afterStep s (pre.length + 4 + am.tail.length) fun t =>
      writeResult ((Operand.mxcsr : Operand 32).write (dataAccess t "load")
          (mxOr t.MXCSR (cmpfpFlags 32 t.MXCSR (dst.read s)
            ((Operand.mem addr : Operand 128).read s) imm)))
        dst (cmpfpSpec 32 t.MXCSR (dst.read s) ((Operand.mem addr : Operand 128).read s) imm)
        (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 4 + am.tail.length))))) := by
  intro ctx addr dst
  have h5 := am.tail_length_le
  have hlen' : (pre ++ 0x0F :: 0xC2 :: am.modrm reg :: (am.tail ++ immBytes 8 imm)).length =
      pre.length + 4 + am.tail.length := by simp; omega
  have hlow' : s.RIP.toNat +
      (pre ++ 0x0F :: 0xC2 :: am.modrm reg :: (am.tail ++ immBytes 8 imm)).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have hcode2 : BytesAt s s.RIP
      ((pre ++ [0x0F]) ++ 0xC2 :: am.modrm reg :: (am.tail ++ immBytes 8 imm)) := by
    simpa using hcode
  have hlen2 : ((pre ++ [0x0F]) ++ 0xC2 :: am.modrm reg :: (am.tail ++ immBytes 8 imm)).length =
      pre.length + 4 + am.tail.length := by simp; omega
  have hlow2 : s.RIP.toNat +
      ((pre ++ [0x0F]) ++ 0xC2 :: am.modrm reg :: (am.tail ++ immBytes 8 imm)).length ≤ memoryLimit σ := by
    rw [hlen2]; exact hlow
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hsse' (k : Nat) : Prelude.SupportedSSE Bindings.processor (afterFetches (beforeFetch s) k) :=
    SupportedSSE.of_sameControls (s := s) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      hsse
  have hdecode := decodeLegacy1_run_of_C2_memory s h hfeat _ (pre.length + 1) (am.modrm reg)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) hcode hlow'
    (getElem?_pre_esc_op _ _ _ _) (getElem?_pre_esc_modrm _ _ _ _) (by omega) _
    hrex2 hosz hrep
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmReg_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hea := memAlu_ea32_seg_data s h (pre ++ [0x0F]) 0xC2 reg am hv (immBytes 8 imm) _ hctx
    hcode2 hlow2 (by simp; omega)
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP
      ((pre ++ [0x0F]) ++ 0xC2 :: am.modrm reg :: (am.tail ++ immBytes 8 imm)) := hcode2
  have hfetch := memFetch_run_of_bytesAt_imm (beforeFetch s)
    ((pre ++ [0x0F]).length + 3 + am.tail.length) h.fetchReady hc hlow2 8 (by decide) imm
    ((pre ++ [0x0F]).length + 2 + am.tail.length)
    (getElem?_pre_imm (pre ++ [0x0F]) 0xC2 (am.modrm reg) am.tail imm)
    (by rw [hlen2]; simp; omega) (by simp; omega)
  simp only [show (pre ++ [(0x0F : UInt8)]).length = pre.length + 1 by simp] at hea hfetch
  have hrip := handleRIPRelativeAddress_addrMode32_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 4 + am.tail.length)))
  rw [AddrMode.addr32_of_gpr rfl] at hrip
  have hrip' : Handle_RIP_Relative_Address 32 am.isRip (am.offset32 (beforeFetch s))
      (BitVec.add (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 1 + 2 + am.tail.length))) 1#64) =
        .ok (am.addrAt32 s (pre.length + 4 + am.tail.length)) := by
    rw [add_ofNat_add,
      show pre.length + 1 + 2 + am.tail.length + 1 = pre.length + 4 + am.tail.length by omega]
    exact hrip
  rw [cmpps_xmm_m128_imm8_form _ _ _ _ _ _ _ _ haddr hlock hosz hrep hvex hevex
    _ _ _ _ _ _ hea hfetch hrip' _ (memAlu_segAccess_data h hctx _) (memAlu_dataReady_data h _)
    (hmode _) (hmode _) (hsse' _) halign hread.low hread.mem hm hok,
    add_ofNat_add,
    show pre.length + 1 + 2 + am.tail.length + 1 = pre.length + 4 + am.tail.length by omega,
    show pre.length + 1 + 3 + am.tail.length + 8 / 8 = pre.length + 4 + am.tail.length + 1 by omega]
    at hdecode
  simp only [Operand.read_afterFetches, Operand.read_beforeFetch] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_scan_legacy1 s _ h pre 0xC2 _ hpre ⟨by decide, by decide⟩ (by omega) hcode
    hlow' hdecode ((hmode (pre.length + 4 + am.tail.length + 1)).of_cs_lma_eq rfl rfl)

end X86Proofs
