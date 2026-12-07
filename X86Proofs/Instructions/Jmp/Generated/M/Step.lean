import X86Proofs.Step.AfterStep
import X86Proofs.Instructions.Call.Step
import X86Proofs.Instructions.Jmp.Generated.M.Decode
import X86Proofs.Instructions.Jmp.Generated.M.Form

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem jmp_m64_step [Bindings] [MemoryModel σ] [DataModel σ] [StackModel σ]
    (s : X86.State σ) (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 8)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (am : AddrMode) (hv : am.Valid) (hctx : SegAddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am)
    (hcode : BytesAt s s.RIP (pre ++ 0xFF :: am.modrm 4 :: am.tail))
    (hlow : s.RIP.toNat + (pre.length + 2 + am.tail.length) ≤ memoryLimit σ)
    (hread : DataReadable s (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt s (pre.length + 2 + am.tail.length))) 8)
    (htarget : ((Operand.mem (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt s (pre.length + 2 + am.tail.length))) :
      Operand 64).read s).toNat < memoryLimit σ) :
    let len := pre.length + 2 + am.tail.length
    X86.Machine.step s translation events = some (.next (afterStep s len fun t =>
      jumpState (dataAccess t "load") (BitVec.add s.RIP (BitVec.ofNat 64 len))
        ((Operand.mem (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt s len)) : Operand 64).read s))) := by
  intro len
  have hlen' : (pre ++ 0xFF :: am.modrm 4 :: am.tail).length = len := by simp [len]; omega
  have hlow' : s.RIP.toNat + (pre ++ 0xFF :: am.modrm 4 :: am.tail).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have h5 := am.tail_length_le
  have hdecode := decodeLegacy0_run_of_FF_jmp_memory s h _ pre.length (am.modrm 4)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) (AddrMode.modrmReg_modrm _ _) hcode
    hlow' (getElem?_pre_op _ _ _ _) (getElem?_pre_modrm _ _ _ _) (by omega) _ hrex2
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hea := stackMem_ea s h pre 0xFF 4 am hv _ hctx hcode hlow' (by omega)
  rw [show pre.length + 3 + am.tail.length = len + 1 by omega] at hea
  let t := afterFetches (beforeFetch s) (len + 1)
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 len))
  rw [AddrMode.addr_of_gpr rfl] at hrip
  rw [jmp_m_form _ t _ _ _ _ hctx.mode64 haddr hlock _ _ _ _ _ hea hrip _
    (stackMem_segAccess h hctx _) (h.dataReadyAt _) (hread.of_external_eq rfl) htarget] at hdecode
  have hmode : In64BitMode t := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_scan_legacy0 s _ h pre 0xFF _ hpre (legacyOpcode_of_check _ ⟨by decide, by decide⟩)
    (by omega) hcode hlow' hdecode (hmode.of_cs_lma_eq rfl rfl)

theorem jmp_m64_a32_step [Bindings] [MemoryModel σ] [DataModel σ] [StackModel σ]
    (s : X86.State σ) (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 8)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 32)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (am : AddrMode) (hv : am.Valid) (hctx : SegAddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am)
    (hcode : BytesAt s s.RIP (pre ++ 0xFF :: am.modrm 4 :: am.tail))
    (hlow : s.RIP.toNat + (pre.length + 2 + am.tail.length) ≤ memoryLimit σ)
    (hread : DataReadable s (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt32 s (pre.length + 2 + am.tail.length))) 8)
    (htarget : ((Operand.mem (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt32 s (pre.length + 2 + am.tail.length))) :
      Operand 64).read s).toNat < memoryLimit σ) :
    let len := pre.length + 2 + am.tail.length
    X86.Machine.step s translation events = some (.next (afterStep s len fun t =>
      jumpState (dataAccess t "load") (BitVec.add s.RIP (BitVec.ofNat 64 len))
        ((Operand.mem (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt32 s len)) : Operand 64).read s))) := by
  intro len
  have hlen' : (pre ++ 0xFF :: am.modrm 4 :: am.tail).length = len := by simp [len]; omega
  have hlow' : s.RIP.toNat + (pre ++ 0xFF :: am.modrm 4 :: am.tail).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have h5 := am.tail_length_le
  have hdecode := decodeLegacy0_run_of_FF_jmp_memory s h _ pre.length (am.modrm 4)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) (AddrMode.modrmReg_modrm _ _) hcode
    hlow' (getElem?_pre_op _ _ _ _) (getElem?_pre_modrm _ _ _ _) (by omega) _ hrex2
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hea := stackMem_ea32 s h pre 0xFF 4 am hv _ hctx hcode hlow' (by omega)
  rw [show pre.length + 3 + am.tail.length = len + 1 by omega] at hea
  let t := afterFetches (beforeFetch s) (len + 1)
  have hrip := handleRIPRelativeAddress_addrMode32_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 len))
  rw [AddrMode.addr32_of_gpr rfl] at hrip
  rw [jmp_m_form _ t _ _ _ _ hctx.mode64 haddr hlock _ _ _ _ _ hea hrip _
    (stackMem_segAccess h hctx _) (h.dataReadyAt _) (hread.of_external_eq rfl) htarget] at hdecode
  have hmode : In64BitMode t := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_scan_legacy0 s _ h pre 0xFF _ hpre (legacyOpcode_of_check _ ⟨by decide, by decide⟩)
    (by omega) hcode hlow' hdecode (hmode.of_cs_lma_eq rfl rfl)

end X86Proofs
