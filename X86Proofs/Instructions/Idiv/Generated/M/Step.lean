import X86Proofs.Step.AfterStep
import X86Proofs.Instructions.Idiv.Generated.M.Decode
import X86Proofs.Instructions.Idiv.Generated.M.Form

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem idiv_m_step_data [Bindings] [MemoryModel σ] [DataModel σ]
    (s : X86.State σ) (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 8) (n : Nat) (hn : n = 64 ∨ n = 32)
    (hsize : (scanContext s.DS (PrefixSegments.ofState s) pre).operand_size = n)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (am : AddrMode) (hv : am.Valid) (hctx : SegAddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am)
    (hcode : BytesAt s s.RIP (pre ++ 0xF7 :: am.modrm 7 :: am.tail))
    (hlow : s.RIP.toNat + (pre.length + 2 + am.tail.length) ≤ memoryLimit σ)
    (hread : DataReadable s (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt s (pre.length + 2 + am.tail.length)))
      (n / 8))
    (hdef : IdivDefined ((Operand.reg 2 : Operand n).read s ++ (Operand.reg 0 : Operand n).read s)
        ((Operand.mem (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre)
        (am.addrAt s (pre.length + 2 + am.tail.length))) : Operand n).read s)) :
    let addr := segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt s (pre.length + 2 + am.tail.length))
    X86.Machine.step s translation events = some (.next (afterStep s (pre.length + 2 + am.tail.length) fun t =>
      let u := dataAccess t "load"
      let r := idivSpec (fun i => oracleBit (oracleSkip u.oracle i))
            ((Operand.reg 2 : Operand n).read t ++ (Operand.reg 0 : Operand n).read t)
            ((Operand.mem addr : Operand n).read t)
      writePairOutputs u 2 0 r.2.1 r.1 r.2.2 6 (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length))))) := by
  intro addr
  have hlen' : (pre ++ 0xF7 :: am.modrm 7 :: am.tail).length = pre.length + 2 + am.tail.length := by
    simp; omega
  have hlow' :
      s.RIP.toNat + (pre ++ 0xF7 :: am.modrm 7 :: am.tail).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have h5 := am.tail_length_le
  have hdecode := decodeLegacy0_run_of_F7_idiv_memory s h _ pre.length (am.modrm 7)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) (AddrMode.modrmReg_modrm _ _)
    hcode hlow' (getElem?_pre_op _ _ _ _) (getElem?_pre_modrm _ _ _ _) (by omega) _ hrex2
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hea := memAlu_ea_seg_data s h pre 0xF7 7 am hv [] _ hctx (by simpa using hcode)
    (by simpa using hlow') (by omega)
  rw [show pre.length + 3 + am.tail.length = pre.length + 2 + am.tail.length + 1 by omega] at hea
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length)))
  rw [AddrMode.addr_of_gpr rfl] at hrip
  have hdef' : IdivDefined
      ((Operand.reg 2 : Operand n).read (afterFetches (beforeFetch s) (pre.length + 2 + am.tail.length + 1)) ++
        (Operand.reg 0 : Operand n).read (afterFetches (beforeFetch s) (pre.length + 2 + am.tail.length + 1)))
      ((Operand.mem addr : Operand n).read (afterFetches (beforeFetch s) (pre.length + 2 + am.tail.length + 1))) := by
    simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    exact hdef
  rw [idiv_m_form _ _ _ _ _ _ n hn hsize haddr hlock _ _ _ _ _ hea hrip _
    (memAlu_segAccess_data h hctx _) (memAlu_dataReady_data h _) hread.low hread.mem hdef'] at hdecode
  have hmode : In64BitMode (afterFetches (beforeFetch s) (pre.length + 2 + am.tail.length + 1)) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_scan_legacy0 s _ h pre 0xF7 _ hpre (legacyOpcode_of_check _ ⟨by decide, by decide⟩)
    (by omega) hcode hlow' hdecode (hmode.of_cs_lma_eq rfl rfl)

theorem idiv_m_step [Bindings]
    (s : RamState) (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 8) (n : Nat) (hn : n = 64 ∨ n = 32)
    (hsize : (scanContext s.DS (PrefixSegments.ofState s) pre).operand_size = n)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (am : AddrMode) (hv : am.Valid) (hctx : SegAddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am)
    (hcode : BytesAt s s.RIP (pre ++ 0xF7 :: am.modrm 7 :: am.tail))
    (hlow : s.RIP.toNat + (pre.length + 2 + am.tail.length) ≤ 2^32)
    (hread : MemReadable s (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt s (pre.length + 2 + am.tail.length)))
      (n / 8))
    (hdef : IdivDefined ((Operand.reg 2 : Operand n).read s ++ (Operand.reg 0 : Operand n).read s)
        ((Operand.mem (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre)
        (am.addrAt s (pre.length + 2 + am.tail.length))) : Operand n).read s)) :
    let addr := segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt s (pre.length + 2 + am.tail.length))
    X86.Machine.step s = some (.next (afterStep s (pre.length + 2 + am.tail.length) fun t =>
      let u := dataAccess t "load"
      let r := idivSpec (fun i => oracleBit (oracleSkip u.oracle i))
            ((Operand.reg 2 : Operand n).read t ++ (Operand.reg 0 : Operand n).read t)
            ((Operand.mem addr : Operand n).read t)
      writePairOutputs u 2 0 r.2.1 r.1 r.2.2 6 (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length))))) :=
  idiv_m_step_data s h pre hpre hlen n hn hsize haddr hrex2 hlock am hv hctx hcode hlow
    hread.readable hdef

theorem idiv_m16_step_data [Bindings] [MemoryModel σ] [DataModel σ]
    (s : X86.State σ) (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 8)
    (hsize : (scanContext s.DS (PrefixSegments.ofState s) pre).operand_size = 16)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (am : AddrMode) (hv : am.Valid) (hctx : SegAddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am)
    (hcode : BytesAt s s.RIP (pre ++ 0xF7 :: am.modrm 7 :: am.tail))
    (hlow : s.RIP.toNat + (pre.length + 2 + am.tail.length) ≤ memoryLimit σ)
    (hread : DataReadable s (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt s (pre.length + 2 + am.tail.length)))
      2)
    (hdef : IdivDefined ((Operand.reg 2 : Operand 16).read s ++ (Operand.reg 0 : Operand 16).read s)
        ((Operand.mem (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre)
        (am.addrAt s (pre.length + 2 + am.tail.length))) : Operand 16).read s)) :
    let addr := segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt s (pre.length + 2 + am.tail.length))
    X86.Machine.step s translation events = some (.next (afterStep s (pre.length + 2 + am.tail.length) fun t =>
      let u := dataAccess t "load"
      let r := idivSpec (fun i => oracleBit (oracleSkip u.oracle i))
            ((Operand.reg 2 : Operand 16).read t ++ (Operand.reg 0 : Operand 16).read t)
            ((Operand.mem addr : Operand 16).read t)
      writePairOutputs u 2 0 r.2.1 r.1 r.2.2 6 (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length))))) := by
  intro addr
  have hlen' : (pre ++ 0xF7 :: am.modrm 7 :: am.tail).length = pre.length + 2 + am.tail.length := by
    simp; omega
  have hlow' :
      s.RIP.toNat + (pre ++ 0xF7 :: am.modrm 7 :: am.tail).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have h5 := am.tail_length_le
  have hdecode := decodeLegacy0_run_of_F7_idiv_memory s h _ pre.length (am.modrm 7)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) (AddrMode.modrmReg_modrm _ _)
    hcode hlow' (getElem?_pre_op _ _ _ _) (getElem?_pre_modrm _ _ _ _) (by omega) _ hrex2
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hea := memAlu_ea_seg_data s h pre 0xF7 7 am hv [] _ hctx (by simpa using hcode)
    (by simpa using hlow') (by omega)
  rw [show pre.length + 3 + am.tail.length = pre.length + 2 + am.tail.length + 1 by omega] at hea
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length)))
  rw [AddrMode.addr_of_gpr rfl] at hrip
  have hdef' : IdivDefined
      ((Operand.reg 2 : Operand 16).read (afterFetches (beforeFetch s) (pre.length + 2 + am.tail.length + 1)) ++
        (Operand.reg 0 : Operand 16).read (afterFetches (beforeFetch s) (pre.length + 2 + am.tail.length + 1)))
      ((Operand.mem addr : Operand 16).read (afterFetches (beforeFetch s) (pre.length + 2 + am.tail.length + 1))) := by
    simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    exact hdef
  rw [idiv_m16_form _ _ _ _ _ _ hsize haddr hlock _ _ _ _ _ hea hrip _
    (memAlu_segAccess_data h hctx _) (memAlu_dataReady_data h _) hread.low hread.mem hdef'] at hdecode
  have hmode : In64BitMode (afterFetches (beforeFetch s) (pre.length + 2 + am.tail.length + 1)) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_scan_legacy0 s _ h pre 0xF7 _ hpre (legacyOpcode_of_check _ ⟨by decide, by decide⟩)
    (by omega) hcode hlow' hdecode (hmode.of_cs_lma_eq rfl rfl)

theorem idiv_m16_step [Bindings]
    (s : RamState) (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 8)
    (hsize : (scanContext s.DS (PrefixSegments.ofState s) pre).operand_size = 16)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (am : AddrMode) (hv : am.Valid) (hctx : SegAddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am)
    (hcode : BytesAt s s.RIP (pre ++ 0xF7 :: am.modrm 7 :: am.tail))
    (hlow : s.RIP.toNat + (pre.length + 2 + am.tail.length) ≤ 2^32)
    (hread : MemReadable s (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt s (pre.length + 2 + am.tail.length)))
      2)
    (hdef : IdivDefined ((Operand.reg 2 : Operand 16).read s ++ (Operand.reg 0 : Operand 16).read s)
        ((Operand.mem (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre)
        (am.addrAt s (pre.length + 2 + am.tail.length))) : Operand 16).read s)) :
    let addr := segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt s (pre.length + 2 + am.tail.length))
    X86.Machine.step s = some (.next (afterStep s (pre.length + 2 + am.tail.length) fun t =>
      let u := dataAccess t "load"
      let r := idivSpec (fun i => oracleBit (oracleSkip u.oracle i))
            ((Operand.reg 2 : Operand 16).read t ++ (Operand.reg 0 : Operand 16).read t)
            ((Operand.mem addr : Operand 16).read t)
      writePairOutputs u 2 0 r.2.1 r.1 r.2.2 6 (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length))))) :=
  idiv_m16_step_data s h pre hpre hlen hsize haddr hrex2 hlock am hv hctx hcode hlow
    hread.readable hdef

theorem idiv_m_a32_step_data [Bindings] [MemoryModel σ] [DataModel σ]
    (s : X86.State σ) (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 8) (n : Nat) (hn : n = 64 ∨ n = 32)
    (hsize : (scanContext s.DS (PrefixSegments.ofState s) pre).operand_size = n)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 32)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (am : AddrMode) (hv : am.Valid) (hctx : SegAddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am)
    (hcode : BytesAt s s.RIP (pre ++ 0xF7 :: am.modrm 7 :: am.tail))
    (hlow : s.RIP.toNat + (pre.length + 2 + am.tail.length) ≤ memoryLimit σ)
    (hread : DataReadable s (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt32 s (pre.length + 2 + am.tail.length)))
      (n / 8))
    (hdef : IdivDefined ((Operand.reg 2 : Operand n).read s ++ (Operand.reg 0 : Operand n).read s)
        ((Operand.mem (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre)
        (am.addrAt32 s (pre.length + 2 + am.tail.length))) : Operand n).read s)) :
    let addr := segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt32 s (pre.length + 2 + am.tail.length))
    X86.Machine.step s translation events = some (.next (afterStep s (pre.length + 2 + am.tail.length) fun t =>
      let u := dataAccess t "load"
      let r := idivSpec (fun i => oracleBit (oracleSkip u.oracle i))
            ((Operand.reg 2 : Operand n).read t ++ (Operand.reg 0 : Operand n).read t)
            ((Operand.mem addr : Operand n).read t)
      writePairOutputs u 2 0 r.2.1 r.1 r.2.2 6 (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length))))) := by
  intro addr
  have hlen' : (pre ++ 0xF7 :: am.modrm 7 :: am.tail).length = pre.length + 2 + am.tail.length := by
    simp; omega
  have hlow' :
      s.RIP.toNat + (pre ++ 0xF7 :: am.modrm 7 :: am.tail).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have h5 := am.tail_length_le
  have hdecode := decodeLegacy0_run_of_F7_idiv_memory s h _ pre.length (am.modrm 7)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) (AddrMode.modrmReg_modrm _ _)
    hcode hlow' (getElem?_pre_op _ _ _ _) (getElem?_pre_modrm _ _ _ _) (by omega) _ hrex2
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hea := memAlu_ea32_seg_data s h pre 0xF7 7 am hv [] _ hctx (by simpa using hcode)
    (by simpa using hlow') (by omega)
  rw [show pre.length + 3 + am.tail.length = pre.length + 2 + am.tail.length + 1 by omega] at hea
  have hrip := handleRIPRelativeAddress_addrMode32_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length)))
  rw [AddrMode.addr32_of_gpr rfl] at hrip
  have hdef' : IdivDefined
      ((Operand.reg 2 : Operand n).read (afterFetches (beforeFetch s) (pre.length + 2 + am.tail.length + 1)) ++
        (Operand.reg 0 : Operand n).read (afterFetches (beforeFetch s) (pre.length + 2 + am.tail.length + 1)))
      ((Operand.mem addr : Operand n).read (afterFetches (beforeFetch s) (pre.length + 2 + am.tail.length + 1))) := by
    simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    exact hdef
  rw [idiv_m_form _ _ _ _ _ _ n hn hsize haddr hlock _ _ _ _ _ hea hrip _
    (memAlu_segAccess_data h hctx _) (memAlu_dataReady_data h _) hread.low hread.mem hdef'] at hdecode
  have hmode : In64BitMode (afterFetches (beforeFetch s) (pre.length + 2 + am.tail.length + 1)) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_scan_legacy0 s _ h pre 0xF7 _ hpre (legacyOpcode_of_check _ ⟨by decide, by decide⟩)
    (by omega) hcode hlow' hdecode (hmode.of_cs_lma_eq rfl rfl)

theorem idiv_m_a32_step [Bindings]
    (s : RamState) (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 8) (n : Nat) (hn : n = 64 ∨ n = 32)
    (hsize : (scanContext s.DS (PrefixSegments.ofState s) pre).operand_size = n)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 32)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (am : AddrMode) (hv : am.Valid) (hctx : SegAddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am)
    (hcode : BytesAt s s.RIP (pre ++ 0xF7 :: am.modrm 7 :: am.tail))
    (hlow : s.RIP.toNat + (pre.length + 2 + am.tail.length) ≤ 2^32)
    (hread : MemReadable s (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt32 s (pre.length + 2 + am.tail.length)))
      (n / 8))
    (hdef : IdivDefined ((Operand.reg 2 : Operand n).read s ++ (Operand.reg 0 : Operand n).read s)
        ((Operand.mem (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre)
        (am.addrAt32 s (pre.length + 2 + am.tail.length))) : Operand n).read s)) :
    let addr := segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt32 s (pre.length + 2 + am.tail.length))
    X86.Machine.step s = some (.next (afterStep s (pre.length + 2 + am.tail.length) fun t =>
      let u := dataAccess t "load"
      let r := idivSpec (fun i => oracleBit (oracleSkip u.oracle i))
            ((Operand.reg 2 : Operand n).read t ++ (Operand.reg 0 : Operand n).read t)
            ((Operand.mem addr : Operand n).read t)
      writePairOutputs u 2 0 r.2.1 r.1 r.2.2 6 (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length))))) :=
  idiv_m_a32_step_data s h pre hpre hlen n hn hsize haddr hrex2 hlock am hv hctx hcode hlow
    hread.readable hdef

theorem idiv_m16_a32_step_data [Bindings] [MemoryModel σ] [DataModel σ]
    (s : X86.State σ) (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 8)
    (hsize : (scanContext s.DS (PrefixSegments.ofState s) pre).operand_size = 16)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 32)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (am : AddrMode) (hv : am.Valid) (hctx : SegAddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am)
    (hcode : BytesAt s s.RIP (pre ++ 0xF7 :: am.modrm 7 :: am.tail))
    (hlow : s.RIP.toNat + (pre.length + 2 + am.tail.length) ≤ memoryLimit σ)
    (hread : DataReadable s (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt32 s (pre.length + 2 + am.tail.length)))
      2)
    (hdef : IdivDefined ((Operand.reg 2 : Operand 16).read s ++ (Operand.reg 0 : Operand 16).read s)
        ((Operand.mem (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre)
        (am.addrAt32 s (pre.length + 2 + am.tail.length))) : Operand 16).read s)) :
    let addr := segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt32 s (pre.length + 2 + am.tail.length))
    X86.Machine.step s translation events = some (.next (afterStep s (pre.length + 2 + am.tail.length) fun t =>
      let u := dataAccess t "load"
      let r := idivSpec (fun i => oracleBit (oracleSkip u.oracle i))
            ((Operand.reg 2 : Operand 16).read t ++ (Operand.reg 0 : Operand 16).read t)
            ((Operand.mem addr : Operand 16).read t)
      writePairOutputs u 2 0 r.2.1 r.1 r.2.2 6 (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length))))) := by
  intro addr
  have hlen' : (pre ++ 0xF7 :: am.modrm 7 :: am.tail).length = pre.length + 2 + am.tail.length := by
    simp; omega
  have hlow' :
      s.RIP.toNat + (pre ++ 0xF7 :: am.modrm 7 :: am.tail).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have h5 := am.tail_length_le
  have hdecode := decodeLegacy0_run_of_F7_idiv_memory s h _ pre.length (am.modrm 7)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) (AddrMode.modrmReg_modrm _ _)
    hcode hlow' (getElem?_pre_op _ _ _ _) (getElem?_pre_modrm _ _ _ _) (by omega) _ hrex2
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hea := memAlu_ea32_seg_data s h pre 0xF7 7 am hv [] _ hctx (by simpa using hcode)
    (by simpa using hlow') (by omega)
  rw [show pre.length + 3 + am.tail.length = pre.length + 2 + am.tail.length + 1 by omega] at hea
  have hrip := handleRIPRelativeAddress_addrMode32_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length)))
  rw [AddrMode.addr32_of_gpr rfl] at hrip
  have hdef' : IdivDefined
      ((Operand.reg 2 : Operand 16).read (afterFetches (beforeFetch s) (pre.length + 2 + am.tail.length + 1)) ++
        (Operand.reg 0 : Operand 16).read (afterFetches (beforeFetch s) (pre.length + 2 + am.tail.length + 1)))
      ((Operand.mem addr : Operand 16).read (afterFetches (beforeFetch s) (pre.length + 2 + am.tail.length + 1))) := by
    simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    exact hdef
  rw [idiv_m16_form _ _ _ _ _ _ hsize haddr hlock _ _ _ _ _ hea hrip _
    (memAlu_segAccess_data h hctx _) (memAlu_dataReady_data h _) hread.low hread.mem hdef'] at hdecode
  have hmode : In64BitMode (afterFetches (beforeFetch s) (pre.length + 2 + am.tail.length + 1)) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_scan_legacy0 s _ h pre 0xF7 _ hpre (legacyOpcode_of_check _ ⟨by decide, by decide⟩)
    (by omega) hcode hlow' hdecode (hmode.of_cs_lma_eq rfl rfl)

theorem idiv_m16_a32_step [Bindings]
    (s : RamState) (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 8)
    (hsize : (scanContext s.DS (PrefixSegments.ofState s) pre).operand_size = 16)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 32)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (am : AddrMode) (hv : am.Valid) (hctx : SegAddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am)
    (hcode : BytesAt s s.RIP (pre ++ 0xF7 :: am.modrm 7 :: am.tail))
    (hlow : s.RIP.toNat + (pre.length + 2 + am.tail.length) ≤ 2^32)
    (hread : MemReadable s (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt32 s (pre.length + 2 + am.tail.length)))
      2)
    (hdef : IdivDefined ((Operand.reg 2 : Operand 16).read s ++ (Operand.reg 0 : Operand 16).read s)
        ((Operand.mem (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre)
        (am.addrAt32 s (pre.length + 2 + am.tail.length))) : Operand 16).read s)) :
    let addr := segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt32 s (pre.length + 2 + am.tail.length))
    X86.Machine.step s = some (.next (afterStep s (pre.length + 2 + am.tail.length) fun t =>
      let u := dataAccess t "load"
      let r := idivSpec (fun i => oracleBit (oracleSkip u.oracle i))
            ((Operand.reg 2 : Operand 16).read t ++ (Operand.reg 0 : Operand 16).read t)
            ((Operand.mem addr : Operand 16).read t)
      writePairOutputs u 2 0 r.2.1 r.1 r.2.2 6 (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length))))) :=
  idiv_m16_a32_step_data s h pre hpre hlen hsize haddr hrex2 hlock am hv hctx hcode hlow
    hread.readable hdef

end X86Proofs
