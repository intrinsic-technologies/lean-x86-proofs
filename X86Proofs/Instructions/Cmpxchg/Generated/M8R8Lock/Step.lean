import X86Proofs.Step.AfterStep
import X86Proofs.Instructions.Cmpxchg.Generated.M8R8Lock.Decode
import X86Proofs.Instructions.Cmpxchg.Generated.M8R8Lock.Form

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem cmpxchg_lock_m8_r8_step [Bindings] [MemoryModel σ] [DataModel σ]
    (s : X86.State σ) (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 7)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = true)
    (reg : BitVec 3)
    (hreg : (scanContext s.DS (PrefixSegments.ofState s) pre).rex_prefix_present = true ∨
      (gprNumber (scanContext s.DS (PrefixSegments.ofState s) pre).rex_r4 (scanContext s.DS (PrefixSegments.ofState s) pre).rex_r3
        reg).toNat < 4) (am : AddrMode) (hv : am.Valid)
    (hctx : SegAddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am)
    (hcode : BytesAt s s.RIP (pre ++ 0x0F :: 0xB0 :: am.modrm reg :: am.tail))
    (hlow : s.RIP.toNat + (pre.length + 3 + am.tail.length) ≤ memoryLimit σ)
    (hw : DataWritable s (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt s (pre.length + 3 + am.tail.length))) 1)
    (hrmw : DataModel.Accessible .Memory_Read_Modify_Write s.external
      (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt s (pre.length + 3 + am.tail.length))) 1)
    (hlk : LockReady s (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt s (pre.length + 3 + am.tail.length))) 1) :
    let ctx := scanContext s.DS (PrefixSegments.ofState s) pre
    let addr := segAddr ctx (am.addrAt s (pre.length + 3 + am.tail.length))
    let src : Operand 8 := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
    let acc : Operand 8 := .reg 0
    X86.Machine.step s translation events = some (.next (afterStep s (pre.length + 3 + am.tail.length) fun t =>
      if acc.read s = (Operand.mem addr : Operand 8).read s then
        writeRmwOutputs t addr
          (src.read s, cmpSpec (acc.read s) ((Operand.mem addr : Operand 8).read s)) 0
          (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length)))
      else
        writeRmwRegOutputs t addr
          ((Operand.mem addr : Operand 8).read s,
            cmpSpec (acc.read s) ((Operand.mem addr : Operand 8).read s)) 0
          (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length))) 0
          ((Operand.mem addr : Operand 8).read s))) := by
  intro ctx addr src acc
  have hlen' : (pre ++ 0x0F :: 0xB0 :: am.modrm reg :: am.tail).length =
      pre.length + 3 + am.tail.length := by simp; omega
  have hlow' : s.RIP.toNat +
      (pre ++ 0x0F :: 0xB0 :: am.modrm reg :: am.tail).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have h5 := am.tail_length_le
  have hdecode := decodeLegacy1_run_of_B0_memory_lock s h _ hrex2 hlock (am.modrm reg)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) _ (pre.length + 1) (by omega)
    (getElem?_pre_esc_op _ _ _ _) (getElem?_pre_esc_modrm _ _ _ _) hcode hlow'
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmReg_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hcode2 : BytesAt s s.RIP
      ((pre ++ [(0x0F : UInt8)]) ++ 0xB0 :: am.modrm reg :: (am.tail ++ [])) := by
    simpa using hcode
  have hlow2 : s.RIP.toNat +
      ((pre ++ [(0x0F : UInt8)]) ++ 0xB0 :: am.modrm reg :: (am.tail ++ [])).length ≤ memoryLimit σ := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hea := memAlu_ea_seg_data s h (pre ++ [0x0F]) 0xB0 reg am hv [] _ hctx hcode2 hlow2 (by simp; omega)
  rw [show (pre ++ [(0x0F : UInt8)]).length = pre.length + 1 by simp,
    show pre.length + 1 + 2 + am.tail.length = pre.length + 3 + am.tail.length by omega,
    show pre.length + 1 + 3 + am.tail.length = pre.length + 3 + am.tail.length + 1 by omega] at hea
  let t := afterFetches (beforeFetch s) (pre.length + 3 + am.tail.length + 1)
  have hmode : In64BitMode t := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length)))
  rw [AddrMode.addr_of_gpr rfl] at hrip
  rw [cmpxchg_lock_m8_r8_form _ t _ _ _ _ _ haddr hreg _ _ _ _ _ hea hrip
    _ (SegAccess.eff_ready h hctx.seg am.isStack _) (memAlu_dataReady_data h _) hmode hw.low hrmw
    hw.mem
    (memAlu_lockReady hlk _)]
    at hdecode
  simp only [t, Operand.read_afterFetches, Operand.read_beforeFetch] at hdecode

  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · split <;> exact h.ready.repeatClear
  exact step_scan_legacy1 s _ h pre 0xB0 _ hpre ⟨by decide, by decide⟩ (by omega) hcode hlow'
    hdecode (hmode.of_cs_lma_eq (by dsimp only; split <;> rfl) (by dsimp only; split <;> rfl))

theorem cmpxchg_lock_m8_r8_a32_step [Bindings] [MemoryModel σ] [DataModel σ]
    (s : X86.State σ) (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 7)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 32)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = true)
    (reg : BitVec 3)
    (hreg : (scanContext s.DS (PrefixSegments.ofState s) pre).rex_prefix_present = true ∨
      (gprNumber (scanContext s.DS (PrefixSegments.ofState s) pre).rex_r4 (scanContext s.DS (PrefixSegments.ofState s) pre).rex_r3
        reg).toNat < 4) (am : AddrMode) (hv : am.Valid)
    (hctx : SegAddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am)
    (hcode : BytesAt s s.RIP (pre ++ 0x0F :: 0xB0 :: am.modrm reg :: am.tail))
    (hlow : s.RIP.toNat + (pre.length + 3 + am.tail.length) ≤ memoryLimit σ)
    (hw : DataWritable s (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt32 s (pre.length + 3 + am.tail.length))) 1)
    (hrmw : DataModel.Accessible .Memory_Read_Modify_Write s.external
      (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt32 s (pre.length + 3 + am.tail.length))) 1)
    (hlk : LockReady s (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt32 s (pre.length + 3 + am.tail.length))) 1) :
    let ctx := scanContext s.DS (PrefixSegments.ofState s) pre
    let addr := segAddr ctx (am.addrAt32 s (pre.length + 3 + am.tail.length))
    let src : Operand 8 := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
    let acc : Operand 8 := .reg 0
    X86.Machine.step s translation events = some (.next (afterStep s (pre.length + 3 + am.tail.length) fun t =>
      if acc.read s = (Operand.mem addr : Operand 8).read s then
        writeRmwOutputs t addr
          (src.read s, cmpSpec (acc.read s) ((Operand.mem addr : Operand 8).read s)) 0
          (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length)))
      else
        writeRmwRegOutputs t addr
          ((Operand.mem addr : Operand 8).read s,
            cmpSpec (acc.read s) ((Operand.mem addr : Operand 8).read s)) 0
          (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length))) 0
          ((Operand.mem addr : Operand 8).read s))) := by
  intro ctx addr src acc
  have hlen' : (pre ++ 0x0F :: 0xB0 :: am.modrm reg :: am.tail).length =
      pre.length + 3 + am.tail.length := by simp; omega
  have hlow' : s.RIP.toNat +
      (pre ++ 0x0F :: 0xB0 :: am.modrm reg :: am.tail).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have h5 := am.tail_length_le
  have hdecode := decodeLegacy1_run_of_B0_memory_lock s h _ hrex2 hlock (am.modrm reg)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) _ (pre.length + 1) (by omega)
    (getElem?_pre_esc_op _ _ _ _) (getElem?_pre_esc_modrm _ _ _ _) hcode hlow'
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmReg_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hcode2 : BytesAt s s.RIP
      ((pre ++ [(0x0F : UInt8)]) ++ 0xB0 :: am.modrm reg :: (am.tail ++ [])) := by
    simpa using hcode
  have hlow2 : s.RIP.toNat +
      ((pre ++ [(0x0F : UInt8)]) ++ 0xB0 :: am.modrm reg :: (am.tail ++ [])).length ≤ memoryLimit σ := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hea := memAlu_ea32_seg_data s h (pre ++ [0x0F]) 0xB0 reg am hv [] _ hctx hcode2 hlow2 (by simp; omega)
  rw [show (pre ++ [(0x0F : UInt8)]).length = pre.length + 1 by simp,
    show pre.length + 1 + 2 + am.tail.length = pre.length + 3 + am.tail.length by omega,
    show pre.length + 1 + 3 + am.tail.length = pre.length + 3 + am.tail.length + 1 by omega] at hea
  let t := afterFetches (beforeFetch s) (pre.length + 3 + am.tail.length + 1)
  have hmode : In64BitMode t := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hrip := handleRIPRelativeAddress_addrMode32_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length)))
  rw [AddrMode.addr32_of_gpr rfl] at hrip
  rw [cmpxchg_lock_m8_r8_form _ t _ _ _ _ _ haddr hreg _ _ _ _ _ hea hrip
    _ (SegAccess.eff_ready h hctx.seg am.isStack _) (memAlu_dataReady_data h _) hmode hw.low hrmw
    hw.mem
    (memAlu_lockReady hlk _)]
    at hdecode
  simp only [t, Operand.read_afterFetches, Operand.read_beforeFetch] at hdecode

  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · split <;> exact h.ready.repeatClear
  exact step_scan_legacy1 s _ h pre 0xB0 _ hpre ⟨by decide, by decide⟩ (by omega) hcode hlow'
    hdecode (hmode.of_cs_lma_eq (by dsimp only; split <;> rfl) (by dsimp only; split <;> rfl))

theorem cmpxchg_lock_m8_r8_gpr8_step [Bindings] [MemoryModel σ] [DataModel σ]
    (s : X86.State σ) (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 7)

    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = true)
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hctx : SegAddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am)
    (hcode : BytesAt s s.RIP (pre ++ 0x0F :: 0xB0 :: am.modrm reg :: am.tail))
    (hlow : s.RIP.toNat + (pre.length + 3 + am.tail.length) ≤ memoryLimit σ)
    (hw : DataWritable s (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt s (pre.length + 3 + am.tail.length))) 1)
    (hrmw : DataModel.Accessible .Memory_Read_Modify_Write s.external
      (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt s (pre.length + 3 + am.tail.length))) 1)
    (hlk : LockReady s (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt s (pre.length + 3 + am.tail.length))) 1) :
    let ctx := scanContext s.DS (PrefixSegments.ofState s) pre
    let addr := segAddr ctx (am.addrAt s (pre.length + 3 + am.tail.length))
    let src : Operand 8 := .gpr8 (gprNumber ctx.rex_r4 ctx.rex_r3 reg) (byteRex ctx)
    let acc : Operand 8 := .reg 0
    X86.Machine.step s translation events = some (.next (afterStep s (pre.length + 3 + am.tail.length) fun t =>
      if acc.read s = (Operand.mem addr : Operand 8).read s then
        writeRmwOutputs t addr
          (src.read s, cmpSpec (acc.read s) ((Operand.mem addr : Operand 8).read s)) 0
          (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length)))
      else
        writeRmwRegOutputs t addr
          ((Operand.mem addr : Operand 8).read s,
            cmpSpec (acc.read s) ((Operand.mem addr : Operand 8).read s)) 0
          (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length))) 0
          ((Operand.mem addr : Operand 8).read s))) := by
  intro ctx addr src acc
  have hlen' : (pre ++ 0x0F :: 0xB0 :: am.modrm reg :: am.tail).length =
      pre.length + 3 + am.tail.length := by simp; omega
  have hlow' : s.RIP.toNat +
      (pre ++ 0x0F :: 0xB0 :: am.modrm reg :: am.tail).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have h5 := am.tail_length_le
  have hdecode := decodeLegacy1_run_of_B0_memory_lock s h _ hrex2 hlock (am.modrm reg)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) _ (pre.length + 1) (by omega)
    (getElem?_pre_esc_op _ _ _ _) (getElem?_pre_esc_modrm _ _ _ _) hcode hlow'
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmReg_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hcode2 : BytesAt s s.RIP
      ((pre ++ [(0x0F : UInt8)]) ++ 0xB0 :: am.modrm reg :: (am.tail ++ [])) := by
    simpa using hcode
  have hlow2 : s.RIP.toNat +
      ((pre ++ [(0x0F : UInt8)]) ++ 0xB0 :: am.modrm reg :: (am.tail ++ [])).length ≤ memoryLimit σ := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hea := memAlu_ea_seg_data s h (pre ++ [0x0F]) 0xB0 reg am hv [] _ hctx hcode2 hlow2 (by simp; omega)
  rw [show (pre ++ [(0x0F : UInt8)]).length = pre.length + 1 by simp,
    show pre.length + 1 + 2 + am.tail.length = pre.length + 3 + am.tail.length by omega,
    show pre.length + 1 + 3 + am.tail.length = pre.length + 3 + am.tail.length + 1 by omega] at hea
  let t := afterFetches (beforeFetch s) (pre.length + 3 + am.tail.length + 1)
  have hmode : In64BitMode t := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length)))
  rw [AddrMode.addr_of_gpr rfl] at hrip
  rw [cmpxchg_lock_m8_r8_gpr8_form _ t _ _ _ _ _ haddr _ _ _ _ _ hea hrip
    _ (SegAccess.eff_ready h hctx.seg am.isStack _) (memAlu_dataReady_data h _) hmode hw.low hrmw
    hw.mem
    (memAlu_lockReady hlk _)]
    at hdecode
  simp only [t, Operand.read_afterFetches, Operand.read_beforeFetch] at hdecode

  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · split <;> exact h.ready.repeatClear
  exact step_scan_legacy1 s _ h pre 0xB0 _ hpre ⟨by decide, by decide⟩ (by omega) hcode hlow'
    hdecode (hmode.of_cs_lma_eq (by dsimp only; split <;> rfl) (by dsimp only; split <;> rfl))

theorem cmpxchg_lock_m8_r8_gpr8_a32_step [Bindings] [MemoryModel σ] [DataModel σ]
    (s : X86.State σ) (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 7)

    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 32)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = true)
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hctx : SegAddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am)
    (hcode : BytesAt s s.RIP (pre ++ 0x0F :: 0xB0 :: am.modrm reg :: am.tail))
    (hlow : s.RIP.toNat + (pre.length + 3 + am.tail.length) ≤ memoryLimit σ)
    (hw : DataWritable s (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt32 s (pre.length + 3 + am.tail.length))) 1)
    (hrmw : DataModel.Accessible .Memory_Read_Modify_Write s.external
      (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt32 s (pre.length + 3 + am.tail.length))) 1)
    (hlk : LockReady s (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt32 s (pre.length + 3 + am.tail.length))) 1) :
    let ctx := scanContext s.DS (PrefixSegments.ofState s) pre
    let addr := segAddr ctx (am.addrAt32 s (pre.length + 3 + am.tail.length))
    let src : Operand 8 := .gpr8 (gprNumber ctx.rex_r4 ctx.rex_r3 reg) (byteRex ctx)
    let acc : Operand 8 := .reg 0
    X86.Machine.step s translation events = some (.next (afterStep s (pre.length + 3 + am.tail.length) fun t =>
      if acc.read s = (Operand.mem addr : Operand 8).read s then
        writeRmwOutputs t addr
          (src.read s, cmpSpec (acc.read s) ((Operand.mem addr : Operand 8).read s)) 0
          (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length)))
      else
        writeRmwRegOutputs t addr
          ((Operand.mem addr : Operand 8).read s,
            cmpSpec (acc.read s) ((Operand.mem addr : Operand 8).read s)) 0
          (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length))) 0
          ((Operand.mem addr : Operand 8).read s))) := by
  intro ctx addr src acc
  have hlen' : (pre ++ 0x0F :: 0xB0 :: am.modrm reg :: am.tail).length =
      pre.length + 3 + am.tail.length := by simp; omega
  have hlow' : s.RIP.toNat +
      (pre ++ 0x0F :: 0xB0 :: am.modrm reg :: am.tail).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have h5 := am.tail_length_le
  have hdecode := decodeLegacy1_run_of_B0_memory_lock s h _ hrex2 hlock (am.modrm reg)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) _ (pre.length + 1) (by omega)
    (getElem?_pre_esc_op _ _ _ _) (getElem?_pre_esc_modrm _ _ _ _) hcode hlow'
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmReg_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hcode2 : BytesAt s s.RIP
      ((pre ++ [(0x0F : UInt8)]) ++ 0xB0 :: am.modrm reg :: (am.tail ++ [])) := by
    simpa using hcode
  have hlow2 : s.RIP.toNat +
      ((pre ++ [(0x0F : UInt8)]) ++ 0xB0 :: am.modrm reg :: (am.tail ++ [])).length ≤ memoryLimit σ := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hea := memAlu_ea32_seg_data s h (pre ++ [0x0F]) 0xB0 reg am hv [] _ hctx hcode2 hlow2 (by simp; omega)
  rw [show (pre ++ [(0x0F : UInt8)]).length = pre.length + 1 by simp,
    show pre.length + 1 + 2 + am.tail.length = pre.length + 3 + am.tail.length by omega,
    show pre.length + 1 + 3 + am.tail.length = pre.length + 3 + am.tail.length + 1 by omega] at hea
  let t := afterFetches (beforeFetch s) (pre.length + 3 + am.tail.length + 1)
  have hmode : In64BitMode t := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hrip := handleRIPRelativeAddress_addrMode32_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length)))
  rw [AddrMode.addr32_of_gpr rfl] at hrip
  rw [cmpxchg_lock_m8_r8_gpr8_form _ t _ _ _ _ _ haddr _ _ _ _ _ hea hrip
    _ (SegAccess.eff_ready h hctx.seg am.isStack _) (memAlu_dataReady_data h _) hmode hw.low hrmw
    hw.mem
    (memAlu_lockReady hlk _)]
    at hdecode
  simp only [t, Operand.read_afterFetches, Operand.read_beforeFetch] at hdecode

  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · split <;> exact h.ready.repeatClear
  exact step_scan_legacy1 s _ h pre 0xB0 _ hpre ⟨by decide, by decide⟩ (by omega) hcode hlow'
    hdecode (hmode.of_cs_lma_eq (by dsimp only; split <;> rfl) (by dsimp only; split <;> rfl))

end X86Proofs
