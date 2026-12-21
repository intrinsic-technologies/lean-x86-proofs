
import X86Proofs.Step.AfterStep
import X86Proofs.Program.ReadWrite.String
import X86Proofs.Instructions.Movs.Effect
import X86Proofs.Instructions.Movs.Generated.Str.Decode
import X86Proofs.Instructions.Movs.Generated.Str.Form
import X86Proofs.Instructions.Movs.Form

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

theorem afterStep_movs_rip [Bindings] {s : RamState} (h : ReadyToStep s) (length n : Nat)
    (ip : BitVec 64) :
    (afterStep s length fun t => movsSpec n { t with Next_IP := ip }).RIP = ip := by
  simp [afterStep, finishStep, movsSpec, movsStrideSpec, Operand.write, dataAccess, afterFetches,
    beforeFetch, resetStepFields, h.ready.repeatClear, h.ready.msr]

@[simp] theorem afterStep_movs_external (s : RamState) (length n : Nat) (ip : BitVec 64) :
    (afterStep s length fun t => movsSpec n { t with Next_IP := ip }).external =
      memStore s.external (rdi.read s)
        ((Operand.mem (rsi.read s) : Operand n).read s) := rfl

theorem Operand.read_afterStep_movs_mem (s : RamState) (length : Nat) {n : Nat}
    (hn : n % 8 = 0) (h64 : n ≤ 128) (ip : BitVec 64) :
    (Operand.mem (rdi.read s) : Operand n).read (afterStep s length fun t => movsSpec n { t with Next_IP := ip }) =
      (Operand.mem (rsi.read s) : Operand n).read s := by
  simp only [Operand.read, afterStep_movs_external]
  exact memLoad_memStore _ _ hn h64 _

theorem Operand.read_afterStep_movs_rsi (s : RamState) (length n : Nat) (ip : BitVec 64) :
    rsi.read (afterStep s length fun t => movsSpec n { t with Next_IP := ip }) = rsi.read s + BitVec.ofNat 64 (n / 8) := by
  rw [Operand.read_afterStep]
  simp only [movsSpec, movsStrideSpec, Operand.read_write_reg_of_ne _ (show (7 : BitVec 5) ≠ 6 by decide)]
  simp [afterFetches, beforeFetch, resetStepFields]

theorem Operand.read_afterStep_movs_rdi (s : RamState) (length n : Nat) (ip : BitVec 64) :
    rdi.read (afterStep s length fun t => movsSpec n { t with Next_IP := ip }) = rdi.read s + BitVec.ofNat 64 (n / 8) := by
  rw [Operand.read_afterStep]
  simp [movsSpec, movsStrideSpec, afterFetches, beforeFetch, resetStepFields]

theorem AgreesExcept.afterStep_movs (s : RamState) (length n : Nat) (ip : BitVec 64) :
    AgreesExcept [.reg 6, .reg 7, .mem (rdi.read s) (n / 8), .rip] s
      (afterStep s length fun t => movsSpec n { t with Next_IP := ip }) := by
  refine (AgreesExcept.of_afterStep s length _ (((((((AgreesExcept.of_nextIP _ ip).trans
    (AgreesExcept.of_dataAccess _ "load")).trans
    (AgreesExcept.of_dataAccess _ "store")).trans
    (AgreesExcept.write_mem _ _ _)).trans
    (AgreesExcept.write_reg _ 6 _)).trans
    (AgreesExcept.write_reg _ 7 _)))).mono ?_
  intro c hc
  simp only [List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> simp [afterFetches, beforeFetch, resetStepFields]

theorem ReadyToStep.afterStep_movs [Bindings] {s : RamState} (h : ReadyToStep s) (length n : Nat)
    (ip : BitVec 64) (hwr : MemWritable s (rdi.read s) (n / 8)) :
    ReadyToStep (afterStep s length fun t => movsSpec n { t with Next_IP := ip }) :=
  ReadyToStep.of_agreesExcept h (AgreesExcept.afterStep_movs s length n ip) (by
    rw [afterStep_movs_external]
    exact IdentityPageTableMemory.memStore h.ram.memory.tables _ _ hwr.low hwr.tables)

theorem afterStep_movs_seg_rip [Bindings] {s : RamState} (h : ReadyToStep s) (length n : Nat)
    (ip : BitVec 64) {base : BitVec 64} :
    (afterStep s length fun t => movsSegSpec base n { t with Next_IP := ip }).RIP = ip := by
  simp [afterStep, finishStep, movsSegSpec, Operand.write, dataAccess, afterFetches,
    beforeFetch, resetStepFields, h.ready.repeatClear, h.ready.msr]

@[simp] theorem afterStep_movs_seg_external (s : RamState) (length n : Nat) (ip : BitVec 64) {base : BitVec 64} :
    (afterStep s length fun t => movsSegSpec base n { t with Next_IP := ip }).external =
      memStore s.external (rdi.read s)
        ((Operand.mem (base + rsi.read s) : Operand n).read s) := rfl

theorem Operand.read_afterStep_movs_seg_mem (s : RamState) (length : Nat) {n : Nat}
    (hn : n % 8 = 0) (h64 : n ≤ 128) (ip : BitVec 64) {base : BitVec 64} :
    (Operand.mem (rdi.read s) : Operand n).read (afterStep s length fun t => movsSegSpec base n { t with Next_IP := ip }) =
      (Operand.mem (base + rsi.read s) : Operand n).read s := by
  simp only [Operand.read, afterStep_movs_seg_external]
  exact memLoad_memStore _ _ hn h64 _

theorem Operand.read_afterStep_movs_seg_rsi (s : RamState) (length n : Nat) (ip : BitVec 64) {base : BitVec 64} :
    rsi.read (afterStep s length fun t => movsSegSpec base n { t with Next_IP := ip }) = rsi.read s + BitVec.ofNat 64 (n / 8) := by
  rw [Operand.read_afterStep]
  simp only [movsSegSpec, Operand.read_write_reg_of_ne _ (show (7 : BitVec 5) ≠ 6 by decide)]
  simp [afterFetches, beforeFetch, resetStepFields]

theorem Operand.read_afterStep_movs_seg_rdi (s : RamState) (length n : Nat) (ip : BitVec 64) {base : BitVec 64} :
    rdi.read (afterStep s length fun t => movsSegSpec base n { t with Next_IP := ip }) = rdi.read s + BitVec.ofNat 64 (n / 8) := by
  rw [Operand.read_afterStep]
  simp [movsSegSpec, afterFetches, beforeFetch, resetStepFields]

theorem AgreesExcept.afterStep_movs_seg (s : RamState) (length n : Nat) (ip : BitVec 64) {base : BitVec 64} :
    AgreesExcept [.reg 6, .reg 7, .mem (rdi.read s) (n / 8), .rip] s
      (afterStep s length fun t => movsSegSpec base n { t with Next_IP := ip }) := by
  refine (AgreesExcept.of_afterStep s length _ (((((((AgreesExcept.of_nextIP _ ip).trans
    (AgreesExcept.of_dataAccess _ "load")).trans
    (AgreesExcept.of_dataAccess _ "store")).trans
    (AgreesExcept.write_mem _ _ _)).trans
    (AgreesExcept.write_reg _ 6 _)).trans
    (AgreesExcept.write_reg _ 7 _)))).mono ?_
  intro c hc
  simp only [List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> simp [afterFetches, beforeFetch, resetStepFields]

theorem ReadyToStep.afterStep_movs_seg [Bindings] {s : RamState} (h : ReadyToStep s) (length n : Nat)
    (ip : BitVec 64) {base : BitVec 64} (hwr : MemWritable s (rdi.read s) (n / 8)) :
    ReadyToStep (afterStep s length fun t => movsSegSpec base n { t with Next_IP := ip }) :=
  ReadyToStep.of_agreesExcept h (AgreesExcept.afterStep_movs_seg s length n ip) (by
    rw [afterStep_movs_seg_external]
    exact IdentityPageTableMemory.memStore h.ram.memory.tables _ _ hwr.low hwr.tables)

theorem movsq_step [Bindings]
    (s : RamState) (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 13)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hw : (scanContext s.DS (PrefixSegments.ofState s) pre).rex_w = 1)
    (hrep : (scanContext s.DS (PrefixSegments.ofState s) pre).rep_prefix = 0)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (hseg : (scanContext s.DS (PrefixSegments.ofState s) pre).seg_prefix_present = false)
    (hm64 : (scanContext s.DS (PrefixSegments.ofState s) pre).is_mode64 = true)
    (hdf : DirectionFlagClear s.RFLAGS) (hcode : BytesAt s s.RIP (pre ++ [0xA5]))
    (hlow : s.RIP.toNat + (pre.length + 1) ≤ 2^32)
    (hrd : MemReadable s (rsi.read s) 8) (hwr : MemWritable s (rdi.read s) 8) :
    X86.Machine.step s = some (.next (afterStep s (pre.length + 1) fun t =>
      movsSpec 64 { t with Next_IP := BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 1)) })) := by
  have hlen' : (pre ++ [0xA5]).length = pre.length + 1 := by simp
  have hlow' : s.RIP.toNat + (pre ++ [0xA5]).length ≤ 2^32 := by
    rw [hlen']; exact hlow
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hdecode := decodeLegacy0_run_of_A5_movsq s h _ hrex2 hw hrep _
    pre.length (by omega) (by simp) hcode hlow'
  rw [movsq_form _ _ _ (memAlu_dataReady h _) (hmode _) haddr hrex2 hlock hw hrep hseg hm64 h.ram.cpu.ds h.ram.cpu.es hdf
    (hrd.of_external_eq rfl) (hwr.of_external_eq rfl)] at hdecode
  apply eq_of_finishDecoded (fun t : RamState => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  · exact step_scan_legacy0 s _ h pre 0xA5 [] hpre (legacyOpcode_of_check _ ⟨by decide, by decide⟩)
      (by omega) hcode hlow' hdecode ((hmode (pre.length + 2)).of_cs_lma_eq rfl rfl)

theorem movsq_step_data {σ : Type} [PhysicalMemory σ] [Bindings]
    [translation : Translate_Linear_To_Physical.Semantics σ]
    [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ] [StringModel σ]
    (s : X86.State σ) (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 13)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hw : (scanContext s.DS (PrefixSegments.ofState s) pre).rex_w = 1)
    (hrep : (scanContext s.DS (PrefixSegments.ofState s) pre).rep_prefix = 0)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (hseg : (scanContext s.DS (PrefixSegments.ofState s) pre).seg_prefix_present = false)
    (hm64 : (scanContext s.DS (PrefixSegments.ofState s) pre).is_mode64 = true)
    (hdf : DirectionFlagClear s.RFLAGS) (hcode : BytesAt s s.RIP (pre ++ [0xA5]))
    (hlow : s.RIP.toNat + (pre.length + 1) ≤ memoryLimit σ)
    (hrd : DataReadable s (rsi.read s) 8)
    (hwr : DataWritable s (rdi.read s) 8) :
    X86.Machine.step s translation events = some (.next (afterStep s (pre.length + 1) fun t =>
      movsSpec 64 { t with Next_IP := BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 1)) })) := by
  have hlen' : (pre ++ [0xA5]).length = pre.length + 1 := by simp
  have hlow' : s.RIP.toNat + (pre ++ [0xA5]).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hdecode := decodeLegacy0_run_of_A5_movsq s h _ hrex2 hw hrep _
    pre.length (by omega) (by simp) hcode hlow'
  have ht : DataModel.DataReady (afterFetches (beforeFetch s) (pre.length + 2)) :=
    DataModel.dataReady_of_fixedPart (DataModel.modelReady_dataReady h.model)
      (by simp only [fixedPart, afterFetches, beforeFetch, resetStepFields]) rfl
  have hds : s.DS.is_code.isSome ∧ s.DS.is_64bit_mode_data_segment.isSome := by
    simpa using DataModel.modelReady_segments h.model false
  rw [movsq_form_data _ _ _ ht (hmode _) haddr hrex2 hlock hw hrep hseg hm64 hds h.es hdf (hrd.of_external_eq rfl) (hwr.of_external_eq rfl)] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  · exact step_scan_legacy0 s _ h pre 0xA5 [] hpre (legacyOpcode_of_check _ ⟨by decide, by decide⟩)
      (by omega) hcode hlow' hdecode ((hmode (pre.length + 2)).of_cs_lma_eq rfl rfl)

theorem movsq_effect_step_data {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [StringModel σ] (p : BitVec 64) (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) :
    StepEffect (σ := σ) (DataMovsPre p 8) (codeRange p [rex, 0xA5])
      (movsEffect 64 p 2) :=
  StepEffect.of_movs (n := 64) (by decide) (by decide) (fun _ h => h)
    fun s h hcode hpre => by
      have hr := hrex.rexPrefix
      have hp := hpre.rip
      subst hp
      exact movsq_step_data s h [rex] (by simpa using hr.scanPrefix) (by simp) (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; exact hrex.rex_w s.DS) (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl)
        hpre.df hcode.bytesAt (by simpa using hcode.below (by simp) (by simp)) hpre.read hpre.write

theorem movsq_effect_exact_data {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [StringModel σ] (p : BitVec 64) (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) :
    StepExact (σ := σ) (DataMovsPre p 8) (codeRange p [rex, 0xA5])
      (movsEffect 64 p 2) :=
  StepExact.of_movs fun s h hcode hpre => by
    have hr := hrex.rexPrefix
    have hp := hpre.rip
    subst hp
    exact movsq_step_data s h [rex] (by simpa using hr.scanPrefix) (by simp) (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; exact hrex.rex_w s.DS) (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl)
      hpre.df hcode.bytesAt (by simpa using hcode.below (by simp) (by simp)) hpre.read hpre.write

theorem movsq_seg_step [Bindings]
    (s : RamState) (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 13)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hw : (scanContext s.DS (PrefixSegments.ofState s) pre).rex_w = 1)
    (hrep : (scanContext s.DS (PrefixSegments.ofState s) pre).rep_prefix = 0)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (hseg : (scanContext s.DS (PrefixSegments.ofState s) pre).seg_prefix_present = true)
    (hsr : SegReady (scanContext s.DS (PrefixSegments.ofState s) pre).segment)
    (hdf : DirectionFlagClear s.RFLAGS) (hcode : BytesAt s s.RIP (pre ++ [0xA5]))
    (hlow : s.RIP.toNat + (pre.length + 1) ≤ 2^32)
    (hrd : MemReadable s (segBase (scanContext s.DS (PrefixSegments.ofState s) pre).segment + rsi.read s) 8) (hwr : MemWritable s (rdi.read s) 8) :
    X86.Machine.step s = some (.next (afterStep s (pre.length + 1) fun t =>
      movsSegSpec (segBase (scanContext s.DS (PrefixSegments.ofState s) pre).segment) 64
        { t with Next_IP := BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 1)) })) := by
  have hlen' : (pre ++ [0xA5]).length = pre.length + 1 := by simp
  have hlow' : s.RIP.toNat + (pre ++ [0xA5]).length ≤ 2^32 := by
    rw [hlen']; exact hlow
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hdecode := decodeLegacy0_run_of_A5_movsq s h _ hrex2 hw hrep _
    pre.length (by omega) (by simp) hcode hlow'
  rw [movsq_seg_form _ _ _ (memAlu_dataReady h _) (hmode _) haddr hrex2 hlock hw hrep hseg hsr h.ram.cpu.es hdf
    (hrd.of_external_eq rfl) (hwr.of_external_eq rfl)] at hdecode
  apply eq_of_finishDecoded (fun t : RamState => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  · exact step_scan_legacy0 s _ h pre 0xA5 [] hpre (legacyOpcode_of_check _ ⟨by decide, by decide⟩)
      (by omega) hcode hlow' hdecode ((hmode (pre.length + 2)).of_cs_lma_eq rfl rfl)

theorem movsd_step [Bindings]
    (s : RamState) (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 13)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hosz : (scanContext s.DS (PrefixSegments.ofState s) pre).osz_prefix_present = false)
    (hw : (scanContext s.DS (PrefixSegments.ofState s) pre).rex_w = 0)
    (hrep : (scanContext s.DS (PrefixSegments.ofState s) pre).rep_prefix = 0)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (hseg : (scanContext s.DS (PrefixSegments.ofState s) pre).seg_prefix_present = false)
    (hm64 : (scanContext s.DS (PrefixSegments.ofState s) pre).is_mode64 = true)
    (hdf : DirectionFlagClear s.RFLAGS) (hcode : BytesAt s s.RIP (pre ++ [0xA5]))
    (hlow : s.RIP.toNat + (pre.length + 1) ≤ 2^32)
    (hrd : MemReadable s (rsi.read s) 4) (hwr : MemWritable s (rdi.read s) 4) :
    X86.Machine.step s = some (.next (afterStep s (pre.length + 1) fun t =>
      movsSpec 32 { t with Next_IP := BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 1)) })) := by
  have hlen' : (pre ++ [0xA5]).length = pre.length + 1 := by simp
  have hlow' : s.RIP.toNat + (pre ++ [0xA5]).length ≤ 2^32 := by
    rw [hlen']; exact hlow
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hdecode := decodeLegacy0_run_of_A5_movsd s h _ hrex2 hosz hw hrep _
    pre.length (by omega) (by simp) hcode hlow'
  rw [movsd_form _ _ _ (memAlu_dataReady h _) (hmode _) haddr hrex2 hlock hosz hw hrep hseg hm64 h.ram.cpu.ds h.ram.cpu.es hdf
    (hrd.of_external_eq rfl) (hwr.of_external_eq rfl)] at hdecode
  apply eq_of_finishDecoded (fun t : RamState => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  · exact step_scan_legacy0 s _ h pre 0xA5 [] hpre (legacyOpcode_of_check _ ⟨by decide, by decide⟩)
      (by omega) hcode hlow' hdecode ((hmode (pre.length + 2)).of_cs_lma_eq rfl rfl)

theorem movsd_step_data {σ : Type} [PhysicalMemory σ] [Bindings]
    [translation : Translate_Linear_To_Physical.Semantics σ]
    [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ] [StringModel σ]
    (s : X86.State σ) (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 13)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hosz : (scanContext s.DS (PrefixSegments.ofState s) pre).osz_prefix_present = false)
    (hw : (scanContext s.DS (PrefixSegments.ofState s) pre).rex_w = 0)
    (hrep : (scanContext s.DS (PrefixSegments.ofState s) pre).rep_prefix = 0)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (hseg : (scanContext s.DS (PrefixSegments.ofState s) pre).seg_prefix_present = false)
    (hm64 : (scanContext s.DS (PrefixSegments.ofState s) pre).is_mode64 = true)
    (hdf : DirectionFlagClear s.RFLAGS) (hcode : BytesAt s s.RIP (pre ++ [0xA5]))
    (hlow : s.RIP.toNat + (pre.length + 1) ≤ memoryLimit σ)
    (hrd : DataReadable s (rsi.read s) 4)
    (hwr : DataWritable s (rdi.read s) 4) :
    X86.Machine.step s translation events = some (.next (afterStep s (pre.length + 1) fun t =>
      movsSpec 32 { t with Next_IP := BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 1)) })) := by
  have hlen' : (pre ++ [0xA5]).length = pre.length + 1 := by simp
  have hlow' : s.RIP.toNat + (pre ++ [0xA5]).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hdecode := decodeLegacy0_run_of_A5_movsd s h _ hrex2 hosz hw hrep _
    pre.length (by omega) (by simp) hcode hlow'
  have ht : DataModel.DataReady (afterFetches (beforeFetch s) (pre.length + 2)) :=
    DataModel.dataReady_of_fixedPart (DataModel.modelReady_dataReady h.model)
      (by simp only [fixedPart, afterFetches, beforeFetch, resetStepFields]) rfl
  have hds : s.DS.is_code.isSome ∧ s.DS.is_64bit_mode_data_segment.isSome := by
    simpa using DataModel.modelReady_segments h.model false
  rw [movsd_form_data _ _ _ ht (hmode _) haddr hrex2 hlock hosz hw hrep hseg hm64 hds h.es hdf (hrd.of_external_eq rfl) (hwr.of_external_eq rfl)] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  · exact step_scan_legacy0 s _ h pre 0xA5 [] hpre (legacyOpcode_of_check _ ⟨by decide, by decide⟩)
      (by omega) hcode hlow' hdecode ((hmode (pre.length + 2)).of_cs_lma_eq rfl rfl)

theorem movsd_effect_step_data {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [StringModel σ] (p : BitVec 64) :
    StepEffect (σ := σ) (DataMovsPre p 4) (codeRange p [0xA5])
      (movsEffect 32 p 1) :=
  StepEffect.of_movs (n := 32) (by decide) (by decide) (fun _ h => h)
    fun s h hcode hpre => by
      have hp := hpre.rip
      subst hp
      exact movsd_step_data s h [] (by simp) (by simp) rfl rfl rfl rfl rfl rfl rfl rfl
        hpre.df hcode.bytesAt (by simpa using hcode.below (by simp) (by simp)) hpre.read hpre.write

theorem movsd_effect_exact_data {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [StringModel σ] (p : BitVec 64) :
    StepExact (σ := σ) (DataMovsPre p 4) (codeRange p [0xA5])
      (movsEffect 32 p 1) :=
  StepExact.of_movs fun s h hcode hpre => by
    have hp := hpre.rip
    subst hp
    exact movsd_step_data s h [] (by simp) (by simp) rfl rfl rfl rfl rfl rfl rfl rfl
      hpre.df hcode.bytesAt (by simpa using hcode.below (by simp) (by simp)) hpre.read hpre.write

theorem movsd_seg_step [Bindings]
    (s : RamState) (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 13)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hosz : (scanContext s.DS (PrefixSegments.ofState s) pre).osz_prefix_present = false)
    (hw : (scanContext s.DS (PrefixSegments.ofState s) pre).rex_w = 0)
    (hrep : (scanContext s.DS (PrefixSegments.ofState s) pre).rep_prefix = 0)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (hseg : (scanContext s.DS (PrefixSegments.ofState s) pre).seg_prefix_present = true)
    (hsr : SegReady (scanContext s.DS (PrefixSegments.ofState s) pre).segment)
    (hdf : DirectionFlagClear s.RFLAGS) (hcode : BytesAt s s.RIP (pre ++ [0xA5]))
    (hlow : s.RIP.toNat + (pre.length + 1) ≤ 2^32)
    (hrd : MemReadable s (segBase (scanContext s.DS (PrefixSegments.ofState s) pre).segment + rsi.read s) 4) (hwr : MemWritable s (rdi.read s) 4) :
    X86.Machine.step s = some (.next (afterStep s (pre.length + 1) fun t =>
      movsSegSpec (segBase (scanContext s.DS (PrefixSegments.ofState s) pre).segment) 32
        { t with Next_IP := BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 1)) })) := by
  have hlen' : (pre ++ [0xA5]).length = pre.length + 1 := by simp
  have hlow' : s.RIP.toNat + (pre ++ [0xA5]).length ≤ 2^32 := by
    rw [hlen']; exact hlow
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hdecode := decodeLegacy0_run_of_A5_movsd s h _ hrex2 hosz hw hrep _
    pre.length (by omega) (by simp) hcode hlow'
  rw [movsd_seg_form _ _ _ (memAlu_dataReady h _) (hmode _) haddr hrex2 hlock hosz hw hrep hseg hsr h.ram.cpu.es hdf
    (hrd.of_external_eq rfl) (hwr.of_external_eq rfl)] at hdecode
  apply eq_of_finishDecoded (fun t : RamState => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  · exact step_scan_legacy0 s _ h pre 0xA5 [] hpre (legacyOpcode_of_check _ ⟨by decide, by decide⟩)
      (by omega) hcode hlow' hdecode ((hmode (pre.length + 2)).of_cs_lma_eq rfl rfl)

theorem movsw_step [Bindings]
    (s : RamState) (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 13)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hosz : (scanContext s.DS (PrefixSegments.ofState s) pre).osz_prefix_present = true)
    (hw : (scanContext s.DS (PrefixSegments.ofState s) pre).rex_w = 0)
    (hrep : (scanContext s.DS (PrefixSegments.ofState s) pre).rep_prefix = 0)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (hseg : (scanContext s.DS (PrefixSegments.ofState s) pre).seg_prefix_present = false)
    (hm64 : (scanContext s.DS (PrefixSegments.ofState s) pre).is_mode64 = true)
    (hdf : DirectionFlagClear s.RFLAGS) (hcode : BytesAt s s.RIP (pre ++ [0xA5]))
    (hlow : s.RIP.toNat + (pre.length + 1) ≤ 2^32)
    (hrd : MemReadable s (rsi.read s) 2) (hwr : MemWritable s (rdi.read s) 2) :
    X86.Machine.step s = some (.next (afterStep s (pre.length + 1) fun t =>
      movsSpec 16 { t with Next_IP := BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 1)) })) := by
  have hlen' : (pre ++ [0xA5]).length = pre.length + 1 := by simp
  have hlow' : s.RIP.toNat + (pre ++ [0xA5]).length ≤ 2^32 := by
    rw [hlen']; exact hlow
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hdecode := decodeLegacy0_run_of_A5_movsw s h _ hrex2 hosz hw hrep _
    pre.length (by omega) (by simp) hcode hlow'
  rw [movsw_form _ _ _ (memAlu_dataReady h _) (hmode _) haddr hrex2 hlock hw hrep hseg hm64 h.ram.cpu.ds h.ram.cpu.es hdf
    (hrd.of_external_eq rfl) (hwr.of_external_eq rfl)] at hdecode
  apply eq_of_finishDecoded (fun t : RamState => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  · exact step_scan_legacy0 s _ h pre 0xA5 [] hpre (legacyOpcode_of_check _ ⟨by decide, by decide⟩)
      (by omega) hcode hlow' hdecode ((hmode (pre.length + 2)).of_cs_lma_eq rfl rfl)

theorem movsw_step_data {σ : Type} [PhysicalMemory σ] [Bindings]
    [translation : Translate_Linear_To_Physical.Semantics σ]
    [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ] [StringModel σ]
    (s : X86.State σ) (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 13)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hosz : (scanContext s.DS (PrefixSegments.ofState s) pre).osz_prefix_present = true)
    (hw : (scanContext s.DS (PrefixSegments.ofState s) pre).rex_w = 0)
    (hrep : (scanContext s.DS (PrefixSegments.ofState s) pre).rep_prefix = 0)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (hseg : (scanContext s.DS (PrefixSegments.ofState s) pre).seg_prefix_present = false)
    (hm64 : (scanContext s.DS (PrefixSegments.ofState s) pre).is_mode64 = true)
    (hdf : DirectionFlagClear s.RFLAGS) (hcode : BytesAt s s.RIP (pre ++ [0xA5]))
    (hlow : s.RIP.toNat + (pre.length + 1) ≤ memoryLimit σ)
    (hrd : DataReadable s (rsi.read s) 2)
    (hwr : DataWritable s (rdi.read s) 2) :
    X86.Machine.step s translation events = some (.next (afterStep s (pre.length + 1) fun t =>
      movsSpec 16 { t with Next_IP := BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 1)) })) := by
  have hlen' : (pre ++ [0xA5]).length = pre.length + 1 := by simp
  have hlow' : s.RIP.toNat + (pre ++ [0xA5]).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hdecode := decodeLegacy0_run_of_A5_movsw s h _ hrex2 hosz hw hrep _
    pre.length (by omega) (by simp) hcode hlow'
  have ht : DataModel.DataReady (afterFetches (beforeFetch s) (pre.length + 2)) :=
    DataModel.dataReady_of_fixedPart (DataModel.modelReady_dataReady h.model)
      (by simp only [fixedPart, afterFetches, beforeFetch, resetStepFields]) rfl
  have hds : s.DS.is_code.isSome ∧ s.DS.is_64bit_mode_data_segment.isSome := by
    simpa using DataModel.modelReady_segments h.model false
  rw [movsw_form_data _ _ _ ht (hmode _) haddr hrex2 hlock hw hrep hseg hm64 hds h.es hdf (hrd.of_external_eq rfl) (hwr.of_external_eq rfl)] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  · exact step_scan_legacy0 s _ h pre 0xA5 [] hpre (legacyOpcode_of_check _ ⟨by decide, by decide⟩)
      (by omega) hcode hlow' hdecode ((hmode (pre.length + 2)).of_cs_lma_eq rfl rfl)

theorem movsw_effect_step_data {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [StringModel σ] (p : BitVec 64) :
    StepEffect (σ := σ) (DataMovsPre p 2) (codeRange p [0x66, 0xA5])
      (movsEffect 16 p 2) :=
  StepEffect.of_movs (n := 16) (by decide) (by decide) (fun _ h => h)
    fun s h hcode hpre => by
      have hp := hpre.rip
      subst hp
      exact movsw_step_data s h [0x66] (by simpa using scanPrefix_66) (by simp) rfl rfl rfl rfl rfl rfl rfl rfl
        hpre.df hcode.bytesAt (by simpa using hcode.below (by simp) (by simp)) hpre.read hpre.write

theorem movsw_effect_exact_data {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [StringModel σ] (p : BitVec 64) :
    StepExact (σ := σ) (DataMovsPre p 2) (codeRange p [0x66, 0xA5])
      (movsEffect 16 p 2) :=
  StepExact.of_movs fun s h hcode hpre => by
    have hp := hpre.rip
    subst hp
    exact movsw_step_data s h [0x66] (by simpa using scanPrefix_66) (by simp) rfl rfl rfl rfl rfl rfl rfl rfl
      hpre.df hcode.bytesAt (by simpa using hcode.below (by simp) (by simp)) hpre.read hpre.write

theorem movsw_seg_step [Bindings]
    (s : RamState) (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 13)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hosz : (scanContext s.DS (PrefixSegments.ofState s) pre).osz_prefix_present = true)
    (hw : (scanContext s.DS (PrefixSegments.ofState s) pre).rex_w = 0)
    (hrep : (scanContext s.DS (PrefixSegments.ofState s) pre).rep_prefix = 0)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (hseg : (scanContext s.DS (PrefixSegments.ofState s) pre).seg_prefix_present = true)
    (hsr : SegReady (scanContext s.DS (PrefixSegments.ofState s) pre).segment)
    (hdf : DirectionFlagClear s.RFLAGS) (hcode : BytesAt s s.RIP (pre ++ [0xA5]))
    (hlow : s.RIP.toNat + (pre.length + 1) ≤ 2^32)
    (hrd : MemReadable s (segBase (scanContext s.DS (PrefixSegments.ofState s) pre).segment + rsi.read s) 2) (hwr : MemWritable s (rdi.read s) 2) :
    X86.Machine.step s = some (.next (afterStep s (pre.length + 1) fun t =>
      movsSegSpec (segBase (scanContext s.DS (PrefixSegments.ofState s) pre).segment) 16
        { t with Next_IP := BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 1)) })) := by
  have hlen' : (pre ++ [0xA5]).length = pre.length + 1 := by simp
  have hlow' : s.RIP.toNat + (pre ++ [0xA5]).length ≤ 2^32 := by
    rw [hlen']; exact hlow
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hdecode := decodeLegacy0_run_of_A5_movsw s h _ hrex2 hosz hw hrep _
    pre.length (by omega) (by simp) hcode hlow'
  rw [movsw_seg_form _ _ _ (memAlu_dataReady h _) (hmode _) haddr hrex2 hlock hw hrep hseg hsr h.ram.cpu.es hdf
    (hrd.of_external_eq rfl) (hwr.of_external_eq rfl)] at hdecode
  apply eq_of_finishDecoded (fun t : RamState => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  · exact step_scan_legacy0 s _ h pre 0xA5 [] hpre (legacyOpcode_of_check _ ⟨by decide, by decide⟩)
      (by omega) hcode hlow' hdecode ((hmode (pre.length + 2)).of_cs_lma_eq rfl rfl)

theorem movsb_seg_step [Bindings]
    (s : RamState) (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 13)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hrep : (scanContext s.DS (PrefixSegments.ofState s) pre).rep_prefix = 0)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (hseg : (scanContext s.DS (PrefixSegments.ofState s) pre).seg_prefix_present = true)
    (hsr : SegReady (scanContext s.DS (PrefixSegments.ofState s) pre).segment)
    (hdf : DirectionFlagClear s.RFLAGS) (hcode : BytesAt s s.RIP (pre ++ [0xA4]))
    (hlow : s.RIP.toNat + (pre.length + 1) ≤ 2^32)
    (hrd : MemReadable s (segBase (scanContext s.DS (PrefixSegments.ofState s) pre).segment + rsi.read s) 1) (hwr : MemWritable s (rdi.read s) 1) :
    X86.Machine.step s = some (.next (afterStep s (pre.length + 1) fun t =>
      movsSegSpec (segBase (scanContext s.DS (PrefixSegments.ofState s) pre).segment) 8
        { t with Next_IP := BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 1)) })) := by
  have hlen' : (pre ++ [0xA4]).length = pre.length + 1 := by simp
  have hlow' : s.RIP.toNat + (pre ++ [0xA4]).length ≤ 2^32 := by
    rw [hlen']; exact hlow
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hdecode := decodeLegacy0_run_of_A4_movsb s h _ hrex2 hrep _
    pre.length (by omega) (by simp) hcode hlow'
  rw [movsb_seg_form _ _ _ (memAlu_dataReady h _) (hmode _) haddr hrex2 hlock hrep hseg hsr h.ram.cpu.es hdf
    (hrd.of_external_eq rfl) (hwr.of_external_eq rfl)] at hdecode
  apply eq_of_finishDecoded (fun t : RamState => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  · exact step_scan_legacy0 s _ h pre 0xA4 [] hpre (legacyOpcode_of_check _ ⟨by decide, by decide⟩)
      (by omega) hcode hlow' hdecode ((hmode (pre.length + 2)).of_cs_lma_eq rfl rfl)

theorem movsq_a32_step [Bindings]
    (s : RamState) (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 13)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 32)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hw : (scanContext s.DS (PrefixSegments.ofState s) pre).rex_w = 1)
    (hrep : (scanContext s.DS (PrefixSegments.ofState s) pre).rep_prefix = 0)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (hseg : (scanContext s.DS (PrefixSegments.ofState s) pre).seg_prefix_present = false)
    (hm64 : (scanContext s.DS (PrefixSegments.ofState s) pre).is_mode64 = true)
    (hdf : DirectionFlagClear s.RFLAGS) (hcode : BytesAt s s.RIP (pre ++ [0xA5]))
    (hlow : s.RIP.toNat + (pre.length + 1) ≤ 2^32)
    (hrd : MemReadable s (rsi.read s) 8) (hwr : MemWritable s (rdi.read s) 8)
    (hsl : (rsi.read s).toNat + 8 < 2^32) (hdl : (rdi.read s).toNat + 8 < 2^32) :
    X86.Machine.step s = some (.next (afterStep s (pre.length + 1) fun t =>
      movsSpec 64 { t with Next_IP := BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 1)) })) := by
  have hlen' : (pre ++ [0xA5]).length = pre.length + 1 := by simp
  have hlow' : s.RIP.toNat + (pre ++ [0xA5]).length ≤ 2^32 := by
    rw [hlen']; exact hlow
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hdecode := decodeLegacy0_run_of_A5_movsq s h _ hrex2 hw hrep _
    pre.length (by omega) (by simp) hcode hlow'
  rw [movsq_a32_form _ _ _ (memAlu_dataReady h _) (hmode _) haddr hrex2 hlock hw hrep hseg hm64 h.ram.cpu.ds h.ram.cpu.es hdf
    (hrd.of_external_eq rfl) (hwr.of_external_eq rfl) hsl hdl] at hdecode
  apply eq_of_finishDecoded (fun t : RamState => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  · exact step_scan_legacy0 s _ h pre 0xA5 [] hpre (legacyOpcode_of_check _ ⟨by decide, by decide⟩)
      (by omega) hcode hlow' hdecode ((hmode (pre.length + 2)).of_cs_lma_eq rfl rfl)

theorem movsd_a32_step [Bindings]
    (s : RamState) (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 13)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 32)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hosz : (scanContext s.DS (PrefixSegments.ofState s) pre).osz_prefix_present = false)
    (hw : (scanContext s.DS (PrefixSegments.ofState s) pre).rex_w = 0)
    (hrep : (scanContext s.DS (PrefixSegments.ofState s) pre).rep_prefix = 0)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (hseg : (scanContext s.DS (PrefixSegments.ofState s) pre).seg_prefix_present = false)
    (hm64 : (scanContext s.DS (PrefixSegments.ofState s) pre).is_mode64 = true)
    (hdf : DirectionFlagClear s.RFLAGS) (hcode : BytesAt s s.RIP (pre ++ [0xA5]))
    (hlow : s.RIP.toNat + (pre.length + 1) ≤ 2^32)
    (hrd : MemReadable s (rsi.read s) 4) (hwr : MemWritable s (rdi.read s) 4)
    (hsl : (rsi.read s).toNat + 4 < 2^32) (hdl : (rdi.read s).toNat + 4 < 2^32) :
    X86.Machine.step s = some (.next (afterStep s (pre.length + 1) fun t =>
      movsSpec 32 { t with Next_IP := BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 1)) })) := by
  have hlen' : (pre ++ [0xA5]).length = pre.length + 1 := by simp
  have hlow' : s.RIP.toNat + (pre ++ [0xA5]).length ≤ 2^32 := by
    rw [hlen']; exact hlow
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hdecode := decodeLegacy0_run_of_A5_movsd s h _ hrex2 hosz hw hrep _
    pre.length (by omega) (by simp) hcode hlow'
  rw [movsd_a32_form _ _ _ (memAlu_dataReady h _) (hmode _) haddr hrex2 hlock hosz hw hrep hseg hm64 h.ram.cpu.ds h.ram.cpu.es hdf
    (hrd.of_external_eq rfl) (hwr.of_external_eq rfl) hsl hdl] at hdecode
  apply eq_of_finishDecoded (fun t : RamState => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  · exact step_scan_legacy0 s _ h pre 0xA5 [] hpre (legacyOpcode_of_check _ ⟨by decide, by decide⟩)
      (by omega) hcode hlow' hdecode ((hmode (pre.length + 2)).of_cs_lma_eq rfl rfl)

theorem movsw_a32_step [Bindings]
    (s : RamState) (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 13)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 32)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hosz : (scanContext s.DS (PrefixSegments.ofState s) pre).osz_prefix_present = true)
    (hw : (scanContext s.DS (PrefixSegments.ofState s) pre).rex_w = 0)
    (hrep : (scanContext s.DS (PrefixSegments.ofState s) pre).rep_prefix = 0)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (hseg : (scanContext s.DS (PrefixSegments.ofState s) pre).seg_prefix_present = false)
    (hm64 : (scanContext s.DS (PrefixSegments.ofState s) pre).is_mode64 = true)
    (hdf : DirectionFlagClear s.RFLAGS) (hcode : BytesAt s s.RIP (pre ++ [0xA5]))
    (hlow : s.RIP.toNat + (pre.length + 1) ≤ 2^32)
    (hrd : MemReadable s (rsi.read s) 2) (hwr : MemWritable s (rdi.read s) 2)
    (hsl : (rsi.read s).toNat + 2 < 2^32) (hdl : (rdi.read s).toNat + 2 < 2^32) :
    X86.Machine.step s = some (.next (afterStep s (pre.length + 1) fun t =>
      movsSpec 16 { t with Next_IP := BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 1)) })) := by
  have hlen' : (pre ++ [0xA5]).length = pre.length + 1 := by simp
  have hlow' : s.RIP.toNat + (pre ++ [0xA5]).length ≤ 2^32 := by
    rw [hlen']; exact hlow
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hdecode := decodeLegacy0_run_of_A5_movsw s h _ hrex2 hosz hw hrep _
    pre.length (by omega) (by simp) hcode hlow'
  rw [movsw_a32_form _ _ _ (memAlu_dataReady h _) (hmode _) haddr hrex2 hlock hw hrep hseg hm64 h.ram.cpu.ds h.ram.cpu.es hdf
    (hrd.of_external_eq rfl) (hwr.of_external_eq rfl) hsl hdl] at hdecode
  apply eq_of_finishDecoded (fun t : RamState => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  · exact step_scan_legacy0 s _ h pre 0xA5 [] hpre (legacyOpcode_of_check _ ⟨by decide, by decide⟩)
      (by omega) hcode hlow' hdecode ((hmode (pre.length + 2)).of_cs_lma_eq rfl rfl)

theorem movsb_a32_step [Bindings]
    (s : RamState) (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 13)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 32)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hrep : (scanContext s.DS (PrefixSegments.ofState s) pre).rep_prefix = 0)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (hseg : (scanContext s.DS (PrefixSegments.ofState s) pre).seg_prefix_present = false)
    (hm64 : (scanContext s.DS (PrefixSegments.ofState s) pre).is_mode64 = true)
    (hdf : DirectionFlagClear s.RFLAGS) (hcode : BytesAt s s.RIP (pre ++ [0xA4]))
    (hlow : s.RIP.toNat + (pre.length + 1) ≤ 2^32)
    (hrd : MemReadable s (rsi.read s) 1) (hwr : MemWritable s (rdi.read s) 1)
    (hsl : (rsi.read s).toNat + 1 < 2^32) (hdl : (rdi.read s).toNat + 1 < 2^32) :
    X86.Machine.step s = some (.next (afterStep s (pre.length + 1) fun t =>
      movsSpec 8 { t with Next_IP := BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 1)) })) := by
  have hlen' : (pre ++ [0xA4]).length = pre.length + 1 := by simp
  have hlow' : s.RIP.toNat + (pre ++ [0xA4]).length ≤ 2^32 := by
    rw [hlen']; exact hlow
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hdecode := decodeLegacy0_run_of_A4_movsb s h _ hrex2 hrep _
    pre.length (by omega) (by simp) hcode hlow'
  rw [movsb_a32_form _ _ _ (memAlu_dataReady h _) (hmode _) haddr hrex2 hlock hrep hseg hm64 h.ram.cpu.ds h.ram.cpu.es hdf
    (hrd.of_external_eq rfl) (hwr.of_external_eq rfl) hsl hdl] at hdecode
  apply eq_of_finishDecoded (fun t : RamState => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  · exact step_scan_legacy0 s _ h pre 0xA4 [] hpre (legacyOpcode_of_check _ ⟨by decide, by decide⟩)
      (by omega) hcode hlow' hdecode ((hmode (pre.length + 2)).of_cs_lma_eq rfl rfl)

end X86Proofs
