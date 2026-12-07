
import X86Proofs.Step.AfterStep
import X86Proofs.Program.ReadWrite.RepString
import X86Proofs.Instructions.Stos.Generated.Rep.Step

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

def repStosDownAfter (n len : Nat) (s : RamState) : RamState :=
  afterStep s len fun t =>
    repCount (stosDownSpec n { t with Next_IP := BitVec.add s.RIP (BitVec.ofNat 64 len) })

theorem repStosDownAfter_external (n len : Nat) (s : RamState) :
    (repStosDownAfter n len s).external =
      memStore s.external (rdi.read s) ((Operand.reg 0 : Operand n).read s) := rfl

@[simp] theorem repStosDownAfter_rflags (n len : Nat) (s : RamState) :
    (repStosDownAfter n len s).RFLAGS = s.RFLAGS := rfl

theorem repStosDownAfter_gpr (n len : Nat) (s : RamState) :
    (repStosDownAfter n len s).GPR =
      Vector.set (Vector.set s.GPR 7 (s.GPR[7] - BitVec.ofNat _ (n / 8))) 1 (s.GPR[1] - 1) := by
  simp [repStosDownAfter, repCount, afterStep, finishStep, stosDownSpec, Operand.write, Operand.read,
    dataAccess, afterFetches, beforeFetch, resetStepFields, gprIndex, mergeGPR_64, Vector.getElem_set]
  rfl

theorem repStosDownAfter_rdi (n len : Nat) (s : RamState) :
    rdi.read (repStosDownAfter n len s) = rdi.read s - BitVec.ofNat 64 (n / 8) := by
  simp [Operand.read, repStosDownAfter_gpr, gprIndex, Vector.getElem_set]
  rfl

theorem repStosDownAfter_rcx (n len : Nat) (s : RamState) :
    rcx.read (repStosDownAfter n len s) = rcx.read s - 1 := by
  simp [Operand.read, repStosDownAfter_gpr, gprIndex]

theorem repStosDownAfter_rax (n len : Nat) (s : RamState) :
    (Operand.reg 0 : Operand n).read (repStosDownAfter n len s) = (Operand.reg 0 : Operand n).read s := by
  simp [Operand.read, repStosDownAfter_gpr, gprIndex]

theorem rcx_read_stosDownSpec (n : Nat) (t : RamState) : rcx.read (stosDownSpec n t) = rcx.read t := by
  simp only [stosDownSpec]
  rw [Operand.read_write_reg_of_ne _ (by decide), Operand.read_reg_write_mem,
    Operand.read_reg_dataAccess]

theorem repStosDownAfter_repeat (n len : Nat) (s : RamState) :
    (repStosDownAfter n len s).Repeat_String_Operation = !(rcx.read s - 1 == 0#64) := by
  simp only [repStosDownAfter, afterStep, finishStep, repCount, rcx_read_stosDownSpec]
  rfl

theorem repStosDownAfter_rip (n len : Nat) (s : RamState) (hmsr : s.«MSRLIST::In_Process» = false) :
    (repStosDownAfter n len s).RIP =
      if rcx.read s - 1 = 0 then BitVec.add s.RIP (BitVec.ofNat 64 len) else s.RIP := by
  simp only [repStosDownAfter, afterStep, finishStep, repCount, rcx_read_stosDownSpec]
  simp [stosDownSpec, Operand.write, dataAccess, afterFetches, beforeFetch, resetStepFields, hmsr]

theorem AgreesExcept.repStosDown (n len : Nat) (s : RamState) :
    AgreesExcept [.reg 1, .reg 7, .mem (rdi.read s) (n / 8), .rip] (clearRep s)
      (clearRep (repStosDownAfter n len s)) := by
  refine ⟨fun c hc hm => ?_, fun x hx => ?_, ?_, fun x hx => ?_⟩
  · cases c with
    | reg r =>
      have h1' : r ≠ 1 := fun h => hc (by simp [h])
      have h1 : r.toNat ≠ 1 := fun e => h1' (BitVec.eq_of_toNat_eq e)
      have h7' : r ≠ 7 := fun h => hc (by simp [h])
      have h7 : r.toNat ≠ 7 := fun e => h7' (BitVec.eq_of_toNat_eq e)
      simp [Component.Agrees, clearRep, repStosDownAfter_gpr, gprIndex, Ne.symm h1, Ne.symm h7]
    | flags => rfl
    | rip => exact absurd (by simp) hc
    | mem a len => exact absurd hm (by simp [Component.isMem])
    | xmm x => exact Component.agrees_xmm_of_zmm rfl x
    | mxcsr => rfl
    | fpr x => exact Component.agrees_fpr_of_fp87 rfl x
    | fsw => rfl
    | fcc => rfl
    | ftw => rfl
    | fcw => rfl
    | fsBase => rfl
    | gsBase => rfl
    | fpuPtr => rfl
    | df => rfl
  · simp only [clearRep_external]
    rw [repStosDownAfter_external]
    apply memStore_getElem?_of_ne
    intro i hi he
    exact hx (.mem (rdi.read s) (n / 8)) (by simp) ⟨i, hi, he.symm⟩
  · simp only [fixedPart, clearRep, repStosDownAfter, repCount, afterStep, finishStep, stosDownSpec,
      Operand.write, dataAccess, afterFetches, beforeFetch, resetStepFields]
  · simp only [clearRep_external] at hx ⊢
    rw [repStosDownAfter_external]
    exact memStore_isSome _ _ _ x hx

theorem ReadyMidRep.repStosDown [Bindings] {s : RamState} (h : ReadyMidRep s) (n len : Nat)
    (hdst : (rdi.read s).toNat + n / 8 ≤ 2^32)
    (htables : PageTableEntriesApart (rdi.read s).toNat (n / 8)) :
    ReadyMidRep (repStosDownAfter n len s) := by
  have htab : IdentityPageTableMemory (clearRep (repStosDownAfter n len s)).external := by
    rw [clearRep_external, repStosDownAfter_external]
    exact IdentityPageTableMemory.memStore ((ReadyToStep.ram (s := clearRep s) h).memory).tables _ _
      hdst htables
  have : ReadyToStep (clearRep (repStosDownAfter n len s)) :=
    ReadyToStep.of_agreesExcept h.clear (AgreesExcept.repStosDown n len s) htab
  exact this

theorem repStosDownAfter_fill (n len : Nat) (s : RamState) (hn : n ≤ 128) (i : Nat) (hi : i < n / 8) :
    (repStosDownAfter n len s).external[rdi.read s + BitVec.ofNat 64 i]? =
      some (storedByte ((Operand.reg 0 : Operand n).read s) i) := by
  rw [repStosDownAfter_external, memStore_getElem?_self _ _ _ hn i hi]

theorem rep_stosq_down_step [inst : Bindings] (hstride : Prelude.UnitStringStride inst) (s : RamState)
    (h : ReadyMidRep s) (pre : List UInt8) (hpre : ∀ p ∈ pre, ScanPrefix p)
    (hlen : pre.length ≤ 13)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hw : (scanContext s.DS (PrefixSegments.ofState s) pre).rex_w = 1)
    (hrep : (scanContext s.DS (PrefixSegments.ofState s) pre).rep_prefix = 243)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (hdf : DirectionFlagSet s.RFLAGS) (hcode : BytesAt s s.RIP (pre ++ [0xAB]))
    (hlow : s.RIP.toNat + (pre.length + 1) ≤ 2^32) (hcount : rcx.read s ≠ 0)
    (hwr : MemWritable s (rdi.read s) 8) :
    X86.Machine.step s = some (.next (repStosDownAfter 64 (pre.length + 1) s)) := by
  have hlen' : (pre ++ [0xAB]).length = pre.length + 1 := by simp
  have hlow' : s.RIP.toNat + (pre ++ [0xAB]).length ≤ 2^32 := by
    rw [hlen']; exact hlow
  have hf := h.fetchReady
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_userCodeSegment hf.cs hf.efer.lma
  have hdecode := decodeLegacy0_run_of_AB_rep_stosq s h _ hrex2 hw hrep _
    pre.length (by omega) (by simp) hcode hlow'
  have ht : DataReady (afterFetches (beforeFetch s) (pre.length + 2)) :=
    h.dataReady.of_sameControls ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl rfl rfl rfl rfl hf.tables
  have hcpu := (ReadyToStep.ram (s := clearRep s) h).cpu
  rw [rep_stosq_down_form hstride (afterFetches (beforeFetch s) (pre.length + 2)) _ _ ht (hmode _) haddr hrex2 hlock hw hcpu.es
    hdf hcount (hwr.of_external_eq rfl)] at hdecode
  have hpreserve : scanPreservesRepeat (0xAB : UInt8).toBitVec (scanContext s.DS (PrefixSegments.ofState s) pre) = true := by
    simp [scanPreservesRepeat, hrep]
  have hstep := step_scan_legacy0_midRep s _ h pre 0xAB [] hpre
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) (by omega) hcode hlow' hdecode
    ((hmode (pre.length + 2)).of_cs_lma_eq rfl rfl)
  rw [hpreserve] at hstep
  exact hstep

theorem rep_stosd_down_step [inst : Bindings] (hstride : Prelude.UnitStringStride inst) (s : RamState)
    (h : ReadyMidRep s) (pre : List UInt8) (hpre : ∀ p ∈ pre, ScanPrefix p)
    (hlen : pre.length ≤ 13)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hosz : (scanContext s.DS (PrefixSegments.ofState s) pre).osz_prefix_present = false)
    (hw : (scanContext s.DS (PrefixSegments.ofState s) pre).rex_w = 0)
    (hrep : (scanContext s.DS (PrefixSegments.ofState s) pre).rep_prefix = 243)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (hdf : DirectionFlagSet s.RFLAGS) (hcode : BytesAt s s.RIP (pre ++ [0xAB]))
    (hlow : s.RIP.toNat + (pre.length + 1) ≤ 2^32) (hcount : rcx.read s ≠ 0)
    (hwr : MemWritable s (rdi.read s) 4) :
    X86.Machine.step s = some (.next (repStosDownAfter 32 (pre.length + 1) s)) := by
  have hlen' : (pre ++ [0xAB]).length = pre.length + 1 := by simp
  have hlow' : s.RIP.toNat + (pre ++ [0xAB]).length ≤ 2^32 := by
    rw [hlen']; exact hlow
  have hf := h.fetchReady
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_userCodeSegment hf.cs hf.efer.lma
  have hdecode := decodeLegacy0_run_of_AB_rep_stosd s h _ hrex2 hosz hw hrep _
    pre.length (by omega) (by simp) hcode hlow'
  have ht : DataReady (afterFetches (beforeFetch s) (pre.length + 2)) :=
    h.dataReady.of_sameControls ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl rfl rfl rfl rfl hf.tables
  have hcpu := (ReadyToStep.ram (s := clearRep s) h).cpu
  rw [rep_stosd_down_form hstride (afterFetches (beforeFetch s) (pre.length + 2)) _ _ ht (hmode _) haddr hrex2 hlock hosz hw hcpu.es
    hdf hcount (hwr.of_external_eq rfl)] at hdecode
  have hpreserve : scanPreservesRepeat (0xAB : UInt8).toBitVec (scanContext s.DS (PrefixSegments.ofState s) pre) = true := by
    simp [scanPreservesRepeat, hrep]
  have hstep := step_scan_legacy0_midRep s _ h pre 0xAB [] hpre
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) (by omega) hcode hlow' hdecode
    ((hmode (pre.length + 2)).of_cs_lma_eq rfl rfl)
  rw [hpreserve] at hstep
  exact hstep

theorem rep_stosw_down_step [inst : Bindings] (hstride : Prelude.UnitStringStride inst) (s : RamState)
    (h : ReadyMidRep s) (pre : List UInt8) (hpre : ∀ p ∈ pre, ScanPrefix p)
    (hlen : pre.length ≤ 13)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hosz : (scanContext s.DS (PrefixSegments.ofState s) pre).osz_prefix_present = true)
    (hw : (scanContext s.DS (PrefixSegments.ofState s) pre).rex_w = 0)
    (hrep : (scanContext s.DS (PrefixSegments.ofState s) pre).rep_prefix = 243)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (hdf : DirectionFlagSet s.RFLAGS) (hcode : BytesAt s s.RIP (pre ++ [0xAB]))
    (hlow : s.RIP.toNat + (pre.length + 1) ≤ 2^32) (hcount : rcx.read s ≠ 0)
    (hwr : MemWritable s (rdi.read s) 2) :
    X86.Machine.step s = some (.next (repStosDownAfter 16 (pre.length + 1) s)) := by
  have hlen' : (pre ++ [0xAB]).length = pre.length + 1 := by simp
  have hlow' : s.RIP.toNat + (pre ++ [0xAB]).length ≤ 2^32 := by
    rw [hlen']; exact hlow
  have hf := h.fetchReady
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_userCodeSegment hf.cs hf.efer.lma
  have hdecode := decodeLegacy0_run_of_AB_rep_stosw s h _ hrex2 hosz hw hrep _
    pre.length (by omega) (by simp) hcode hlow'
  have ht : DataReady (afterFetches (beforeFetch s) (pre.length + 2)) :=
    h.dataReady.of_sameControls ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl rfl rfl rfl rfl hf.tables
  have hcpu := (ReadyToStep.ram (s := clearRep s) h).cpu
  rw [rep_stosw_down_form hstride (afterFetches (beforeFetch s) (pre.length + 2)) _ _ ht (hmode _) haddr hrex2 hlock hw hcpu.es
    hdf hcount (hwr.of_external_eq rfl)] at hdecode
  have hpreserve : scanPreservesRepeat (0xAB : UInt8).toBitVec (scanContext s.DS (PrefixSegments.ofState s) pre) = true := by
    simp [scanPreservesRepeat, hrep]
  have hstep := step_scan_legacy0_midRep s _ h pre 0xAB [] hpre
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) (by omega) hcode hlow' hdecode
    ((hmode (pre.length + 2)).of_cs_lma_eq rfl rfl)
  rw [hpreserve] at hstep
  exact hstep

theorem rep_stosb_down_step [inst : Bindings] (hstride : Prelude.UnitStringStride inst) (s : RamState)
    (h : ReadyMidRep s) (pre : List UInt8) (hpre : ∀ p ∈ pre, ScanPrefix p)
    (hlen : pre.length ≤ 13)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hrep : (scanContext s.DS (PrefixSegments.ofState s) pre).rep_prefix = 243)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (hdf : DirectionFlagSet s.RFLAGS) (hcode : BytesAt s s.RIP (pre ++ [0xAA]))
    (hlow : s.RIP.toNat + (pre.length + 1) ≤ 2^32) (hcount : rcx.read s ≠ 0)
    (hwr : MemWritable s (rdi.read s) 1) :
    X86.Machine.step s = some (.next (repStosDownAfter 8 (pre.length + 1) s)) := by
  have hlen' : (pre ++ [0xAA]).length = pre.length + 1 := by simp
  have hlow' : s.RIP.toNat + (pre ++ [0xAA]).length ≤ 2^32 := by
    rw [hlen']; exact hlow
  have hf := h.fetchReady
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_userCodeSegment hf.cs hf.efer.lma
  have hdecode := decodeLegacy0_run_of_AA_rep_stosb s h _ hrex2 hrep _
    pre.length (by omega) (by simp) hcode hlow'
  have ht : DataReady (afterFetches (beforeFetch s) (pre.length + 2)) :=
    h.dataReady.of_sameControls ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl rfl rfl rfl rfl hf.tables
  have hcpu := (ReadyToStep.ram (s := clearRep s) h).cpu
  rw [rep_stosb_down_form hstride (afterFetches (beforeFetch s) (pre.length + 2)) _ _ ht (hmode _) haddr hrex2 hlock hcpu.es
    hdf hcount (hwr.of_external_eq rfl)] at hdecode
  have hpreserve : scanPreservesRepeat (0xAA : UInt8).toBitVec (scanContext s.DS (PrefixSegments.ofState s) pre) = true := by
    simp [scanPreservesRepeat, hrep]
  have hstep := step_scan_legacy0_midRep s _ h pre 0xAA [] hpre
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) (by omega) hcode hlow' hdecode
    ((hmode (pre.length + 2)).of_cs_lma_eq rfl rfl)
  rw [hpreserve] at hstep
  exact hstep

end X86Proofs
