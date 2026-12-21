import X86Proofs.Step.LogicalToLinear
import X86Proofs.Step.ReadyToStepCore
import X86Proofs.Step.MemoryModel

/-!
# Instruction fetch

`Mem_Fetch ip n` for `n` = 8, 16, 32 or 64 bits of the instruction at RIP: on a `FetchReady`
state it returns the `n / 8` bytes stored at `ip`, `ip + 1`, … assembled little-endian, and uses up
the oracle bits lean-x86's address translation draws (464 per byte, `afterFetches`).

- `memFetch_byte_stages`: the four stages of one byte's fetch (logical address, linear address,
  physical address, the byte), from `Step/LogicalToLinear.lean` and `Step/Paging.lean`.
- `RamReady`: the bare machine's facts of a state ready to step, and the bare machine's
  `MemoryModel` instance, whose one-byte fetch is `memFetch_byte_stages`. With it the fetch lemmas
  of `Step/MemoryModel.lean` hold on the bare machine: `memFetch_run_imm` (the fetch of `n / 8`
  bytes, the value `immPartial b (n / 8)`), `memFetch_run` (one byte) and
  `memFetch_run_of_bytesAt` (byte `i` of an instruction stored at RIP, `BytesAt`).

Immediates as byte strings are in `Step/FetchImm.lean`.
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers
open scoped X86.Runtime.Syntax

/-- The `RamState` facts lean-x86's instruction fetch needs (all from `Prelude`). -/
structure FetchReady [instBindings : Bindings] (s : RamState) : Prop where
  cs : s.CS = userCodeSegment
  cr0 : Prelude.SupportedIntegerCR0 s.CR0
  cr3 : s.CR3 = 0x1000
  cr4 : Prelude.SupportedIntegerCR4 s.CR4
  efer : Prelude.SupportedIntegerEFER s.IA32_EFER
  maxPhysical : Bindings.processor.config.Max_Physical_Address = 52
  early : Bindings.processor.config.Feature_Early_Page_Access_Bit_Update = false
  lam : Prelude.ReportsCPUFeature Bindings.processor s CPUID_LAM_Encoding false
  lass : Prelude.ReportsCPUFeature Bindings.processor s CPUID_LASS_Encoding false
  /-- CPUID.CET_SS is answered (the page walk reads it on writes). -/
  cetSS : ∃ b, Prelude.ReportsCPUFeature Bindings.processor s CPUID_CET_SS_Encoding b
  /-- No physical address is in the SMRR range, so RAM reads are not blocked. -/
  smrr : Prelude.SMRRUnblocked instBindings s
  /-- Write-back memory type below 4 GiB at PAT selector 0. -/
  memoryType : Prelude.WriteBackMemoryType instBindings s 0
  tables : IdentityPageTableMemory s.external

theorem FetchReady.afterFetches [Bindings] {s : RamState} (h : FetchReady s) (k : Nat) :
    FetchReady (X86Proofs.afterFetches s k) :=
  have hst := SameControls.afterFetches s k
  ⟨h.cs, h.cr0, h.cr3, h.cr4, h.efer, h.maxPhysical, h.early, reportsCPUFeature_of_sameControls hst h.lam,
    reportsCPUFeature_of_sameControls hst h.lass, h.cetSS.imp fun _ => reportsCPUFeature_of_sameControls hst,
    smrrUnblocked_of_sameControls hst h.smrr,
    writeBackMemoryType_of_sameControls hst h.memoryType, h.tables⟩

/-! ### One byte of a fetch, stage by stage -/

/--
The four stages `Mem_Fetch` goes through for one byte at `ip` (below 4 GiB, present in RAM), on a
`FetchReady` state after `k` fetches: create the logical address (drawing the oracle bits),
translate it to linear (as an instruction fetch, lean-x86's `is_instruction_fetch := true`) and
physical addresses, and read the byte.
-/
theorem memFetch_byte_stages [Bindings] (s : RamState) (k : Nat) (ip : BitVec 64) (byte : UInt8)
    (h : FetchReady s) (haddr : ip.toNat < 2^32) (hmem : s.external[ip]? = some byte) :
    ∃ logical linear physical,
      (Create_Logical_Address (nullDataSegment userCodeSegment) ip 8).run (afterFetches s k) =
        (.ok logical, afterFetches s (k + 1)) ∧
      (Translate_Logical_To_Linear logical .Normal_Alignment userCodeSegment true).run
          (afterFetches s (k + 1)) =
        (.ok linear, afterFetches s (k + 1)) ∧
      (Translate_Linear_To_Physical linear .Memory_Execute).run (afterFetches s (k + 1)) =
        (.ok physical, afterFetches s (k + 1)) ∧
      (Physical_Mem_Fetch physical).run (afterFetches s (k + 1)) =
        (.ok byte.toBitVec, afterFetches s (k + 1)) := by
  have hm := h.afterFetches k
  let u := afterFetches s k
  let v : RamState := {u with oracle := oracleSkip u.oracle 464}
  have hv : v = afterFetches s (k + 1) := by
    simp only [v, u, afterFetches, oracleSkip_oracleSkip, Nat.mul_succ]
  have hmv : FetchReady v := hv ▸ h.afterFetches (k + 1)
  rw [← hv]
  let logical : Address_Translation :=
    { (logicalAddressFromOracle u.oracle (nullDataSegment userCodeSegment) u.CPL ip).1 with
      num_bytes := ((8 / 8 : Nat) : Int) }
  let linear : Address_Translation :=
    {logical with linear_address := ip, is_implicit_supervisor_mode_access := false}
  have hc := createLogicalAddress_run u (nullDataSegment userCodeSegment) ip 8 (by decide)
  have hcan := isCanonicalWrtPagingMode_run v ip 1 hm.cr0 hm.cr4 hm.efer.lme hmv.lam haddr
    (by omega) true
  have hl : (Translate_Logical_To_Linear logical .Normal_Alignment userCodeSegment true).run v =
      (.ok linear, v) :=
    translateLogicalToLinear_run v logical
      (computeLinearAddress_nullDataSegment_run v ip hm.efer.lma)
      (show Is_System_Segment (nullDataSegment userCodeSegment) = _ from rfl)
      (show (nullDataSegment userCodeSegment).is_code.isSome from rfl)
      (show Is_Null_Segment_Selector (nullDataSegment userCodeSegment).selector = _ from rfl) hm.cr0
      hm.efer.lma hmv.lass hcan .Normal_Alignment (by show (0 : Int) < ((8 / 8 : Nat) : Int); decide)
      (AlignmentOk.normal _ _)
  have htranslate : (Translate linear .Memory_Execute).run v =
      (.ok (writeBackIdentityTranslation linear), v) :=
    translate_run v hmv.smrr hmv.memoryType hm.cr3 hm.cr4 hm.efer.lme hm.maxPhysical hm.efer.nxe
      hm.early hm.tables hmv.cetSS linear .Memory_Execute rfl haddr
  have hsplit : (Is_Linear_Access_Split_Across4KB_Pages ip 1).run v = (.ok false, v) := by
    apply isLinearAccessSplitAcross4KBPages_run_of_fits v ip 1 hm.cr0 (by decide)
    have hmod := Int.emod_lt (ip.toNat : Int) (by decide : (4096 : Int) ≠ 0)
    omega
  have hp : (Translate_Linear_To_Physical linear .Memory_Execute).run v =
      (.ok (singleTranslation linear (writeBackIdentityTranslation linear)), v) :=
    translateLinearToPhysical_run v v linear .Memory_Execute _ hm.cr0 hsplit htranslate
  have hb : (Physical_Mem_Fetch (singleTranslation linear (writeBackIdentityTranslation linear))).run v =
      (.ok byte.toBitVec, v) :=
    physicalMemFetch_run _ _ hmv.smrr byte hmem
  exact ⟨logical, linear, _, hc, hl, hp, hb⟩

/-- Byte `i` of a byte string at `r` that lies below 4 GiB has an address below 4 GiB. -/
theorem code_address (r : BitVec 64) {i len : Nat} (hr : r.toNat + len ≤ 2^32) (hi : i < len) :
    (BitVec.add r (BitVec.ofNat 64 i)).toNat < 2^32 := by
  have ho : i < 2^64 := by omega
  change (r + BitVec.ofNat 64 i).toNat < 2^32
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho]
  omega

/-! ### Ready to step on the bare machine -/

/--
The bare machine's own facts of a state ready to step, from `Prelude`'s predicates for the
processor and memory-type configuration the bindings select.
-/
structure RamReady [instBindings : Bindings] (s : RamState) : Prop where
  /-- 64-bit integer CPU configuration (flat code segment, paging, debug controls). -/
  cpu : Prelude.SupportedIntegerCPU Bindings.processor s
  /-- Identity-mapped page tables for the low 4 GiB. -/
  memory : Prelude.IdentityMappedMemory s
  /-- No physical address is in the SMRR range, so RAM reads are not blocked. -/
  smrr : Prelude.SMRRUnblocked instBindings s
  /-- Write-back memory type below 4 GiB at PAT selector 0. -/
  memoryType : Prelude.WriteBackMemoryType instBindings s 0
  /-- CPUID.CET_SS is answered (the page walk reads it on writes). -/
  cetSS : ∃ b, Prelude.ReportsCPUFeature Bindings.processor s CPUID_CET_SS_Encoding b

/-- The bare machine's facts read only what no instruction writes and the page tables in
memory. -/
theorem RamReady.of_fixedPart_tables [Bindings] {s t : RamState} (h : RamReady s)
    (hfixed : fixedPart t = fixedPart s) (htables : IdentityPageTableMemory t.external) :
    RamReady t := by
  have hst := SameControls.of_fixedPart hfixed
  have hc := h.cpu
  have hcpl : t.CPL = s.CPL := congrArg (·.CPL) hfixed
  have hefer : t.IA32_EFER = s.IA32_EFER := congrArg (·.IA32_EFER) hfixed
  have hdr7 : t.DR7 = s.DR7 := congrArg (·.DR7) hfixed
  have haet : t.AET_EVENT_CTRL = s.AET_EVENT_CTRL := congrArg (·.AET_EVENT_CTRL) hfixed
  exact ⟨⟨(congrArg (·.CS) hfixed).trans hc.cs, (congrArg (·.SS) hfixed).trans hc.ss,
      (congrArg (·.DS) hfixed).trans hc.ds, (congrArg (·.ES) hfixed).trans hc.es,
      hcpl ▸ hc.cpl, hst.cr0 ▸ hc.cr0, hst.cr4 ▸ hc.cr4, hefer ▸ hc.efer, hc.maxPhysical,
      hc.early, reportsCPUFeature_of_sameControls hst hc.lam,
      reportsCPUFeature_of_sameControls hst hc.lass, hdr7 ▸ hc.debug, haet ▸ hc.aet⟩,
    ⟨(congrArg (·.CR3) hfixed).trans h.memory.cr3, htables⟩,
    smrrUnblocked_of_sameControls hst h.smrr,
    writeBackMemoryType_of_sameControls hst h.memoryType,
    h.cetSS.imp fun _ => reportsCPUFeature_of_sameControls hst⟩

theorem RamReady.of_fixedPart [Bindings] {s t : RamState} (h : RamReady s)
    (hfixed : fixedPart t = fixedPart s) (hmem : t.external = s.external) : RamReady t :=
  h.of_fixedPart_tables hfixed (hmem ▸ h.memory.tables)

/-- The fetch facts, at the state `Fetch_And_Execute` starts from. -/
theorem RamReady.fetchReady [Bindings] {s : RamState} (h : RamReady s) :
    FetchReady (beforeFetch s) :=
  have hst := SameControls.beforeFetch s
  ⟨h.cpu.cs, h.cpu.cr0, h.memory.cr3, h.cpu.cr4, h.cpu.efer, h.cpu.maxPhysical, h.cpu.early,
    reportsCPUFeature_of_sameControls hst h.cpu.lam, reportsCPUFeature_of_sameControls hst h.cpu.lass,
    h.cetSS.imp fun _ => reportsCPUFeature_of_sameControls hst,
    smrrUnblocked_of_sameControls hst h.smrr, writeBackMemoryType_of_sameControls hst h.memoryType,
    h.memory.tables⟩

/-! ### The bare machine's memory model -/

/-- The bare machine's memory model: fetch readiness is `FetchReady`, a code byte is a byte
present in RAM, addresses lie below 4 GiB, which the page tables identity-map, and a state is
ready to step under `RamReady`. -/
instance [Bindings] : MemoryModel Ram where
  toMemoryLayout := inferInstance
  ModelReady := RamReady
  FetchReady := FetchReady
  modelReady_of_fixedPart h hfixed hmem := h.of_fixedPart hfixed hmem
  modelReady_fetchReady h := h.fetchReady
  fetchReady_afterFetches h k := h.afterFetches k
  fetchReady_cs h := h.cs ▸ flatCode64_userCodeSegment
  fetchReady_lma h := h.efer.lma
  fetchReady_cr0 h := h.cr0.toProtectedModePaging
  fetchSegment h := ⟨nullDataSegment userCodeSegment, by rw [h.cs]; rfl⟩
  fetchByte s k ip byte h haddr hmem segment hsegment := by
    have hseg : segment = nullDataSegment userCodeSegment := by
      rw [h.cs] at hsegment
      exact (Except.ok.inj hsegment).symm
    subst hseg
    rw [h.cs]
    exact memFetch_byte_stages s k ip byte h haddr hmem

end X86Proofs
