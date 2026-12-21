import X86Proofs.Instructions.Movs.RepIter
import X86Proofs.Instructions.Movs.Generated.Rep.Decode
import X86Proofs.Instructions.Movs.Generated.Rep.Form

set_option autoImplicit false

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

private theorem rep_movsb_stride_form_data {σ : Type} [PhysicalMemory σ] [inst : Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] (hstride : Prelude.UnitStringStride inst)
    (t : X86.State σ) (ip : BitVec 64) (ctx : Instruction_Context)
    (h : DataModel.DataReady t) (hmode : In64BitMode t)
    (haddr : ctx.address_size = 64) (hrex2 : ctx.rex2_prefix_present = false)
    (hlock : ctx.lock_prefix_present = false)
    (hseg : ctx.seg_prefix_present = false) (hm64 : ctx.is_mode64 = true)
    (hds : t.DS.is_code.isSome ∧ t.DS.is_64bit_mode_data_segment.isSome)
    (hes : t.ES.is_code.isSome ∧ t.ES.is_64bit_mode_data_segment.isSome)
    (hcount : rcx.read t ≠ 0)
    (hrd : DataReadable t (rsi.read t) 1) (hwr : DataWritable t (rdi.read t) 1) :
    (X86.Instructions.REP_MOVSB_0 ip ctx).run t =
      (.ok (), repCount (movsStrideSpec 8 (movsDelta 8 (dfBit t.RFLAGS)) { t with Next_IP := ip })) := by
  rw [rep_movsb_dir_form_data hstride t ip ctx h hmode haddr hrex2 hlock hseg hm64 hds hes
    hcount hrd hwr]
  have dir : movsDirSpec 8 { t with Next_IP := ip } =
      movsStrideSpec 8 (movsDelta 8 (dfBit t.RFLAGS)) { t with Next_IP := ip } := by
    have flags : ({ t with Next_IP := ip } : X86.State σ).RFLAGS = t.RFLAGS := rfl
    rw [movsDirSpec, flags, movsDelta]
    split
    · rfl
    · simp only [movsDownSpec, movsStrideSpec, ← BitVec.sub_eq_add_neg]
  rw [dir]

private theorem rep_movsb_stride_step_data {σ : Type} [PhysicalMemory σ] [inst : Bindings]
    [translation : Translate_Linear_To_Physical.Semantics σ]
    [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ] [StringModel σ]
    (hstride : Prelude.UnitStringStride inst) (s : X86.State σ)
    (h : ReadyMidRep s) (pre : List UInt8) (hpre : ∀ p ∈ pre, ScanPrefix p)
    (hlen : pre.length ≤ 13)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hrep : (scanContext s.DS (PrefixSegments.ofState s) pre).rep_prefix = 243)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (hseg : (scanContext s.DS (PrefixSegments.ofState s) pre).seg_prefix_present = false)
    (hm64 : (scanContext s.DS (PrefixSegments.ofState s) pre).is_mode64 = true)
    (hcode : BytesAt s s.RIP (pre ++ [0xA4]))
    (hlow : s.RIP.toNat + (pre.length + 1) ≤ memoryLimit σ) (hcount : rcx.read s ≠ 0)
    (hrd : DataReadable s (rsi.read s) 1)
    (hwr : DataWritable s (rdi.read s) 1) :
    X86.Machine.step s translation events = some (.next (afterStep s (pre.length + 1) fun t =>
      repCount (movsStrideSpec 8 (movsDelta 8 (dfBit s.RFLAGS)) { t with Next_IP := BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 1)) }))) := by
  have hlen' : (pre ++ [0xA4]).length = pre.length + 1 := by simp
  have hlow' : s.RIP.toNat + (pre ++ [0xA4]).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have hf := h.modelFetchReady
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 (MemoryModel.fetchReady_cs (MemoryModel.fetchReady_afterFetches hf k))
      (MemoryModel.fetchReady_lma (MemoryModel.fetchReady_afterFetches hf k))
  have hdecode := decodeLegacy0_run_of_A4_rep_movsb_model s hf h.features _ hrex2 hrep _
    pre.length (by omega) (by simp) hcode hlow'
  have ht : DataModel.DataReady (afterFetches (beforeFetch s) (pre.length + 2)) :=
    DataModel.dataReady_of_fixedPart h.modelDataReady
      (by simp only [fixedPart, afterFetches, beforeFetch, resetStepFields]) rfl
  have hds : s.DS.is_code.isSome ∧ s.DS.is_64bit_mode_data_segment.isSome := by
    simpa using DataModel.modelReady_segments h.modelReady false
  rw [rep_movsb_stride_form_data hstride (afterFetches (beforeFetch s) (pre.length + 2)) _ _ ht (hmode _) haddr hrex2 hlock hseg hm64 hds h.es
    hcount (hrd.of_external_eq rfl) (hwr.of_external_eq rfl)] at hdecode
  have hpreserve : scanPreservesRepeat (0xA4 : UInt8).toBitVec (scanContext s.DS (PrefixSegments.ofState s) pre) = true := by
    simp [scanPreservesRepeat, hrep]
  have hstep := step_scan_legacy0_midRep_model s _ h pre 0xA4 [] hpre
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) (by omega) hcode hlow' hdecode
    ((hmode (pre.length + 2)).of_cs_lma_eq rfl rfl)
  rw [hpreserve] at hstep
  exact hstep

variable {σ : Type} [PhysicalMemory σ] [inst : Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [StringModel σ]

private theorem rep_movsb_stride_iter_step [DataModel σ] (stride : Prelude.UnitStringStride inst)
    (p : BitVec 64)
    (s : X86.State σ) (ready : ReadyMidRep s) (code : CodeIn (codeRange p [0xF3,0xA4]) s)
    (pre : RepMovsStridePre 1 p s) :
    X86.Machine.step s translation events = some (.next (afterStep s 2 fun t =>
      repCount (movsStrideSpec 8 (movsDelta 8 (dfBit s.RFLAGS)) { t with Next_IP := BitVec.add p 2 }))) := by
  have ip := pre.rip
  subst p
  exact rep_movsb_stride_step_data stride s ready [0xF3] (by simpa using scanPrefix_f3) (by simp)
    rfl rfl rfl rfl rfl rfl code.bytesAt
    (by simpa using code.below (by simp) (by simp)) pre.count pre.source pre.target

theorem rep_movsb_stride_iter_effect_step_data [DataModel σ] (stride : Prelude.UnitStringStride inst)
    (p : BitVec 64) :
    StepEffectRep (σ:=σ) (RepMovsStridePre 1 p) (codeRange p [0xF3,0xA4])
      (fun s=>repMovsStrideEffect 8 p 2 (movsDelta 8 (dfBit s.RFLAGS)) s) repIterFlag :=
  StepEffectRep.of_repMovsStride _ (by decide) (by decide) (fun _ pre=>⟨pre.rip,pre.target⟩)
    (rep_movsb_stride_iter_step stride p)

theorem rep_movsb_stride_iter_effect_exact_data [DataModel σ] (stride : Prelude.UnitStringStride inst)
    (p : BitVec 64) :
    StepExactRep (σ:=σ) (RepMovsStridePre 1 p) (codeRange p [0xF3,0xA4])
      (fun s=>repMovsStrideEffect 8 p 2 (movsDelta 8 (dfBit s.RFLAGS)) s) :=
  StepExactRep.of_repMovsStride _ (rep_movsb_stride_iter_step stride p)

end X86Proofs
