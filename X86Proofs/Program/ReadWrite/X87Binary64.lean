import X86Proofs.Instructions.Fld.Process
import X86Proofs.Instructions.Fstp.Process

import X86Proofs.Program.ReadWrite.X87Binary64After

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

set_option maxRecDepth 1500
set_option maxHeartbeats 120000

variable {σ : Type} [PhysicalMemory σ]
variable [Bindings] [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
  [MemoryModel σ] [DataModel σ]

/-- Decoding, permission and x87 stack checks together give the step, its full observable
effect and its exact memory. -/
theorem fld64_cert (p : BitVec 64) (pre : List UInt8) (am : AddrMode) (hv : am.Valid)
    (hpref : X87Prefixes pre am) (s : X86.State σ) (h : ReadyToStep s)
    (hcode : CodeIn (codeRange p (pre ++ 0xdd :: am.modrm 0 :: am.tail)) s)
    (hmem : DataLoadPre p (fun t => am.addr t (p + BitVec.ofNat 64 (pre.length + 2 + am.tail.length))) 8 s)
    (hstack : X87StackOk false s) (hcs : s.CS.selector = 0x33)
    (hcr0 : Prelude.CR0.SSEEnabled s.CR0)
    (hcfg : Config.Value.Feature_FIP_Use_Linear_Address.value = false)
    (hfdp : Prelude.ReportsCPUFeature Bindings.processor s CPUID_FDP_EXCPTN_ONLY_Encoding false) :
    let len := pre.length + 2 + am.tail.length
    let u := fld64After s len am
    let e := fld64Effect p len am s
    X86.Machine.step s inferInstance inferInstance = some (.next u) ∧ ReadyToStep u ∧
      e.Holds s u ∧ u.external = (applyWrites s e.writes).external := by
  have hrip := hmem.rip
  subst p
  obtain ⟨ha, hr, hl, hctx⟩ := hpref.context s.DS (PrefixSegments.ofState s)
  have hlen := hpref.length
  have htail := am.tail_length_le
  have hlow := hcode.below (by simp; omega) (by simp; omega)
  simp only [List.length_append, List.length_cons] at hlow
  have ⟨hm, hes, ht⟩ := hstack
  simp only [Operand.read_fsw, fswES_fswRest] at hes
  simp only [Bool.false_eq_true, ite_false, Operand.read_fsw, fswTop_fswRest,
    Operand.read_ftw, Operand.read_fpr, Operand.read_fcw] at ht
  have hstep := fld_m64_step_data s h hcr0 hes hm hfdp hcfg pre hpref.scan hpref.length ha hr hl
    am hv hctx ht hcode.bytesAt (by omega) hmem.read
  let len := pre.length + 2 + am.tail.length
  have hh := fld64After_holds s h len am hcs
  refine ⟨hstep, ?_, hh, ?_⟩
  · exact h.of_fixedPart hh.agrees.rest rfl
  · change s.external = (applyWrites s _).external
    symm
    apply applyWrites_external_of_noMem
    intro w hw
    simp only [fld64Effect, x87MemWrites, List.mem_append, List.mem_map, List.mem_cons,
      List.mem_nil_iff, or_false] at hw
    rcases hw with ⟨_, _, rfl⟩ | rfl | rfl | rfl | rfl <;> rfl

/-- Decoding, permission and x87 stack checks together give the step, its full observable
effect and its exact memory. -/
theorem fstp64_cert (p : BitVec 64) (pre : List UInt8) (am : AddrMode) (hv : am.Valid)
    (hpref : X87Prefixes pre am) (s : X86.State σ) (h : ReadyToStep s)
    (hcode : CodeIn (codeRange p (pre ++ 0xdd :: am.modrm 3 :: am.tail)) s)
    (hmem : DataStorePre p (fun t => am.addr t (p + BitVec.ofNat 64 (pre.length + 2 + am.tail.length))) 8 s)
    (hstack : X87StackOk true s) (hcs : s.CS.selector = 0x33)
    (hcr0 : Prelude.CR0.SSEEnabled s.CR0)
    (hcfg : Config.Value.Feature_FIP_Use_Linear_Address.value = false)
    (hfdp : Prelude.ReportsCPUFeature Bindings.processor s CPUID_FDP_EXCPTN_ONLY_Encoding false) :
    let len := pre.length + 2 + am.tail.length
    let u := fstp64After s len am
    let e := fstp64Effect p len am s
    X86.Machine.step s inferInstance inferInstance = some (.next u) ∧ ReadyToStep u ∧
      e.Holds s u ∧ u.external = (applyWrites s e.writes).external := by
  have hrip := hmem.rip
  subst p
  obtain ⟨ha, hr, hl, hctx⟩ := hpref.context s.DS (PrefixSegments.ofState s)
  have hlen := hpref.length
  have htail := am.tail_length_le
  have hlow := hcode.below (by simp; omega) (by simp; omega)
  simp only [List.length_append, List.length_cons] at hlow
  have ⟨hm, hes, ht⟩ := hstack
  simp only [Operand.read_fsw, fswES_fswRest] at hes
  simp only [ite_true, Operand.read_fsw, fswTop_fswRest,
    Operand.read_ftw, Operand.read_fpr, Operand.read_fcw] at ht
  have hstep := fstp_m64_step_data s h hcr0 hes hm hfdp hcfg pre hpref.scan hpref.length ha hr hl
    am hv hctx ht.1 ht.2 hcode.bytesAt (by omega) hmem.write
  let len := pre.length + 2 + am.tail.length
  have hh := fstp64After_holds s h len am hcs hmem.write
  refine ⟨hstep, ?_, hh, ?_⟩
  · exact h.of_fixedPart_model hh.agrees.rest
      (DataModel.modelReady_memStore _ _ h.model hmem.write.low hmem.write.safe hh.agrees.rest rfl)
  · simp only [fstp64Effect, fstp64Value_eq, applyWrites_cons]
    rw [applyWrites_external_of_noMem]
    · rfl
    · intro w hw
      simp only [x87MemWrites, List.mem_cons, List.mem_nil_iff, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> rfl

end X86Proofs
