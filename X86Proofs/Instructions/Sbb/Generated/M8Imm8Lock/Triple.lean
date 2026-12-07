import X86Proofs.Instructions.Sbb.Generated.M8Imm8Lock.Step
import X86Proofs.Instructions.Sbb.Generated.M8Imm8Lock.Encode
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Program.Compose
import X86Proofs.Instructions.Sbb.Generated.M8Imm8.Triple

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {τ : Type} [PhysicalMemory τ] {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem sbb_lock_m8_imm8_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) 
    (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : UInt8) (c : Bool) :
    StepEffect (σ := σ)
      (fun s => DataLockedRmwPre p (fun s => am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length))) 1 s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (0xF0 :: 0x80 :: am.modrm 3 :: (am.tail ++ [imm])))
      (sbbM8Imm8Effect p (4 + am.tail.length) am imm.toBitVec c) := by
  rintro s h hcode ⟨⟨⟨hp, hw, hrmw⟩, hlk⟩, hc⟩
  subst hp
  subst hc
  have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append] at this
    omega
  have hstep := sbb_lock_m8_imm8_step s h [0xF0] (scanPrefix_lock_cons (by simp)) (by simp)
    (by rw [scanContext_lock_cons]; rfl) (by rw [scanContext_lock_cons]; rfl)
    (by rw [scanContext_lock_cons]; rfl) am hv
    (by rw [scanContext_lock_cons]; exact ((AddrContext.legacy _ am hx hb).withLock).toSeg) imm
    hcode.bytesAt hlow (by rw [scanContext_lock_cons]; exact hw) (by rw [scanContext_lock_cons]; exact hrmw)
    (by rw [scanContext_lock_cons]; exact hlk)
  simp only [scanContext_lock_cons, BitVec.signExtend_eq] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw_data h _ _ _ _ _ hw.low hw.safe,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw_of_accessible (n := 8) s _ (by decide) (by decide)
      _ _ _ _ hw.mem hw.low
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem sbb_lock_m8_imm8_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) 
    (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : UInt8) (c : Bool) :
    StepExact (σ := σ)
      (fun s => DataLockedRmwPre p (fun s => am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length))) 1 s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (0xF0 :: 0x80 :: am.modrm 3 :: (am.tail ++ [imm])))
      (sbbM8Imm8Effect p (4 + am.tail.length) am imm.toBitVec c) :=
  StepExact.of_step fun s h hcode hpre => by
    revert hpre
    rintro ⟨⟨⟨hp, hw, hrmw⟩, hlk⟩, hc⟩
    subst hp
    subst hc
    have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ memoryLimit σ := by
      have := am.tail_length_le
      have := hcode.below (by simp) (by simp; omega)
      simp only [List.length_cons, List.length_append] at this
      omega
    have hstep := sbb_lock_m8_imm8_step s h [0xF0] (scanPrefix_lock_cons (by simp)) (by simp)
      (by rw [scanContext_lock_cons]; rfl) (by rw [scanContext_lock_cons]; rfl)
      (by rw [scanContext_lock_cons]; rfl) am hv
      (by rw [scanContext_lock_cons]; exact ((AddrContext.legacy _ am hx hb).withLock).toSeg) imm
      hcode.bytesAt hlow (by rw [scanContext_lock_cons]; exact hw) (by rw [scanContext_lock_cons]; exact hrmw)
      (by rw [scanContext_lock_cons]; exact hlk)
    simp only [scanContext_lock_cons, BitVec.signExtend_eq] at hstep
    exact ⟨_, hstep, rfl⟩

theorem sbb_lock_m8_imm8_effect_step [Bindings] (p : BitVec 64) 
    (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : UInt8) (c : Bool) :
    StepEffect (fun s => LockedRmwPre p am 1 (4 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (0xF0 :: 0x80 :: am.modrm 3 :: (am.tail ++ [imm])))
      (sbbM8Imm8Effect p (4 + am.tail.length) am imm.toBitVec c) :=
  (sbb_lock_m8_imm8_effect_step_data p am hv hx hb imm c).mono_pre fun _ h => ⟨LockedRmwPre.data h.1, h.2⟩

theorem sbb_lock_m8_imm8_triple_of_bytes [Bindings] (p : BitVec 64) 
    (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : UInt8) (c : Bool) :
    Triple (fun s => LockedRmwPre p am 1 (4 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (0xF0 :: 0x80 :: am.modrm 3 :: (am.tail ++ [imm])))
      (Effect.post (sbbM8Imm8Effect p (4 + am.tail.length) am imm.toBitVec c)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [sbbM8Imm8Effect_components]; exact mem_components_rmw _ _) hpre.1.rmw.code (by simp; omega))
    (sbb_lock_m8_imm8_effect_step p am hv hx hb imm c)

theorem sbb_lock_m8_imm8_rex_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : UInt8) (c : Bool) :
    StepEffect (σ := σ)
      (fun s => DataLockedRmwPre p (fun s => am.addr s (p + BitVec.ofNat 64 (5 + am.tail.length))) 1 s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (0xF0 :: rex :: 0x80 :: am.modrm 3 :: (am.tail ++ [imm])))
      (sbbM8Imm8Effect p (5 + am.tail.length) am imm.toBitVec c) := by
  rintro s h hcode ⟨⟨⟨hp, hw, hrmw⟩, hlk⟩, hc⟩
  subst hp
  subst hc
  have hlow : s.RIP.toNat + (5 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append] at this
    omega
  have hstep := sbb_lock_m8_imm8_step s h [0xF0, rex] (scanPrefix_lock_cons (by simpa using hr.scanPrefix)) (by simp)
    (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; rfl) (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; rfl)
    (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; rfl) am hv
    (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact ((AddrContext.rex _ _ am hx hb).withLock).toSeg) imm
    hcode.bytesAt hlow (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact hw) (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact hrmw)
    (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact hlk)
  simp only [scanContext_lock_cons, scanContext_rex _ _ hr, BitVec.signExtend_eq] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw_data h _ _ _ _ _ hw.low hw.safe,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw_of_accessible (n := 8) s _ (by decide) (by decide)
      _ _ _ _ hw.mem hw.low
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem sbb_lock_m8_imm8_rex_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : UInt8) (c : Bool) :
    StepExact (σ := σ)
      (fun s => DataLockedRmwPre p (fun s => am.addr s (p + BitVec.ofNat 64 (5 + am.tail.length))) 1 s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (0xF0 :: rex :: 0x80 :: am.modrm 3 :: (am.tail ++ [imm])))
      (sbbM8Imm8Effect p (5 + am.tail.length) am imm.toBitVec c) :=
  StepExact.of_step fun s h hcode hpre => by
    revert hpre
    rintro ⟨⟨⟨hp, hw, hrmw⟩, hlk⟩, hc⟩
    subst hp
    subst hc
    have hlow : s.RIP.toNat + (5 + am.tail.length) ≤ memoryLimit σ := by
      have := am.tail_length_le
      have := hcode.below (by simp) (by simp; omega)
      simp only [List.length_cons, List.length_append] at this
      omega
    have hstep := sbb_lock_m8_imm8_step s h [0xF0, rex] (scanPrefix_lock_cons (by simpa using hr.scanPrefix)) (by simp)
      (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; rfl) (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; rfl)
      (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; rfl) am hv
      (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact ((AddrContext.rex _ _ am hx hb).withLock).toSeg) imm
      hcode.bytesAt hlow (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact hw) (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact hrmw)
      (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact hlk)
    simp only [scanContext_lock_cons, scanContext_rex _ _ hr, BitVec.signExtend_eq] at hstep
    exact ⟨_, hstep, rfl⟩

theorem sbb_lock_m8_imm8_rex_effect_step [Bindings] (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : UInt8) (c : Bool) :
    StepEffect (fun s => LockedRmwPre p am 1 (5 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (0xF0 :: rex :: 0x80 :: am.modrm 3 :: (am.tail ++ [imm])))
      (sbbM8Imm8Effect p (5 + am.tail.length) am imm.toBitVec c) :=
  (sbb_lock_m8_imm8_rex_effect_step_data p rex hr am hv hx hb imm c).mono_pre fun _ h => ⟨LockedRmwPre.data h.1, h.2⟩

theorem sbb_lock_m8_imm8_rex_triple_of_bytes [Bindings] (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : UInt8) (c : Bool) :
    Triple (fun s => LockedRmwPre p am 1 (5 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (0xF0 :: rex :: 0x80 :: am.modrm 3 :: (am.tail ++ [imm])))
      (Effect.post (sbbM8Imm8Effect p (5 + am.tail.length) am imm.toBitVec c)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [sbbM8Imm8Effect_components]; exact mem_components_rmw _ _) hpre.1.rmw.code (by simp; omega))
    (sbb_lock_m8_imm8_rex_effect_step p rex hr am hv hx hb imm c)
theorem sbb_lock_m8_imm8_seg_effect_step [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) 
    (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : UInt8) (c : Bool) :
    StepEffect (fun s => SegLockedRmwPre p r base am 1 (5 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (r.prefixByte :: 0xF0 :: 0x80 :: am.modrm 3 :: (am.tail ++ [imm])))
      (sbbM8Imm8SegEffect p (5 + am.tail.length) base am imm.toBitVec c) := by
  intro s h hcode ⟨hpre, hc⟩
  have hlk := segLockedRmw_lock hpre
  replace hpre := hpre.rmw
  obtain ⟨hp, hseg, hbase, hread, htables⟩ := segRmw_facts hpre
  subst hp hbase
  subst hc
  have hlow : s.RIP.toNat + (5 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [r.prefixByte, 0xF0] =
      withSeg (withLock (scanContext s.DS (PrefixSegments.ofState s) [])) (r.select (PrefixSegments.ofState s)) := by
    rw [scanContext_seg_cons _ _ r [0xF0]
      (noSegPrefix_cons noSegPrefix_f0 noSegPrefix_nil), scanContext_lock_cons]
  have hstep := sbb_lock_m8_imm8_step s h [r.prefixByte, 0xF0] (scanPrefix_seg_cons r (scanPrefix_lock_cons (by simp))) (by simp)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) am hv
    (by rw [hsc]; exact ((AddrContext.legacy _ am hx hb).withLock).withSeg hseg) imm
    hcode.bytesAt hlow (by rw [hsc, segAddr_withSeg]; exact ⟨hread.low, hread.mem, htables⟩) (by rw [hsc, segAddr_withSeg]; exact hread.mem)
    (by rw [hsc, segAddr_withSeg]; exact hlk)
  simp only [hsc, segAddr_withSeg, BitVec.signExtend_eq] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw h _ _ _ _ _ hread.low htables,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw (n := 8) s _ (by decide) (by decide) _ _ _ _
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem sbb_lock_m8_imm8_seg_triple_of_bytes [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) 
    (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : UInt8) (c : Bool) :
    Triple (fun s => SegLockedRmwPre p r base am 1 (5 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (r.prefixByte :: 0xF0 :: 0x80 :: am.modrm 3 :: (am.tail ++ [imm])))
      (Effect.post (sbbM8Imm8SegEffect p (5 + am.tail.length) base am imm.toBitVec c)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [sbbM8Imm8SegEffect_components]; exact mem_components_rmw _ _) hpre.1.rmw.store.code (by simp; omega))
    (sbb_lock_m8_imm8_seg_effect_step p r base am hv hx hb imm c)
theorem sbb_lock_m8_imm8_rex_seg_effect_step [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : UInt8) (c : Bool) :
    StepEffect (fun s => SegLockedRmwPre p r base am 1 (6 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (r.prefixByte :: 0xF0 :: rex :: 0x80 :: am.modrm 3 :: (am.tail ++ [imm])))
      (sbbM8Imm8SegEffect p (6 + am.tail.length) base am imm.toBitVec c) := by
  intro s h hcode ⟨hpre, hc⟩
  have hlk := segLockedRmw_lock hpre
  replace hpre := hpre.rmw
  obtain ⟨hp, hseg, hbase, hread, htables⟩ := segRmw_facts hpre
  subst hp hbase
  subst hc
  have hlow : s.RIP.toNat + (6 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [r.prefixByte, 0xF0, rex] =
      withSeg (withLock (rexContext s.DS rex.toBitVec)) (r.select (PrefixSegments.ofState s)) := by
    rw [scanContext_seg_cons _ _ r [0xF0, rex]
      (noSegPrefix_cons noSegPrefix_f0 (noSegPrefix_cons hr.noSegPrefix noSegPrefix_nil)), scanContext_lock_cons, scanContext_rex _ _ hr]
  have hstep := sbb_lock_m8_imm8_step s h [r.prefixByte, 0xF0, rex] (scanPrefix_seg_cons r (scanPrefix_lock_cons (by simpa using hr.scanPrefix))) (by simp)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) am hv
    (by rw [hsc]; exact ((AddrContext.rex _ _ am hx hb).withLock).withSeg hseg) imm
    hcode.bytesAt hlow (by rw [hsc, segAddr_withSeg]; exact ⟨hread.low, hread.mem, htables⟩) (by rw [hsc, segAddr_withSeg]; exact hread.mem)
    (by rw [hsc, segAddr_withSeg]; exact hlk)
  simp only [hsc, segAddr_withSeg, BitVec.signExtend_eq] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw h _ _ _ _ _ hread.low htables,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw (n := 8) s _ (by decide) (by decide) _ _ _ _
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem sbb_lock_m8_imm8_rex_seg_triple_of_bytes [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : UInt8) (c : Bool) :
    Triple (fun s => SegLockedRmwPre p r base am 1 (6 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (r.prefixByte :: 0xF0 :: rex :: 0x80 :: am.modrm 3 :: (am.tail ++ [imm])))
      (Effect.post (sbbM8Imm8SegEffect p (6 + am.tail.length) base am imm.toBitVec c)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [sbbM8Imm8SegEffect_components]; exact mem_components_rmw _ _) hpre.1.rmw.store.code (by simp; omega))
    (sbb_lock_m8_imm8_rex_seg_effect_step p r base rex hr am hv hx hb imm c)
theorem sbb_lock_m8_imm8_a32_effect_step [Bindings] (p : BitVec 64) 
    (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : UInt8) (c : Bool) :
    StepEffect (fun s => LockedRmw32Pre p am 1 (5 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (0x67 :: 0xF0 :: 0x80 :: am.modrm 3 :: (am.tail ++ [imm])))
      (sbbM8Imm8A32Effect p (5 + am.tail.length) am imm.toBitVec c) := by
  intro s h hcode ⟨hpre, hc⟩
  have hlk := lockedRmw32_lock hpre
  replace hpre := hpre.rmw
  obtain ⟨hread, htables⟩ := rmw32_facts hpre
  obtain ⟨hp, -⟩ := hpre
  subst hp
  subst hc
  have hlow : s.RIP.toNat + (5 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [0x67, 0xF0] =
      withAsz (withLock (scanContext s.DS (PrefixSegments.ofState s) [])) := by
    rw [scanContext_asz_cons, scanContext_lock_cons]
  have hstep := sbb_lock_m8_imm8_a32_step s h [0x67, 0xF0] (scanPrefix_asz_cons (scanPrefix_lock_cons (by simp))) (by simp)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) am hv
    (by rw [hsc]; exact ((AddrContext.legacy _ am hx hb).withLock).toSeg.withAsz) imm
    hcode.bytesAt hlow (by rw [hsc]; exact ⟨hread.low, hread.mem, htables⟩) (by rw [hsc]; exact hread.mem)
    (by rw [hsc]; exact hlk)
  simp only [hsc, BitVec.signExtend_eq] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw h _ _ _ _ _ hread.low htables,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw (n := 8) s _ (by decide) (by decide) _ _ _ _
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem sbb_lock_m8_imm8_a32_triple_of_bytes [Bindings] (p : BitVec 64) 
    (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : UInt8) (c : Bool) :
    Triple (fun s => LockedRmw32Pre p am 1 (5 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (0x67 :: 0xF0 :: 0x80 :: am.modrm 3 :: (am.tail ++ [imm])))
      (Effect.post (sbbM8Imm8A32Effect p (5 + am.tail.length) am imm.toBitVec c)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [sbbM8Imm8A32Effect_components]; exact mem_components_rmw _ _) hpre.1.rmw.code (by simp; omega))
    (sbb_lock_m8_imm8_a32_effect_step p am hv hx hb imm c)
theorem sbb_lock_m8_imm8_rex_a32_effect_step [Bindings] (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : UInt8) (c : Bool) :
    StepEffect (fun s => LockedRmw32Pre p am 1 (6 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (0x67 :: 0xF0 :: rex :: 0x80 :: am.modrm 3 :: (am.tail ++ [imm])))
      (sbbM8Imm8A32Effect p (6 + am.tail.length) am imm.toBitVec c) := by
  intro s h hcode ⟨hpre, hc⟩
  have hlk := lockedRmw32_lock hpre
  replace hpre := hpre.rmw
  obtain ⟨hread, htables⟩ := rmw32_facts hpre
  obtain ⟨hp, -⟩ := hpre
  subst hp
  subst hc
  have hlow : s.RIP.toNat + (6 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [0x67, 0xF0, rex] =
      withAsz (withLock (rexContext s.DS rex.toBitVec)) := by
    rw [scanContext_asz_cons, scanContext_lock_cons, scanContext_rex _ _ hr]
  have hstep := sbb_lock_m8_imm8_a32_step s h [0x67, 0xF0, rex] (scanPrefix_asz_cons (scanPrefix_lock_cons (by simpa using hr.scanPrefix))) (by simp)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) am hv
    (by rw [hsc]; exact ((AddrContext.rex _ _ am hx hb).withLock).toSeg.withAsz) imm
    hcode.bytesAt hlow (by rw [hsc]; exact ⟨hread.low, hread.mem, htables⟩) (by rw [hsc]; exact hread.mem)
    (by rw [hsc]; exact hlk)
  simp only [hsc, BitVec.signExtend_eq] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw h _ _ _ _ _ hread.low htables,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw (n := 8) s _ (by decide) (by decide) _ _ _ _
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem sbb_lock_m8_imm8_rex_a32_triple_of_bytes [Bindings] (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : UInt8) (c : Bool) :
    Triple (fun s => LockedRmw32Pre p am 1 (6 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (0x67 :: 0xF0 :: rex :: 0x80 :: am.modrm 3 :: (am.tail ++ [imm])))
      (Effect.post (sbbM8Imm8A32Effect p (6 + am.tail.length) am imm.toBitVec c)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [sbbM8Imm8A32Effect_components]; exact mem_components_rmw _ _) hpre.1.rmw.code (by simp; omega))
    (sbb_lock_m8_imm8_rex_a32_effect_step p rex hr am hv hx hb imm c)

theorem sbb_lock_m8_imm8_triple [Bindings] (p : BitVec 64) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 8) (c : Bool) :
    Triple (fun s => LockedRmwPre p am 1 (4 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (encodeSbbLockM8Imm8 am imm))
      (Effect.post (sbbM8Imm8Effect p (4 + am.tail.length) am imm c)) :=
  sbb_lock_m8_imm8_triple_of_bytes p am hv hx hb (UInt8.ofBitVec imm) c

theorem sbb_lock_m8_imm8_seg_triple [Bindings] (p : BitVec 64) (r : SegReg) (base : BitVec 64)
    (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 8) (c : Bool) :
    Triple (fun s => SegLockedRmwPre p r base am 1 (5 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (r.prefixByte :: encodeSbbLockM8Imm8 am imm))
      (Effect.post (sbbM8Imm8SegEffect p (5 + am.tail.length) base am imm c)) :=
  sbb_lock_m8_imm8_seg_triple_of_bytes p r base am hv hx hb (UInt8.ofBitVec imm) c

theorem sbb_lock_m8_imm8_a32_triple [Bindings] (p : BitVec 64) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 8) (c : Bool) :
    Triple (fun s => LockedRmw32Pre p am 1 (5 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (0x67 :: encodeSbbLockM8Imm8 am imm))
      (Effect.post (sbbM8Imm8A32Effect p (5 + am.tail.length) am imm c)) :=
  sbb_lock_m8_imm8_a32_triple_of_bytes p am hv hx hb (UInt8.ofBitVec imm) c

end X86Proofs
