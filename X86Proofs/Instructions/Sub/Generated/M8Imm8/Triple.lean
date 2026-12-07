import X86Proofs.Instructions.Sub.Generated.M8Imm8.Step
import X86Proofs.Instructions.Sub.Generated.M8Imm8.Encode
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Program.Compose

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {τ : Type} [PhysicalMemory τ] {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

def subM8Imm8Effect (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (s : X86.State τ) :
    Effect :=
  let a := am.addr s (p + BitVec.ofNat 64 len)
  let x := (Operand.mem a : Operand 8).read s
  let y := imm
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.mem a : Operand 8), x - y⟩]
    flags := some (.ofStatusFlags (subSpec x y).2) }

@[simp] theorem subM8Imm8Effect_components (p : BitVec 64) (len : Nat) (am : AddrMode)
    (imm : BitVec 8) (s : X86.State τ) : (subM8Imm8Effect p len am imm s).components =
      [.mem (am.addr s (p + BitVec.ofNat 64 len)) 1, .flags, .rip] := by
  simp [subM8Imm8Effect, Effect.components]

def subM8Imm8SegEffect (p : BitVec 64) (len : Nat) (base : BitVec 64) (am : AddrMode)
    (imm : BitVec 8) (s : X86.State τ) : Effect :=
  let a := base + am.addr s (p + BitVec.ofNat 64 len)
  let x := (Operand.mem a : Operand 8).read s
  let y := imm
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.mem a : Operand 8), x - y⟩]
    flags := some (.ofStatusFlags (subSpec x y).2) }

@[simp] theorem subM8Imm8SegEffect_components (p : BitVec 64) (len : Nat) (base : BitVec 64) (am : AddrMode)
    (imm : BitVec 8) (s : X86.State τ) : (subM8Imm8SegEffect p len base am imm s).components =
      [.mem (base + am.addr s (p + BitVec.ofNat 64 len)) 1, .flags, .rip] := by
  simp [subM8Imm8SegEffect, Effect.components]

def subM8Imm8A32Effect (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (s : X86.State τ) :
    Effect :=
  let a := am.addr32 s (p + BitVec.ofNat 64 len)
  let x := (Operand.mem a : Operand 8).read s
  let y := imm
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.mem a : Operand 8), x - y⟩]
    flags := some (.ofStatusFlags (subSpec x y).2) }

@[simp] theorem subM8Imm8A32Effect_components (p : BitVec 64) (len : Nat) (am : AddrMode)
    (imm : BitVec 8) (s : X86.State τ) : (subM8Imm8A32Effect p len am imm s).components =
      [.mem (am.addr32 s (p + BitVec.ofNat 64 len)) 1, .flags, .rip] := by
  simp [subM8Imm8A32Effect, Effect.components]

theorem sub_m8_imm8_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) 
    (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : UInt8) :
    StepEffect (σ := σ)
      (DataRmwPre p (fun s => am.addr s (p + BitVec.ofNat 64 (3 + am.tail.length))) 1)
      (codeRange p (0x80 :: am.modrm 5 :: (am.tail ++ [imm])))
      (subM8Imm8Effect p (3 + am.tail.length) am imm.toBitVec) := by
  rintro s h hcode ⟨hp, hw, hrmw⟩
  subst hp
  have hlow : s.RIP.toNat + (3 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append] at this
    omega
  have hstep := sub_m8_imm8_step s h [] (by simp) (by simp)
    (by rfl) (by rfl)
    (by rfl) am hv
    (by exact (AddrContext.legacy _ am hx hb).toSeg) imm
    hcode.bytesAt hlow (by exact hw) (by exact hrmw)
  simp only [BitVec.signExtend_eq] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw_data h _ _ _ _ _ hw.low hw.safe,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw_of_accessible (n := 8) s _ (by decide) (by decide)
      _ _ _ _ hw.mem hw.low
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem sub_m8_imm8_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) 
    (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : UInt8) :
    StepExact (σ := σ)
      (DataRmwPre p (fun s => am.addr s (p + BitVec.ofNat 64 (3 + am.tail.length))) 1)
      (codeRange p (0x80 :: am.modrm 5 :: (am.tail ++ [imm])))
      (subM8Imm8Effect p (3 + am.tail.length) am imm.toBitVec) :=
  StepExact.of_step fun s h hcode hpre => by
    revert hpre
    rintro ⟨hp, hw, hrmw⟩
    subst hp
    have hlow : s.RIP.toNat + (3 + am.tail.length) ≤ memoryLimit σ := by
      have := am.tail_length_le
      have := hcode.below (by simp) (by simp; omega)
      simp only [List.length_cons, List.length_append] at this
      omega
    have hstep := sub_m8_imm8_step s h [] (by simp) (by simp)
      (by rfl) (by rfl)
      (by rfl) am hv
      (by exact (AddrContext.legacy _ am hx hb).toSeg) imm
      hcode.bytesAt hlow (by exact hw) (by exact hrmw)
    simp only [BitVec.signExtend_eq] at hstep
    exact ⟨_, hstep, rfl⟩

theorem sub_m8_imm8_effect_step [Bindings] (p : BitVec 64) 
    (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : UInt8) :
    StepEffect (RmwPre p am 1 (3 + am.tail.length))
      (codeRange p (0x80 :: am.modrm 5 :: (am.tail ++ [imm])))
      (subM8Imm8Effect p (3 + am.tail.length) am imm.toBitVec) :=
  (sub_m8_imm8_effect_step_data p am hv hx hb imm).mono_pre fun _ h => RmwPre.data h

theorem sub_m8_imm8_triple_of_bytes [Bindings] (p : BitVec 64) 
    (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : UInt8) :
    Triple (RmwPre p am 1 (3 + am.tail.length))
      (codeRange p (0x80 :: am.modrm 5 :: (am.tail ++ [imm])))
      (Effect.post (subM8Imm8Effect p (3 + am.tail.length) am imm.toBitVec)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [subM8Imm8Effect_components]; exact mem_components_rmw _ _) hpre.code (by simp; omega))
    (sub_m8_imm8_effect_step p am hv hx hb imm)

theorem sub_m8_imm8_rex_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : UInt8) :
    StepEffect (σ := σ)
      (DataRmwPre p (fun s => am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length))) 1)
      (codeRange p (rex :: 0x80 :: am.modrm 5 :: (am.tail ++ [imm])))
      (subM8Imm8Effect p (4 + am.tail.length) am imm.toBitVec) := by
  rintro s h hcode ⟨hp, hw, hrmw⟩
  subst hp
  have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append] at this
    omega
  have hstep := sub_m8_imm8_step s h [rex] (by simpa using hr.scanPrefix) (by simp)
    (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl)
    (by rw [scanContext_rex _ _ hr]; rfl) am hv
    (by rw [scanContext_rex _ _ hr]; exact (AddrContext.rex _ _ am hx hb).toSeg) imm
    hcode.bytesAt hlow (by rw [scanContext_rex _ _ hr]; exact hw) (by rw [scanContext_rex _ _ hr]; exact hrmw)
  simp only [scanContext_rex _ _ hr, BitVec.signExtend_eq] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw_data h _ _ _ _ _ hw.low hw.safe,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw_of_accessible (n := 8) s _ (by decide) (by decide)
      _ _ _ _ hw.mem hw.low
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem sub_m8_imm8_rex_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : UInt8) :
    StepExact (σ := σ)
      (DataRmwPre p (fun s => am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length))) 1)
      (codeRange p (rex :: 0x80 :: am.modrm 5 :: (am.tail ++ [imm])))
      (subM8Imm8Effect p (4 + am.tail.length) am imm.toBitVec) :=
  StepExact.of_step fun s h hcode hpre => by
    revert hpre
    rintro ⟨hp, hw, hrmw⟩
    subst hp
    have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ memoryLimit σ := by
      have := am.tail_length_le
      have := hcode.below (by simp) (by simp; omega)
      simp only [List.length_cons, List.length_append] at this
      omega
    have hstep := sub_m8_imm8_step s h [rex] (by simpa using hr.scanPrefix) (by simp)
      (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl)
      (by rw [scanContext_rex _ _ hr]; rfl) am hv
      (by rw [scanContext_rex _ _ hr]; exact (AddrContext.rex _ _ am hx hb).toSeg) imm
      hcode.bytesAt hlow (by rw [scanContext_rex _ _ hr]; exact hw) (by rw [scanContext_rex _ _ hr]; exact hrmw)
    simp only [scanContext_rex _ _ hr, BitVec.signExtend_eq] at hstep
    exact ⟨_, hstep, rfl⟩

theorem sub_m8_imm8_rex_effect_step [Bindings] (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : UInt8) :
    StepEffect (RmwPre p am 1 (4 + am.tail.length))
      (codeRange p (rex :: 0x80 :: am.modrm 5 :: (am.tail ++ [imm])))
      (subM8Imm8Effect p (4 + am.tail.length) am imm.toBitVec) :=
  (sub_m8_imm8_rex_effect_step_data p rex hr am hv hx hb imm).mono_pre fun _ h => RmwPre.data h

theorem sub_m8_imm8_rex_triple_of_bytes [Bindings] (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : UInt8) :
    Triple (RmwPre p am 1 (4 + am.tail.length))
      (codeRange p (rex :: 0x80 :: am.modrm 5 :: (am.tail ++ [imm])))
      (Effect.post (subM8Imm8Effect p (4 + am.tail.length) am imm.toBitVec)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [subM8Imm8Effect_components]; exact mem_components_rmw _ _) hpre.code (by simp; omega))
    (sub_m8_imm8_rex_effect_step p rex hr am hv hx hb imm)
theorem sub_m8_imm8_seg_effect_step [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) 
    (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : UInt8) :
    StepEffect (SegRmwPre p r base am 1 (4 + am.tail.length))
      (codeRange p (r.prefixByte :: 0x80 :: am.modrm 5 :: (am.tail ++ [imm])))
      (subM8Imm8SegEffect p (4 + am.tail.length) base am imm.toBitVec) := by
  intro s h hcode hpre
  obtain ⟨hp, hseg, hbase, hread, htables⟩ := segRmw_facts hpre
  subst hp hbase
  have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [r.prefixByte] =
      withSeg (scanContext s.DS (PrefixSegments.ofState s) []) (r.select (PrefixSegments.ofState s)) := by
    rw [scanContext_seg_cons _ _ r []
      noSegPrefix_nil]
  have hstep := sub_m8_imm8_step s h [r.prefixByte] (scanPrefix_seg_cons r (by simp)) (by simp)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) am hv
    (by rw [hsc]; exact (AddrContext.legacy _ am hx hb).withSeg hseg) imm
    hcode.bytesAt hlow (by rw [hsc, segAddr_withSeg]; exact ⟨hread.low, hread.mem, htables⟩) (by rw [hsc, segAddr_withSeg]; exact hread.mem)
  simp only [hsc, segAddr_withSeg, BitVec.signExtend_eq] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw h _ _ _ _ _ hread.low htables,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw (n := 8) s _ (by decide) (by decide) _ _ _ _
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem sub_m8_imm8_seg_triple_of_bytes [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) 
    (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : UInt8) :
    Triple (SegRmwPre p r base am 1 (4 + am.tail.length))
      (codeRange p (r.prefixByte :: 0x80 :: am.modrm 5 :: (am.tail ++ [imm])))
      (Effect.post (subM8Imm8SegEffect p (4 + am.tail.length) base am imm.toBitVec)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [subM8Imm8SegEffect_components]; exact mem_components_rmw _ _) hpre.store.code (by simp; omega))
    (sub_m8_imm8_seg_effect_step p r base am hv hx hb imm)
theorem sub_m8_imm8_rex_seg_effect_step [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : UInt8) :
    StepEffect (SegRmwPre p r base am 1 (5 + am.tail.length))
      (codeRange p (r.prefixByte :: rex :: 0x80 :: am.modrm 5 :: (am.tail ++ [imm])))
      (subM8Imm8SegEffect p (5 + am.tail.length) base am imm.toBitVec) := by
  intro s h hcode hpre
  obtain ⟨hp, hseg, hbase, hread, htables⟩ := segRmw_facts hpre
  subst hp hbase
  have hlow : s.RIP.toNat + (5 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [r.prefixByte, rex] =
      withSeg (rexContext s.DS rex.toBitVec) (r.select (PrefixSegments.ofState s)) := by
    rw [scanContext_seg_cons _ _ r [rex]
      (noSegPrefix_cons hr.noSegPrefix noSegPrefix_nil), scanContext_rex _ _ hr]
  have hstep := sub_m8_imm8_step s h [r.prefixByte, rex] (scanPrefix_seg_cons r (by simpa using hr.scanPrefix)) (by simp)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) am hv
    (by rw [hsc]; exact (AddrContext.rex _ _ am hx hb).withSeg hseg) imm
    hcode.bytesAt hlow (by rw [hsc, segAddr_withSeg]; exact ⟨hread.low, hread.mem, htables⟩) (by rw [hsc, segAddr_withSeg]; exact hread.mem)
  simp only [hsc, segAddr_withSeg, BitVec.signExtend_eq] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw h _ _ _ _ _ hread.low htables,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw (n := 8) s _ (by decide) (by decide) _ _ _ _
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem sub_m8_imm8_rex_seg_triple_of_bytes [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : UInt8) :
    Triple (SegRmwPre p r base am 1 (5 + am.tail.length))
      (codeRange p (r.prefixByte :: rex :: 0x80 :: am.modrm 5 :: (am.tail ++ [imm])))
      (Effect.post (subM8Imm8SegEffect p (5 + am.tail.length) base am imm.toBitVec)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [subM8Imm8SegEffect_components]; exact mem_components_rmw _ _) hpre.store.code (by simp; omega))
    (sub_m8_imm8_rex_seg_effect_step p r base rex hr am hv hx hb imm)
theorem sub_m8_imm8_a32_effect_step [Bindings] (p : BitVec 64) 
    (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : UInt8) :
    StepEffect (Rmw32Pre p am 1 (4 + am.tail.length))
      (codeRange p (0x67 :: 0x80 :: am.modrm 5 :: (am.tail ++ [imm])))
      (subM8Imm8A32Effect p (4 + am.tail.length) am imm.toBitVec) := by
  intro s h hcode hpre
  obtain ⟨hread, htables⟩ := rmw32_facts hpre
  obtain ⟨hp, -⟩ := hpre
  subst hp
  have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [0x67] =
      withAsz (scanContext s.DS (PrefixSegments.ofState s) []) := by
    rw [scanContext_asz_cons]
  have hstep := sub_m8_imm8_a32_step s h [0x67] (scanPrefix_asz_cons (by simp)) (by simp)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) am hv
    (by rw [hsc]; exact (AddrContext.legacy _ am hx hb).toSeg.withAsz) imm
    hcode.bytesAt hlow (by rw [hsc]; exact ⟨hread.low, hread.mem, htables⟩) (by rw [hsc]; exact hread.mem)
  simp only [hsc, BitVec.signExtend_eq] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw h _ _ _ _ _ hread.low htables,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw (n := 8) s _ (by decide) (by decide) _ _ _ _
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem sub_m8_imm8_a32_triple_of_bytes [Bindings] (p : BitVec 64) 
    (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : UInt8) :
    Triple (Rmw32Pre p am 1 (4 + am.tail.length))
      (codeRange p (0x67 :: 0x80 :: am.modrm 5 :: (am.tail ++ [imm])))
      (Effect.post (subM8Imm8A32Effect p (4 + am.tail.length) am imm.toBitVec)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [subM8Imm8A32Effect_components]; exact mem_components_rmw _ _) hpre.code (by simp; omega))
    (sub_m8_imm8_a32_effect_step p am hv hx hb imm)
theorem sub_m8_imm8_rex_a32_effect_step [Bindings] (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : UInt8) :
    StepEffect (Rmw32Pre p am 1 (5 + am.tail.length))
      (codeRange p (0x67 :: rex :: 0x80 :: am.modrm 5 :: (am.tail ++ [imm])))
      (subM8Imm8A32Effect p (5 + am.tail.length) am imm.toBitVec) := by
  intro s h hcode hpre
  obtain ⟨hread, htables⟩ := rmw32_facts hpre
  obtain ⟨hp, -⟩ := hpre
  subst hp
  have hlow : s.RIP.toNat + (5 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [0x67, rex] =
      withAsz (rexContext s.DS rex.toBitVec) := by
    rw [scanContext_asz_cons, scanContext_rex _ _ hr]
  have hstep := sub_m8_imm8_a32_step s h [0x67, rex] (scanPrefix_asz_cons (by simpa using hr.scanPrefix)) (by simp)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) am hv
    (by rw [hsc]; exact (AddrContext.rex _ _ am hx hb).toSeg.withAsz) imm
    hcode.bytesAt hlow (by rw [hsc]; exact ⟨hread.low, hread.mem, htables⟩) (by rw [hsc]; exact hread.mem)
  simp only [hsc, BitVec.signExtend_eq] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw h _ _ _ _ _ hread.low htables,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw (n := 8) s _ (by decide) (by decide) _ _ _ _
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem sub_m8_imm8_rex_a32_triple_of_bytes [Bindings] (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : UInt8) :
    Triple (Rmw32Pre p am 1 (5 + am.tail.length))
      (codeRange p (0x67 :: rex :: 0x80 :: am.modrm 5 :: (am.tail ++ [imm])))
      (Effect.post (subM8Imm8A32Effect p (5 + am.tail.length) am imm.toBitVec)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [subM8Imm8A32Effect_components]; exact mem_components_rmw _ _) hpre.code (by simp; omega))
    (sub_m8_imm8_rex_a32_effect_step p rex hr am hv hx hb imm)

theorem sub_m8_imm8_triple [Bindings] (p : BitVec 64) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 8) :
    Triple (RmwPre p am 1 (3 + am.tail.length))
      (codeRange p (encodeSubM8Imm8 am imm))
      (Effect.post (subM8Imm8Effect p (3 + am.tail.length) am imm)) :=
  sub_m8_imm8_triple_of_bytes p am hv hx hb (UInt8.ofBitVec imm)

theorem sub_m8_imm8_seg_triple [Bindings] (p : BitVec 64) (r : SegReg) (base : BitVec 64)
    (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 8) :
    Triple (SegRmwPre p r base am 1 (4 + am.tail.length))
      (codeRange p (r.prefixByte :: encodeSubM8Imm8 am imm))
      (Effect.post (subM8Imm8SegEffect p (4 + am.tail.length) base am imm)) :=
  sub_m8_imm8_seg_triple_of_bytes p r base am hv hx hb (UInt8.ofBitVec imm)

theorem sub_m8_imm8_a32_triple [Bindings] (p : BitVec 64) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 8) :
    Triple (Rmw32Pre p am 1 (4 + am.tail.length))
      (codeRange p (0x67 :: encodeSubM8Imm8 am imm))
      (Effect.post (subM8Imm8A32Effect p (4 + am.tail.length) am imm)) :=
  sub_m8_imm8_a32_triple_of_bytes p am hv hx hb (UInt8.ofBitVec imm)

attribute [x86_compose] subM8Imm8Effect
  subM8Imm8SegEffect
  subM8Imm8A32Effect

@[x86_local] theorem subM8Imm8Effect_local {p : BitVec 64} {len : Nat} {am : AddrMode}
    {imm8 : BitVec 8} :
    Effect.Local (σ := τ) (subM8Imm8Effect p len am imm8) := by
  effect_local [subM8Imm8Effect]

@[x86_local] theorem subM8Imm8SegEffect_local {p : BitVec 64} {len : Nat} {base : BitVec 64} {am : AddrMode}
    {imm8 : BitVec 8} :
    Effect.Local (σ := τ) (subM8Imm8SegEffect p len base am imm8) := by
  effect_local [subM8Imm8SegEffect]

@[x86_local] theorem subM8Imm8A32Effect_local {p : BitVec 64} {len : Nat} {am : AddrMode}
    {imm8 : BitVec 8} :
    Effect.Local (σ := τ) (subM8Imm8A32Effect p len am imm8) := by
  effect_local [subM8Imm8A32Effect]

end X86Proofs
