import X86Proofs.Instructions.Sbb.Generated.M8R8.Step
import X86Proofs.Instructions.Sbb.Generated.M8R8.Encode
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Program.Compose
import X86Proofs.Instructions.Sbb.Generated.MR.Triple

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {τ : Type} [PhysicalMemory τ] {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

def sbbM8R8NoRexEffect (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (c : Bool)
    (s : X86.State τ) : Effect :=
  let a := am.addr s (p + BitVec.ofNat 64 len)
  let x := (Operand.mem a : Operand 8).read s
  let y := (Operand.byteReg src).read s
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.mem a : Operand 8), x - (y + BitVec.ofNat 8 c.toNat)⟩]
    flags := some (.ofStatusFlags (sbbSpec c x y).2) }

@[simp] theorem sbbM8R8NoRexEffect_components (p : BitVec 64) (len : Nat) (src : BitVec 3)
    (am : AddrMode) (c : Bool) (s : X86.State τ) : (sbbM8R8NoRexEffect p len src am c s).components =
      [.mem (am.addr s (p + BitVec.ofNat 64 len)) (8 / 8), .flags, .rip] := rfl

def sbbM8R8NoRexSegEffect (p : BitVec 64) (len : Nat) (base : BitVec 64) (src : BitVec 3)
    (am : AddrMode) (c : Bool) (s : X86.State τ) : Effect :=
  let a := base + am.addr s (p + BitVec.ofNat 64 len)
  let x := (Operand.mem a : Operand 8).read s
  let y := (Operand.byteReg src).read s
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.mem a : Operand 8), x - (y + BitVec.ofNat 8 c.toNat)⟩]
    flags := some (.ofStatusFlags (sbbSpec c x y).2) }

@[simp] theorem sbbM8R8NoRexSegEffect_components (p : BitVec 64) (len : Nat) (base : BitVec 64)
    (src : BitVec 3) (am : AddrMode) (c : Bool) (s : X86.State τ) :
    (sbbM8R8NoRexSegEffect p len base src am c s).components =
      [.mem (base + am.addr s (p + BitVec.ofNat 64 len)) (8 / 8), .flags, .rip] := rfl

theorem sbb_m8_r8_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) 
    (reg : BitVec 3) (hreg : reg.toNat < 4) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (c : Bool) :
    StepEffect (σ := σ)
      (fun s => DataRmwPre p (fun s => am.addr s (p + BitVec.ofNat 64 (2 + am.tail.length))) 1 s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (0x18 :: am.modrm reg :: am.tail))
      (sbbMREffect p (2 + am.tail.length) 8
        (gprNumber 0 0 reg) am c) := by
  rintro s h hcode ⟨⟨hp, hw, hrmw⟩, hc⟩
  subst hp
  subst hc
  have hlow : s.RIP.toNat + (2 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hstep := sbb_m8_r8_step s h [] (by simp) (by simp)
    (by rfl) (by rfl)
    (by rfl) reg
    (.inr (by exact gprNumber_low4 reg hreg)) am hv
    (by exact (AddrContext.legacy _ am hx hb).toSeg)
    hcode.bytesAt hlow (by exact hw) (by exact hrmw)
  dsimp only at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw_data h _ _ _ _ _ hw.low hw.safe,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw_of_accessible (n := 8) s _ (by decide) (by decide)
      _ _ _ _ hw.mem hw.low
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem sbb_m8_r8_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) 
    (reg : BitVec 3) (hreg : reg.toNat < 4) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (c : Bool) :
    StepExact (σ := σ)
      (fun s => DataRmwPre p (fun s => am.addr s (p + BitVec.ofNat 64 (2 + am.tail.length))) 1 s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (0x18 :: am.modrm reg :: am.tail))
      (sbbMREffect p (2 + am.tail.length) 8
        (gprNumber 0 0 reg) am c) :=
  StepExact.of_step fun s h hcode hpre => by
    revert hpre
    rintro ⟨⟨hp, hw, hrmw⟩, hc⟩
    subst hp
    subst hc
    have hlow : s.RIP.toNat + (2 + am.tail.length) ≤ memoryLimit σ := by
      have := am.tail_length_le
      have := hcode.below (by simp) (by simp; omega)
      simp only [List.length_cons] at this
      omega
    have hstep := sbb_m8_r8_step s h [] (by simp) (by simp)
      (by rfl) (by rfl)
      (by rfl) reg
      (.inr (by exact gprNumber_low4 reg hreg)) am hv
      (by exact (AddrContext.legacy _ am hx hb).toSeg)
      hcode.bytesAt hlow (by exact hw) (by exact hrmw)
    dsimp only at hstep
    exact ⟨_, hstep, rfl⟩

theorem sbb_m8_r8_effect_step [Bindings] (p : BitVec 64) 
    (reg : BitVec 3) (hreg : reg.toNat < 4) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (c : Bool) :
    StepEffect (fun s => RmwPre p am 1 (2 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (0x18 :: am.modrm reg :: am.tail))
      (sbbMREffect p (2 + am.tail.length) 8
        (gprNumber 0 0 reg) am c) :=
  (sbb_m8_r8_effect_step_data p reg hreg am hv hx hb c).mono_pre fun _ h => ⟨RmwPre.data h.1, h.2⟩

theorem sbb_m8_r8_triple_of_bytes [Bindings] (p : BitVec 64) 
    (reg : BitVec 3) (hreg : reg.toNat < 4) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (c : Bool) :
    Triple (fun s => RmwPre p am 1 (2 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (0x18 :: am.modrm reg :: am.tail))
      (Effect.post (sbbMREffect p (2 + am.tail.length) 8
        (gprNumber 0 0 reg) am c)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [sbbMREffect_components]; exact mem_components_rmw _ _) hpre.1.code (by simp; omega))
    (sbb_m8_r8_effect_step p reg hreg am hv hx hb c)

theorem sbb_m8_r8_rex_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (c : Bool) :
    StepEffect (σ := σ)
      (fun s => DataRmwPre p (fun s => am.addr s (p + BitVec.ofNat 64 (3 + am.tail.length))) 1 s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (rex :: 0x18 :: am.modrm reg :: am.tail))
      (sbbMREffect p (3 + am.tail.length) 8
        (gprNumber 0 (rexR rex.toBitVec) reg) am c) := by
  rintro s h hcode ⟨⟨hp, hw, hrmw⟩, hc⟩
  subst hp
  subst hc
  have hlow : s.RIP.toNat + (3 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hstep := sbb_m8_r8_step s h [rex] (by simpa using hr.scanPrefix) (by simp)
    (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl)
    (by rw [scanContext_rex _ _ hr]; rfl) reg
    (.inl (by rw [scanContext_rex _ _ hr]; rfl)) am hv
    (by rw [scanContext_rex _ _ hr]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    hcode.bytesAt hlow (by rw [scanContext_rex _ _ hr]; exact hw) (by rw [scanContext_rex _ _ hr]; exact hrmw)
  simp only [scanContext_rex _ _ hr] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw_data h _ _ _ _ _ hw.low hw.safe,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw_of_accessible (n := 8) s _ (by decide) (by decide)
      _ _ _ _ hw.mem hw.low
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem sbb_m8_r8_rex_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (c : Bool) :
    StepExact (σ := σ)
      (fun s => DataRmwPre p (fun s => am.addr s (p + BitVec.ofNat 64 (3 + am.tail.length))) 1 s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (rex :: 0x18 :: am.modrm reg :: am.tail))
      (sbbMREffect p (3 + am.tail.length) 8
        (gprNumber 0 (rexR rex.toBitVec) reg) am c) :=
  StepExact.of_step fun s h hcode hpre => by
    revert hpre
    rintro ⟨⟨hp, hw, hrmw⟩, hc⟩
    subst hp
    subst hc
    have hlow : s.RIP.toNat + (3 + am.tail.length) ≤ memoryLimit σ := by
      have := am.tail_length_le
      have := hcode.below (by simp) (by simp; omega)
      simp only [List.length_cons] at this
      omega
    have hstep := sbb_m8_r8_step s h [rex] (by simpa using hr.scanPrefix) (by simp)
      (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl)
      (by rw [scanContext_rex _ _ hr]; rfl) reg
      (.inl (by rw [scanContext_rex _ _ hr]; rfl)) am hv
      (by rw [scanContext_rex _ _ hr]; exact (AddrContext.rex _ _ am hx hb).toSeg)
      hcode.bytesAt hlow (by rw [scanContext_rex _ _ hr]; exact hw) (by rw [scanContext_rex _ _ hr]; exact hrmw)
    simp only [scanContext_rex _ _ hr] at hstep
    exact ⟨_, hstep, rfl⟩

theorem sbb_m8_r8_rex_effect_step [Bindings] (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (c : Bool) :
    StepEffect (fun s => RmwPre p am 1 (3 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (rex :: 0x18 :: am.modrm reg :: am.tail))
      (sbbMREffect p (3 + am.tail.length) 8
        (gprNumber 0 (rexR rex.toBitVec) reg) am c) :=
  (sbb_m8_r8_rex_effect_step_data p rex hr reg am hv hx hb c).mono_pre fun _ h => ⟨RmwPre.data h.1, h.2⟩

theorem sbb_m8_r8_rex_triple_of_bytes [Bindings] (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (c : Bool) :
    Triple (fun s => RmwPre p am 1 (3 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (rex :: 0x18 :: am.modrm reg :: am.tail))
      (Effect.post (sbbMREffect p (3 + am.tail.length) 8
        (gprNumber 0 (rexR rex.toBitVec) reg) am c)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [sbbMREffect_components]; exact mem_components_rmw _ _) hpre.1.code (by simp; omega))
    (sbb_m8_r8_rex_effect_step p rex hr reg am hv hx hb c)
theorem sbb_m8_r8_seg_effect_step [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) 
    (reg : BitVec 3) (hreg : reg.toNat < 4) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (c : Bool) :
    StepEffect (fun s => SegRmwPre p r base am 1 (3 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (r.prefixByte :: 0x18 :: am.modrm reg :: am.tail))
      (sbbMRSegEffect p (3 + am.tail.length) 8 base
        (gprNumber 0 0 reg) am c) := by
  intro s h hcode ⟨hpre, hc⟩
  obtain ⟨hp, hseg, hbase, hread, htables⟩ := segRmw_facts hpre
  subst hp hbase
  subst hc
  have hlow : s.RIP.toNat + (3 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [r.prefixByte] =
      withSeg (scanContext s.DS (PrefixSegments.ofState s) []) (r.select (PrefixSegments.ofState s)) := by
    rw [scanContext_seg_cons _ _ r []
      noSegPrefix_nil]
  have hstep := sbb_m8_r8_step s h [r.prefixByte] (scanPrefix_seg_cons r (by simp)) (by simp)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg
    (.inr (by rw [hsc]; exact gprNumber_low4 reg hreg)) am hv
    (by rw [hsc]; exact (AddrContext.legacy _ am hx hb).withSeg hseg)
    hcode.bytesAt hlow (by rw [hsc, segAddr_withSeg]; exact ⟨hread.low, hread.mem, htables⟩) (by rw [hsc, segAddr_withSeg]; exact hread.mem)
  simp only [hsc, segAddr_withSeg] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw h _ _ _ _ _ hread.low htables,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw (n := 8) s _ (by decide) (by decide) _ _ _ _
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem sbb_m8_r8_seg_triple_of_bytes [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) 
    (reg : BitVec 3) (hreg : reg.toNat < 4) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (c : Bool) :
    Triple (fun s => SegRmwPre p r base am 1 (3 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (r.prefixByte :: 0x18 :: am.modrm reg :: am.tail))
      (Effect.post (sbbMRSegEffect p (3 + am.tail.length) 8 base
        (gprNumber 0 0 reg) am c)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [sbbMRSegEffect_components]; exact mem_components_rmw _ _) hpre.1.store.code (by simp; omega))
    (sbb_m8_r8_seg_effect_step p r base reg hreg am hv hx hb c)
theorem sbb_m8_r8_rex_seg_effect_step [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (c : Bool) :
    StepEffect (fun s => SegRmwPre p r base am 1 (4 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (r.prefixByte :: rex :: 0x18 :: am.modrm reg :: am.tail))
      (sbbMRSegEffect p (4 + am.tail.length) 8 base
        (gprNumber 0 (rexR rex.toBitVec) reg) am c) := by
  intro s h hcode ⟨hpre, hc⟩
  obtain ⟨hp, hseg, hbase, hread, htables⟩ := segRmw_facts hpre
  subst hp hbase
  subst hc
  have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [r.prefixByte, rex] =
      withSeg (rexContext s.DS rex.toBitVec) (r.select (PrefixSegments.ofState s)) := by
    rw [scanContext_seg_cons _ _ r [rex]
      (noSegPrefix_cons hr.noSegPrefix noSegPrefix_nil), scanContext_rex _ _ hr]
  have hstep := sbb_m8_r8_step s h [r.prefixByte, rex] (scanPrefix_seg_cons r (by simpa using hr.scanPrefix)) (by simp)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg
    (.inl (by rw [hsc]; rfl)) am hv
    (by rw [hsc]; exact (AddrContext.rex _ _ am hx hb).withSeg hseg)
    hcode.bytesAt hlow (by rw [hsc, segAddr_withSeg]; exact ⟨hread.low, hread.mem, htables⟩) (by rw [hsc, segAddr_withSeg]; exact hread.mem)
  simp only [hsc, segAddr_withSeg] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw h _ _ _ _ _ hread.low htables,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw (n := 8) s _ (by decide) (by decide) _ _ _ _
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem sbb_m8_r8_rex_seg_triple_of_bytes [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (c : Bool) :
    Triple (fun s => SegRmwPre p r base am 1 (4 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (r.prefixByte :: rex :: 0x18 :: am.modrm reg :: am.tail))
      (Effect.post (sbbMRSegEffect p (4 + am.tail.length) 8 base
        (gprNumber 0 (rexR rex.toBitVec) reg) am c)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [sbbMRSegEffect_components]; exact mem_components_rmw _ _) hpre.1.store.code (by simp; omega))
    (sbb_m8_r8_rex_seg_effect_step p r base rex hr reg am hv hx hb c)
theorem sbb_m8_r8_norex_effect_step [Bindings] (p : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (c : Bool) :
    StepEffect (fun s => RmwPre p am 1 (2 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (0x18 :: am.modrm reg :: am.tail))
      (sbbM8R8NoRexEffect p (2 + am.tail.length)
        reg am c) := by
  intro s h hcode ⟨hpre, hc⟩
  obtain ⟨hread, htables⟩ := rmw_facts hpre
  obtain ⟨hp, -⟩ := hpre
  subst hp
  subst hc
  have hlow : s.RIP.toNat + (2 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hstep := sbb_m8_r8_gpr8_step s h [] (by simp) (by simp)
    (by rfl) (by rfl)
    (by rfl) reg am hv
    (by exact (AddrContext.legacy _ am hx hb).toSeg)
    hcode.bytesAt hlow (by exact ⟨hread.low, hread.mem, htables⟩) (by exact hread.mem)
  dsimp only at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw h _ _ _ _ _ hread.low htables,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · refine (Operand.read_afterStep_rmw (n := 8) s _ (by decide) (by decide) _ _ _ _).trans ?_
    simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    rfl
  · simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem sbb_m8_r8_norex_triple_of_bytes [Bindings] (p : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (c : Bool) :
    Triple (fun s => RmwPre p am 1 (2 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (0x18 :: am.modrm reg :: am.tail))
      (Effect.post (sbbM8R8NoRexEffect p (2 + am.tail.length)
        reg am c)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [sbbM8R8NoRexEffect_components]; exact mem_components_rmw _ _) hpre.1.code (by simp; omega))
    (sbb_m8_r8_norex_effect_step p reg am hv hx hb c)
theorem sbb_m8_r8_norex_seg_effect_step [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (c : Bool) :
    StepEffect (fun s => SegRmwPre p r base am 1 (3 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (r.prefixByte :: 0x18 :: am.modrm reg :: am.tail))
      (sbbM8R8NoRexSegEffect p (3 + am.tail.length) base
        reg am c) := by
  intro s h hcode ⟨hpre, hc⟩
  obtain ⟨hp, hseg, hbase, hread, htables⟩ := segRmw_facts hpre
  subst hp hbase
  subst hc
  have hlow : s.RIP.toNat + (3 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [r.prefixByte] =
      withSeg (scanContext s.DS (PrefixSegments.ofState s) []) (r.select (PrefixSegments.ofState s)) := by
    rw [scanContext_seg_cons _ _ r []
      noSegPrefix_nil]
  have hstep := sbb_m8_r8_gpr8_step s h [r.prefixByte] (scanPrefix_seg_cons r (by simp)) (by simp)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg am hv
    (by rw [hsc]; exact (AddrContext.legacy _ am hx hb).withSeg hseg)
    hcode.bytesAt hlow (by rw [hsc, segAddr_withSeg]; exact ⟨hread.low, hread.mem, htables⟩) (by rw [hsc, segAddr_withSeg]; exact hread.mem)
  simp only [hsc, segAddr_withSeg] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw h _ _ _ _ _ hread.low htables,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · refine (Operand.read_afterStep_rmw (n := 8) s _ (by decide) (by decide) _ _ _ _).trans ?_
    simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    rfl
  · simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem sbb_m8_r8_norex_seg_triple_of_bytes [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (c : Bool) :
    Triple (fun s => SegRmwPre p r base am 1 (3 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (r.prefixByte :: 0x18 :: am.modrm reg :: am.tail))
      (Effect.post (sbbM8R8NoRexSegEffect p (3 + am.tail.length) base
        reg am c)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [sbbM8R8NoRexSegEffect_components]; exact mem_components_rmw _ _) hpre.1.store.code (by simp; omega))
    (sbb_m8_r8_norex_seg_effect_step p r base reg am hv hx hb c)

theorem sbb_m8_r8_triple [Bindings] (p : BitVec 64) (src : BitVec 4) (am : AddrMode)
    (hv : am.Valid) (c : Bool) :
    Triple (fun s => RmwPre p am 1 (encodeSbbM8R8 src am).length s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (encodeSbbM8R8 src am))
      (Effect.post (sbbMREffect p (encodeSbbM8R8 src am).length 8 (src.setWidth 5) am c)) := by
  unfold encodeSbbM8R8
  split
  · rename_i hc
    obtain ⟨hs, hx, hb⟩ := hc
    obtain ⟨hr, hl⟩ := low4_spec src hs
    have := sbb_m8_r8_triple_of_bytes p (regLow src) hl am hv hx hb c
    rw [show gprNumber 0 0 (regLow src) = src.setWidth 5 by rw [← gprNumber_reg src, hr]] at this
    simp only [List.length_cons]
    rwa [show am.tail.length + 1 + 1 = 2 + am.tail.length by omega]
  · obtain ⟨hrex, hr, hx, hb⟩ := am.rexByte_false_spec src
    have := sbb_m8_r8_rex_triple_of_bytes p _ hrex.rexPrefix (regLow src) am hv hx hb c
    rw [hr, gprNumber_reg] at this
    simp only [List.length_cons]
    rwa [show am.tail.length + 1 + 1 + 1 = 3 + am.tail.length by omega]

theorem sbb_m8_r8_seg_triple [Bindings] (p : BitVec 64) (r : SegReg) (base : BitVec 64)
    (src : BitVec 4) (am : AddrMode) (hv : am.Valid) (c : Bool) :
    Triple (fun s => SegRmwPre p r base am 1 (r.prefixByte :: encodeSbbM8R8 src am).length s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (r.prefixByte :: encodeSbbM8R8 src am))
      (Effect.post (sbbMRSegEffect p (r.prefixByte :: encodeSbbM8R8 src am).length 8 base
        (src.setWidth 5) am c)) := by
  unfold encodeSbbM8R8
  split
  · rename_i hc
    obtain ⟨hs, hx, hb⟩ := hc
    obtain ⟨hr, hl⟩ := low4_spec src hs
    have := sbb_m8_r8_seg_triple_of_bytes p r base (regLow src) hl am hv hx hb c
    rw [show gprNumber 0 0 (regLow src) = src.setWidth 5 by rw [← gprNumber_reg src, hr]] at this
    simp only [List.length_cons]
    rwa [show am.tail.length + 1 + 1 + 1 = 3 + am.tail.length by omega]
  · obtain ⟨hrex, hr, hx, hb⟩ := am.rexByte_false_spec src
    have := sbb_m8_r8_rex_seg_triple_of_bytes p r base _ hrex.rexPrefix (regLow src) am hv
      hx hb c
    rw [hr, gprNumber_reg] at this
    simp only [List.length_cons]
    rwa [show am.tail.length + 1 + 1 + 1 + 1 = 4 + am.tail.length by omega]

theorem sbb_m8_r8_norex_triple [Bindings] (p : BitVec 64) (src : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) (c : Bool) :
    Triple (fun s => RmwPre p am 1 (2 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (encodeSbbM8R8NoRex src am))
      (Effect.post (sbbM8R8NoRexEffect p (2 + am.tail.length) src am c)) :=
  sbb_m8_r8_norex_triple_of_bytes p src am hv hx hb c

theorem sbb_m8_r8_norex_seg_triple [Bindings] (p : BitVec 64) (r : SegReg) (base : BitVec 64)
    (src : BitVec 3) (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) (c : Bool) :
    Triple (fun s => SegRmwPre p r base am 1 (3 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (r.prefixByte :: encodeSbbM8R8NoRex src am))
      (Effect.post (sbbM8R8NoRexSegEffect p (3 + am.tail.length) base src am c)) :=
  sbb_m8_r8_norex_seg_triple_of_bytes p r base src am hv hx hb c

attribute [x86_compose] sbbM8R8NoRexEffect sbbM8R8NoRexSegEffect

@[x86_local] theorem sbbM8R8NoRexEffect_local {p : BitVec 64} {len : Nat} {src : BitVec 3}
    {am : AddrMode} {c : Bool} : Effect.Local (σ := τ) (sbbM8R8NoRexEffect p len src am c) := by
  effect_local [sbbM8R8NoRexEffect]

@[x86_local] theorem sbbM8R8NoRexSegEffect_local {p : BitVec 64} {len : Nat} {base : BitVec 64}
    {src : BitVec 3} {am : AddrMode} {c : Bool} :
    Effect.Local (σ := τ) (sbbM8R8NoRexSegEffect p len base src am c) := by
  effect_local [sbbM8R8NoRexSegEffect]

def sbbM8R8NoRexA32Effect (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (c : Bool)
    (s : X86.State τ) : Effect :=
  let a := am.addr32 s (p + BitVec.ofNat 64 len)
  let x := (Operand.mem a : Operand 8).read s
  let y := (Operand.byteReg src).read s
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.mem a : Operand 8), x - (y + BitVec.ofNat 8 c.toNat)⟩]
    flags := some (.ofStatusFlags (sbbSpec c x y).2) }

@[simp] theorem sbbM8R8NoRexA32Effect_components (p : BitVec 64) (len : Nat) (src : BitVec 3)
    (am : AddrMode) (c : Bool) (s : X86.State τ) : (sbbM8R8NoRexA32Effect p len src am c s).components =
      [.mem (am.addr32 s (p + BitVec.ofNat 64 len)) (8 / 8), .flags, .rip] := rfl

theorem sbb_m8_r8_a32_effect_step [Bindings] (p : BitVec 64) 
    (reg : BitVec 3) (hreg : reg.toNat < 4) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (c : Bool) :
    StepEffect (fun s => Rmw32Pre p am 1 (3 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (0x67 :: 0x18 :: am.modrm reg :: am.tail))
      (sbbMRA32Effect p (3 + am.tail.length) 8
        (gprNumber 0 0 reg) am c) := by
  intro s h hcode ⟨hpre, hc⟩
  obtain ⟨hread, htables⟩ := rmw32_facts hpre
  obtain ⟨hp, -⟩ := hpre
  subst hp
  subst hc
  have hlow : s.RIP.toNat + (3 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [0x67] =
      withAsz (scanContext s.DS (PrefixSegments.ofState s) []) := by
    rw [scanContext_asz_cons]
  have hstep := sbb_m8_r8_a32_step s h [0x67] (scanPrefix_asz_cons (by simp)) (by simp)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg
    (.inr (by rw [hsc]; exact gprNumber_low4 reg hreg)) am hv
    (by rw [hsc]; exact (AddrContext.legacy _ am hx hb).toSeg.withAsz)
    hcode.bytesAt hlow (by rw [hsc]; exact ⟨hread.low, hread.mem, htables⟩) (by rw [hsc]; exact hread.mem)
  simp only [hsc] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw h _ _ _ _ _ hread.low htables,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw (n := 8) s _ (by decide) (by decide) _ _ _ _
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem sbb_m8_r8_a32_triple_of_bytes [Bindings] (p : BitVec 64) 
    (reg : BitVec 3) (hreg : reg.toNat < 4) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (c : Bool) :
    Triple (fun s => Rmw32Pre p am 1 (3 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (0x67 :: 0x18 :: am.modrm reg :: am.tail))
      (Effect.post (sbbMRA32Effect p (3 + am.tail.length) 8
        (gprNumber 0 0 reg) am c)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [sbbMRA32Effect_components]; exact mem_components_rmw _ _) hpre.1.code (by simp; omega))
    (sbb_m8_r8_a32_effect_step p reg hreg am hv hx hb c)

theorem sbb_m8_r8_rex_a32_effect_step [Bindings] (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (c : Bool) :
    StepEffect (fun s => Rmw32Pre p am 1 (4 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (0x67 :: rex :: 0x18 :: am.modrm reg :: am.tail))
      (sbbMRA32Effect p (4 + am.tail.length) 8
        (gprNumber 0 (rexR rex.toBitVec) reg) am c) := by
  intro s h hcode ⟨hpre, hc⟩
  obtain ⟨hread, htables⟩ := rmw32_facts hpre
  obtain ⟨hp, -⟩ := hpre
  subst hp
  subst hc
  have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [0x67, rex] =
      withAsz (rexContext s.DS rex.toBitVec) := by
    rw [scanContext_asz_cons, scanContext_rex _ _ hr]
  have hstep := sbb_m8_r8_a32_step s h [0x67, rex] (scanPrefix_asz_cons (by simpa using hr.scanPrefix)) (by simp)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg
    (.inl (by rw [hsc]; rfl)) am hv
    (by rw [hsc]; exact (AddrContext.rex _ _ am hx hb).toSeg.withAsz)
    hcode.bytesAt hlow (by rw [hsc]; exact ⟨hread.low, hread.mem, htables⟩) (by rw [hsc]; exact hread.mem)
  simp only [hsc] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw h _ _ _ _ _ hread.low htables,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw (n := 8) s _ (by decide) (by decide) _ _ _ _
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem sbb_m8_r8_rex_a32_triple_of_bytes [Bindings] (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (c : Bool) :
    Triple (fun s => Rmw32Pre p am 1 (4 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (0x67 :: rex :: 0x18 :: am.modrm reg :: am.tail))
      (Effect.post (sbbMRA32Effect p (4 + am.tail.length) 8
        (gprNumber 0 (rexR rex.toBitVec) reg) am c)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [sbbMRA32Effect_components]; exact mem_components_rmw _ _) hpre.1.code (by simp; omega))
    (sbb_m8_r8_rex_a32_effect_step p rex hr reg am hv hx hb c)

theorem sbb_m8_r8_norex_a32_effect_step [Bindings] (p : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (c : Bool) :
    StepEffect (fun s => Rmw32Pre p am 1 (3 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (0x67 :: 0x18 :: am.modrm reg :: am.tail))
      (sbbM8R8NoRexA32Effect p (3 + am.tail.length)
        reg am c) := by
  intro s h hcode ⟨hpre, hc⟩
  obtain ⟨hread, htables⟩ := rmw32_facts hpre
  obtain ⟨hp, -⟩ := hpre
  subst hp
  subst hc
  have hlow : s.RIP.toNat + (3 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [0x67] =
      withAsz (scanContext s.DS (PrefixSegments.ofState s) []) := by
    rw [scanContext_asz_cons]
  have hstep := sbb_m8_r8_gpr8_a32_step s h [0x67] (scanPrefix_asz_cons (by simp)) (by simp)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg am hv
    (by rw [hsc]; exact (AddrContext.legacy _ am hx hb).toSeg.withAsz)
    hcode.bytesAt hlow (by rw [hsc]; exact ⟨hread.low, hread.mem, htables⟩) (by rw [hsc]; exact hread.mem)
  simp only [hsc] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw h _ _ _ _ _ hread.low htables,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · refine (Operand.read_afterStep_rmw (n := 8) s _ (by decide) (by decide) _ _ _ _).trans ?_
    simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    rfl
  · simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem sbb_m8_r8_norex_a32_triple_of_bytes [Bindings] (p : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (c : Bool) :
    Triple (fun s => Rmw32Pre p am 1 (3 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (0x67 :: 0x18 :: am.modrm reg :: am.tail))
      (Effect.post (sbbM8R8NoRexA32Effect p (3 + am.tail.length)
        reg am c)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [sbbM8R8NoRexA32Effect_components]; exact mem_components_rmw _ _) hpre.1.code (by simp; omega))
    (sbb_m8_r8_norex_a32_effect_step p reg am hv hx hb c)

theorem sbb_m8_r8_a32_triple [Bindings] (p : BitVec 64) (src : BitVec 4) (am : AddrMode)
    (hv : am.Valid) (c : Bool) :
    Triple (fun s => Rmw32Pre p am 1 (0x67 :: encodeSbbM8R8 src am).length s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (0x67 :: encodeSbbM8R8 src am))
      (Effect.post (sbbMRA32Effect p (0x67 :: encodeSbbM8R8 src am).length 8 (src.setWidth 5) am c)) := by
  unfold encodeSbbM8R8
  split
  · rename_i hc
    obtain ⟨hs, hx, hb⟩ := hc
    obtain ⟨hr, hl⟩ := low4_spec src hs
    have := sbb_m8_r8_a32_triple_of_bytes p (regLow src) hl am hv hx hb c
    rw [show gprNumber 0 0 (regLow src) = src.setWidth 5 by rw [← gprNumber_reg src, hr]] at this
    simp only [List.length_cons]
    rwa [show am.tail.length + 1 + 1 + 1 = 3 + am.tail.length by omega]
  · obtain ⟨hrex, hr, hx, hb⟩ := am.rexByte_false_spec src
    have := sbb_m8_r8_rex_a32_triple_of_bytes p _ hrex.rexPrefix (regLow src) am hv
      hx hb c
    rw [hr, gprNumber_reg] at this
    simp only [List.length_cons]
    rwa [show am.tail.length + 1 + 1 + 1 + 1 = 4 + am.tail.length by omega]

theorem sbb_m8_r8_norex_a32_triple [Bindings] (p : BitVec 64) (src : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) (c : Bool) :
    Triple (fun s => Rmw32Pre p am 1 (3 + am.tail.length) s ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).CF = c)
      (codeRange p (0x67 :: encodeSbbM8R8NoRex src am))
      (Effect.post (sbbM8R8NoRexA32Effect p (3 + am.tail.length) src am c)) :=
  sbb_m8_r8_norex_a32_triple_of_bytes p src am hv hx hb c

attribute [x86_compose] sbbM8R8NoRexA32Effect

@[x86_local] theorem sbbM8R8NoRexA32Effect_local {p : BitVec 64} {len : Nat} {src : BitVec 3}
    {am : AddrMode} {c : Bool} : Effect.Local (σ := τ) (sbbM8R8NoRexA32Effect p len src am c) := by
  effect_local [sbbM8R8NoRexA32Effect]

end X86Proofs
