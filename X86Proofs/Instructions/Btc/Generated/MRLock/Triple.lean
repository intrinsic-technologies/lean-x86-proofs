import X86Proofs.Instructions.Btc.Generated.MRLock.Step
import X86Proofs.Instructions.Btc.Generated.MRLock.Encode
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Program.Compose
import X86Proofs.Instructions.Btc.Generated.MR.Triple

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {τ : Type} [PhysicalMemory τ] {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem btc_lock_m64_r64_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepEffect (σ := σ) (DataLockedRmwPre p (bitStringAddr 64 am (gprNumber 0 (rexR rex.toBitVec) reg) (p + BitVec.ofNat 64 (5 + am.tail.length))) 8)
      (codeRange p (0xF0 :: rex :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (btcMREffect p (5 + am.tail.length) 64
        (gprNumber 0 (rexR rex.toBitVec) reg) am) := by
  have hr := hrex.rexPrefix
  rintro s h hcode ⟨⟨hp, hw, hrmw⟩, hlk⟩
  subst hp
  have hlow : s.RIP.toNat + (5 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hstep := btc_lock_m_r_step s h [0xF0, rex] (scanPrefix_lock_cons (by simpa using hr.scanPrefix))
    (by simp) 64 (.inl rfl)
    (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact hrex.operand_size s.DS)
    (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; rfl) (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; rfl)
    (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; rfl) reg am hv
    (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact ((AddrContext.rex _ _ am hx hb).withLock).toSeg)
    hcode.bytesAt hlow (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact hw) (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact hrmw)
    (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact hlk)
  simp only [scanContext_lock_cons, scanContext_rex _ _ hr] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw_data h _ _ _ _ _ hw.low hw.safe,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw_of_accessible (n := 64) s _ (by decide) (by decide)
      _ _ _ _ hw.mem hw.low
  · exact btFlags_allows _ _ _ _

theorem btc_lock_m64_r64_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepExact (σ := σ) (DataLockedRmwPre p (bitStringAddr 64 am (gprNumber 0 (rexR rex.toBitVec) reg) (p + BitVec.ofNat 64 (5 + am.tail.length))) 8)
      (codeRange p (0xF0 :: rex :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (btcMREffect p (5 + am.tail.length) 64
        (gprNumber 0 (rexR rex.toBitVec) reg) am) :=
  StepExact.of_step fun s h hcode hpre => by
    revert hpre
    have hr := hrex.rexPrefix
    rintro ⟨⟨hp, hw, hrmw⟩, hlk⟩
    subst hp
    have hlow : s.RIP.toNat + (5 + am.tail.length) ≤ memoryLimit σ := by
      have := am.tail_length_le
      have := hcode.below (by simp) (by simp; omega)
      simp only [List.length_cons] at this
      omega
    have hstep := btc_lock_m_r_step s h [0xF0, rex] (scanPrefix_lock_cons (by simpa using hr.scanPrefix))
      (by simp) 64 (.inl rfl)
      (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact hrex.operand_size s.DS)
      (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; rfl) (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; rfl)
      (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; rfl) reg am hv
      (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact ((AddrContext.rex _ _ am hx hb).withLock).toSeg)
      hcode.bytesAt hlow (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact hw) (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact hrmw)
      (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact hlk)
    simp only [scanContext_lock_cons, scanContext_rex _ _ hr] at hstep
    exact ⟨_, hstep, rfl⟩

theorem btc_lock_m64_r64_effect_step [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepEffect (LockedBitRmwPre p am 64 (gprNumber 0 (rexR rex.toBitVec) reg) (5 + am.tail.length))
      (codeRange p (0xF0 :: rex :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (btcMREffect p (5 + am.tail.length) 64
        (gprNumber 0 (rexR rex.toBitVec) reg) am) :=
  (btc_lock_m64_r64_effect_step_data p rex hrex reg am hv hx hb).mono_pre fun _ h => ⟨⟨h.rmw.rip, h.rmw.write.writable, h.rmw.write.mem⟩, h.lock⟩

theorem btc_lock_m64_r64_triple_of_bytes [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Triple (LockedBitRmwPre p am 64 (gprNumber 0 (rexR rex.toBitVec) reg) (5 + am.tail.length))
      (codeRange p (0xF0 :: rex :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (Effect.post (btcMREffect p (5 + am.tail.length) 64
        (gprNumber 0 (rexR rex.toBitVec) reg) am)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [btcMREffect_components]; exact mem_components_rmw _ _)
    hpre.rmw.code (by simp; omega))
    (btc_lock_m64_r64_effect_step p rex hrex reg am hv hx hb)

theorem btc_lock_m32_r32_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) :
    StepEffect (σ := σ) (DataLockedRmwPre p (bitStringAddr 32 am (gprNumber 0 0 reg) (p + BitVec.ofNat 64 (4 + am.tail.length))) 4)
      (codeRange p (0xF0 :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (btcMREffect p (4 + am.tail.length) 32
        (gprNumber 0 0 reg) am) := by
  rintro s h hcode ⟨⟨hp, hw, hrmw⟩, hlk⟩
  subst hp
  have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hstep := btc_lock_m_r_step s h [0xF0] (scanPrefix_lock_cons (by simp))
    (by simp) 32 (.inr rfl)
    (by rw [scanContext_lock_cons]; exact rfl)
    (by rw [scanContext_lock_cons]; rfl) (by rw [scanContext_lock_cons]; rfl)
    (by rw [scanContext_lock_cons]; rfl) reg am hv
    (by rw [scanContext_lock_cons]; exact ((AddrContext.legacy _ am hx hb).withLock).toSeg)
    hcode.bytesAt hlow (by rw [scanContext_lock_cons]; exact hw) (by rw [scanContext_lock_cons]; exact hrmw)
    (by rw [scanContext_lock_cons]; exact hlk)
  simp only [scanContext_lock_cons] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw_data h _ _ _ _ _ hw.low hw.safe,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw_of_accessible (n := 32) s _ (by decide) (by decide)
      _ _ _ _ hw.mem hw.low
  · exact btFlags_allows _ _ _ _

theorem btc_lock_m32_r32_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) :
    StepExact (σ := σ) (DataLockedRmwPre p (bitStringAddr 32 am (gprNumber 0 0 reg) (p + BitVec.ofNat 64 (4 + am.tail.length))) 4)
      (codeRange p (0xF0 :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (btcMREffect p (4 + am.tail.length) 32
        (gprNumber 0 0 reg) am) :=
  StepExact.of_step fun s h hcode hpre => by
    revert hpre
    rintro ⟨⟨hp, hw, hrmw⟩, hlk⟩
    subst hp
    have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ memoryLimit σ := by
      have := am.tail_length_le
      have := hcode.below (by simp) (by simp; omega)
      simp only [List.length_cons] at this
      omega
    have hstep := btc_lock_m_r_step s h [0xF0] (scanPrefix_lock_cons (by simp))
      (by simp) 32 (.inr rfl)
      (by rw [scanContext_lock_cons]; exact rfl)
      (by rw [scanContext_lock_cons]; rfl) (by rw [scanContext_lock_cons]; rfl)
      (by rw [scanContext_lock_cons]; rfl) reg am hv
      (by rw [scanContext_lock_cons]; exact ((AddrContext.legacy _ am hx hb).withLock).toSeg)
      hcode.bytesAt hlow (by rw [scanContext_lock_cons]; exact hw) (by rw [scanContext_lock_cons]; exact hrmw)
      (by rw [scanContext_lock_cons]; exact hlk)
    simp only [scanContext_lock_cons] at hstep
    exact ⟨_, hstep, rfl⟩

theorem btc_lock_m32_r32_effect_step [Bindings] (p : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) :
    StepEffect (LockedBitRmwPre p am 32 (gprNumber 0 0 reg) (4 + am.tail.length))
      (codeRange p (0xF0 :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (btcMREffect p (4 + am.tail.length) 32
        (gprNumber 0 0 reg) am) :=
  (btc_lock_m32_r32_effect_step_data p reg am hv hx hb).mono_pre fun _ h => ⟨⟨h.rmw.rip, h.rmw.write.writable, h.rmw.write.mem⟩, h.lock⟩

theorem btc_lock_m32_r32_triple_of_bytes [Bindings] (p : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) :
    Triple (LockedBitRmwPre p am 32 (gprNumber 0 0 reg) (4 + am.tail.length))
      (codeRange p (0xF0 :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (Effect.post (btcMREffect p (4 + am.tail.length) 32
        (gprNumber 0 0 reg) am)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [btcMREffect_components]; exact mem_components_rmw _ _)
    hpre.rmw.code (by simp; omega))
    (btc_lock_m32_r32_effect_step p reg am hv hx hb)

theorem btc_lock_m32_r32_rex_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepEffect (σ := σ) (DataLockedRmwPre p (bitStringAddr 32 am (gprNumber 0 (rexR rex.toBitVec) reg) (p + BitVec.ofNat 64 (5 + am.tail.length))) 4)
      (codeRange p (0xF0 :: rex :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (btcMREffect p (5 + am.tail.length) 32
        (gprNumber 0 (rexR rex.toBitVec) reg) am) := by
  have hr := hrex.rexPrefix
  rintro s h hcode ⟨⟨hp, hw, hrmw⟩, hlk⟩
  subst hp
  have hlow : s.RIP.toNat + (5 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hstep := btc_lock_m_r_step s h [0xF0, rex] (scanPrefix_lock_cons (by simpa using hr.scanPrefix))
    (by simp) 32 (.inr rfl)
    (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact hrex.operand_size s.DS)
    (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; rfl) (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; rfl)
    (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; rfl) reg am hv
    (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact ((AddrContext.rex _ _ am hx hb).withLock).toSeg)
    hcode.bytesAt hlow (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact hw) (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact hrmw)
    (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact hlk)
  simp only [scanContext_lock_cons, scanContext_rex _ _ hr] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw_data h _ _ _ _ _ hw.low hw.safe,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw_of_accessible (n := 32) s _ (by decide) (by decide)
      _ _ _ _ hw.mem hw.low
  · exact btFlags_allows _ _ _ _

theorem btc_lock_m32_r32_rex_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepExact (σ := σ) (DataLockedRmwPre p (bitStringAddr 32 am (gprNumber 0 (rexR rex.toBitVec) reg) (p + BitVec.ofNat 64 (5 + am.tail.length))) 4)
      (codeRange p (0xF0 :: rex :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (btcMREffect p (5 + am.tail.length) 32
        (gprNumber 0 (rexR rex.toBitVec) reg) am) :=
  StepExact.of_step fun s h hcode hpre => by
    revert hpre
    have hr := hrex.rexPrefix
    rintro ⟨⟨hp, hw, hrmw⟩, hlk⟩
    subst hp
    have hlow : s.RIP.toNat + (5 + am.tail.length) ≤ memoryLimit σ := by
      have := am.tail_length_le
      have := hcode.below (by simp) (by simp; omega)
      simp only [List.length_cons] at this
      omega
    have hstep := btc_lock_m_r_step s h [0xF0, rex] (scanPrefix_lock_cons (by simpa using hr.scanPrefix))
      (by simp) 32 (.inr rfl)
      (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact hrex.operand_size s.DS)
      (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; rfl) (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; rfl)
      (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; rfl) reg am hv
      (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact ((AddrContext.rex _ _ am hx hb).withLock).toSeg)
      hcode.bytesAt hlow (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact hw) (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact hrmw)
      (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact hlk)
    simp only [scanContext_lock_cons, scanContext_rex _ _ hr] at hstep
    exact ⟨_, hstep, rfl⟩

theorem btc_lock_m32_r32_rex_effect_step [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepEffect (LockedBitRmwPre p am 32 (gprNumber 0 (rexR rex.toBitVec) reg) (5 + am.tail.length))
      (codeRange p (0xF0 :: rex :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (btcMREffect p (5 + am.tail.length) 32
        (gprNumber 0 (rexR rex.toBitVec) reg) am) :=
  (btc_lock_m32_r32_rex_effect_step_data p rex hrex reg am hv hx hb).mono_pre fun _ h => ⟨⟨h.rmw.rip, h.rmw.write.writable, h.rmw.write.mem⟩, h.lock⟩

theorem btc_lock_m32_r32_rex_triple_of_bytes [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Triple (LockedBitRmwPre p am 32 (gprNumber 0 (rexR rex.toBitVec) reg) (5 + am.tail.length))
      (codeRange p (0xF0 :: rex :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (Effect.post (btcMREffect p (5 + am.tail.length) 32
        (gprNumber 0 (rexR rex.toBitVec) reg) am)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [btcMREffect_components]; exact mem_components_rmw _ _)
    hpre.rmw.code (by simp; omega))
    (btc_lock_m32_r32_rex_effect_step p rex hrex reg am hv hx hb)

theorem btc_lock_m16_r16_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) :
    StepEffect (σ := σ) (DataLockedRmwPre p (bitStringAddr 16 am (gprNumber 0 0 reg) (p + BitVec.ofNat 64 (5 + am.tail.length))) 2)
      (codeRange p (0xF0 :: 0x66 :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (btcMREffect p (5 + am.tail.length) 16
        (gprNumber 0 0 reg) am) := by
  rintro s h hcode ⟨⟨hp, hw, hrmw⟩, hlk⟩
  subst hp
  have hlow : s.RIP.toNat + (5 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hstep := btc_lock_m16_r16_step s h [0xF0, 0x66] (scanPrefix_lock_cons (by simpa using scanPrefix_66))
    (by simp)
    (by rw [scanContext_lock_cons]; exact rfl)
    (by rw [scanContext_lock_cons]; rfl) (by rw [scanContext_lock_cons]; rfl)
    (by rw [scanContext_lock_cons]; rfl) reg am hv
    (by rw [scanContext_lock_cons]; exact ((AddrContext.osz _ am hx hb).withLock).toSeg)
    hcode.bytesAt hlow (by rw [scanContext_lock_cons]; exact hw) (by rw [scanContext_lock_cons]; exact hrmw)
    (by rw [scanContext_lock_cons]; exact hlk)
  simp only [scanContext_lock_cons] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw_data h _ _ _ _ _ hw.low hw.safe,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw_of_accessible (n := 16) s _ (by decide) (by decide)
      _ _ _ _ hw.mem hw.low
  · exact btFlags_allows _ _ _ _

theorem btc_lock_m16_r16_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) :
    StepExact (σ := σ) (DataLockedRmwPre p (bitStringAddr 16 am (gprNumber 0 0 reg) (p + BitVec.ofNat 64 (5 + am.tail.length))) 2)
      (codeRange p (0xF0 :: 0x66 :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (btcMREffect p (5 + am.tail.length) 16
        (gprNumber 0 0 reg) am) :=
  StepExact.of_step fun s h hcode hpre => by
    revert hpre
    rintro ⟨⟨hp, hw, hrmw⟩, hlk⟩
    subst hp
    have hlow : s.RIP.toNat + (5 + am.tail.length) ≤ memoryLimit σ := by
      have := am.tail_length_le
      have := hcode.below (by simp) (by simp; omega)
      simp only [List.length_cons] at this
      omega
    have hstep := btc_lock_m16_r16_step s h [0xF0, 0x66] (scanPrefix_lock_cons (by simpa using scanPrefix_66))
      (by simp)
      (by rw [scanContext_lock_cons]; exact rfl)
      (by rw [scanContext_lock_cons]; rfl) (by rw [scanContext_lock_cons]; rfl)
      (by rw [scanContext_lock_cons]; rfl) reg am hv
      (by rw [scanContext_lock_cons]; exact ((AddrContext.osz _ am hx hb).withLock).toSeg)
      hcode.bytesAt hlow (by rw [scanContext_lock_cons]; exact hw) (by rw [scanContext_lock_cons]; exact hrmw)
      (by rw [scanContext_lock_cons]; exact hlk)
    simp only [scanContext_lock_cons] at hstep
    exact ⟨_, hstep, rfl⟩

theorem btc_lock_m16_r16_effect_step [Bindings] (p : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) :
    StepEffect (LockedBitRmwPre p am 16 (gprNumber 0 0 reg) (5 + am.tail.length))
      (codeRange p (0xF0 :: 0x66 :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (btcMREffect p (5 + am.tail.length) 16
        (gprNumber 0 0 reg) am) :=
  (btc_lock_m16_r16_effect_step_data p reg am hv hx hb).mono_pre fun _ h => ⟨⟨h.rmw.rip, h.rmw.write.writable, h.rmw.write.mem⟩, h.lock⟩

theorem btc_lock_m16_r16_triple_of_bytes [Bindings] (p : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) :
    Triple (LockedBitRmwPre p am 16 (gprNumber 0 0 reg) (5 + am.tail.length))
      (codeRange p (0xF0 :: 0x66 :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (Effect.post (btcMREffect p (5 + am.tail.length) 16
        (gprNumber 0 0 reg) am)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [btcMREffect_components]; exact mem_components_rmw _ _)
    hpre.rmw.code (by simp; omega))
    (btc_lock_m16_r16_effect_step p reg am hv hx hb)

theorem btc_lock_m16_r16_rex_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepEffect (σ := σ) (DataLockedRmwPre p (bitStringAddr 16 am (gprNumber 0 (rexR rex.toBitVec) reg) (p + BitVec.ofNat 64 (6 + am.tail.length))) 2)
      (codeRange p (0xF0 :: 0x66 :: rex :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (btcMREffect p (6 + am.tail.length) 16
        (gprNumber 0 (rexR rex.toBitVec) reg) am) := by
  have hr := hrex.rexPrefix
  rintro s h hcode ⟨⟨hp, hw, hrmw⟩, hlk⟩
  subst hp
  have hlow : s.RIP.toNat + (6 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hstep := btc_lock_m16_r16_step s h [0xF0, 0x66, rex] (scanPrefix_lock_cons (by simp [scanPrefix_66, hr.scanPrefix]))
    (by simp)
    (by rw [scanContext_lock_cons, scanContext_66_rex _ _ hr]; exact hrex.operand_size_osz s.DS)
    (by rw [scanContext_lock_cons, scanContext_66_rex _ _ hr]; rfl) (by rw [scanContext_lock_cons, scanContext_66_rex _ _ hr]; rfl)
    (by rw [scanContext_lock_cons, scanContext_66_rex _ _ hr]; rfl) reg am hv
    (by rw [scanContext_lock_cons, scanContext_66_rex _ _ hr]; exact ((AddrContext.oszRex _ _ am hx hb).withLock).toSeg)
    hcode.bytesAt hlow (by rw [scanContext_lock_cons, scanContext_66_rex _ _ hr]; exact hw) (by rw [scanContext_lock_cons, scanContext_66_rex _ _ hr]; exact hrmw)
    (by rw [scanContext_lock_cons, scanContext_66_rex _ _ hr]; exact hlk)
  simp only [scanContext_lock_cons, scanContext_66_rex _ _ hr] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw_data h _ _ _ _ _ hw.low hw.safe,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw_of_accessible (n := 16) s _ (by decide) (by decide)
      _ _ _ _ hw.mem hw.low
  · exact btFlags_allows _ _ _ _

theorem btc_lock_m16_r16_rex_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepExact (σ := σ) (DataLockedRmwPre p (bitStringAddr 16 am (gprNumber 0 (rexR rex.toBitVec) reg) (p + BitVec.ofNat 64 (6 + am.tail.length))) 2)
      (codeRange p (0xF0 :: 0x66 :: rex :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (btcMREffect p (6 + am.tail.length) 16
        (gprNumber 0 (rexR rex.toBitVec) reg) am) :=
  StepExact.of_step fun s h hcode hpre => by
    revert hpre
    have hr := hrex.rexPrefix
    rintro ⟨⟨hp, hw, hrmw⟩, hlk⟩
    subst hp
    have hlow : s.RIP.toNat + (6 + am.tail.length) ≤ memoryLimit σ := by
      have := am.tail_length_le
      have := hcode.below (by simp) (by simp; omega)
      simp only [List.length_cons] at this
      omega
    have hstep := btc_lock_m16_r16_step s h [0xF0, 0x66, rex] (scanPrefix_lock_cons (by simp [scanPrefix_66, hr.scanPrefix]))
      (by simp)
      (by rw [scanContext_lock_cons, scanContext_66_rex _ _ hr]; exact hrex.operand_size_osz s.DS)
      (by rw [scanContext_lock_cons, scanContext_66_rex _ _ hr]; rfl) (by rw [scanContext_lock_cons, scanContext_66_rex _ _ hr]; rfl)
      (by rw [scanContext_lock_cons, scanContext_66_rex _ _ hr]; rfl) reg am hv
      (by rw [scanContext_lock_cons, scanContext_66_rex _ _ hr]; exact ((AddrContext.oszRex _ _ am hx hb).withLock).toSeg)
      hcode.bytesAt hlow (by rw [scanContext_lock_cons, scanContext_66_rex _ _ hr]; exact hw) (by rw [scanContext_lock_cons, scanContext_66_rex _ _ hr]; exact hrmw)
      (by rw [scanContext_lock_cons, scanContext_66_rex _ _ hr]; exact hlk)
    simp only [scanContext_lock_cons, scanContext_66_rex _ _ hr] at hstep
    exact ⟨_, hstep, rfl⟩

theorem btc_lock_m16_r16_rex_effect_step [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepEffect (LockedBitRmwPre p am 16 (gprNumber 0 (rexR rex.toBitVec) reg) (6 + am.tail.length))
      (codeRange p (0xF0 :: 0x66 :: rex :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (btcMREffect p (6 + am.tail.length) 16
        (gprNumber 0 (rexR rex.toBitVec) reg) am) :=
  (btc_lock_m16_r16_rex_effect_step_data p rex hrex reg am hv hx hb).mono_pre fun _ h => ⟨⟨h.rmw.rip, h.rmw.write.writable, h.rmw.write.mem⟩, h.lock⟩

theorem btc_lock_m16_r16_rex_triple_of_bytes [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Triple (LockedBitRmwPre p am 16 (gprNumber 0 (rexR rex.toBitVec) reg) (6 + am.tail.length))
      (codeRange p (0xF0 :: 0x66 :: rex :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (Effect.post (btcMREffect p (6 + am.tail.length) 16
        (gprNumber 0 (rexR rex.toBitVec) reg) am)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [btcMREffect_components]; exact mem_components_rmw _ _)
    hpre.rmw.code (by simp; omega))
    (btc_lock_m16_r16_rex_effect_step p rex hrex reg am hv hx hb)
theorem btc_lock_m64_r64_seg_effect_step [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepEffect (SegLockedBitRmwPre p r base am 64 (gprNumber 0 (rexR rex.toBitVec) reg) (6 + am.tail.length))
      (codeRange p (r.prefixByte :: 0xF0 :: rex :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (btcMRSegEffect p (6 + am.tail.length) 64 base
        (gprNumber 0 (rexR rex.toBitVec) reg) am) := by
  have hr := hrex.rexPrefix
  intro s h hcode hpre
  have hlk := segLockedBitRmw_lock hpre
  replace hpre := hpre.rmw
  obtain ⟨hp, hseg, hbase, hread, htables⟩ := segBitRmw_facts hpre
  subst hp hbase
  have hlow : s.RIP.toNat + (6 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [r.prefixByte, 0xF0, rex] =
      withSeg (withLock (rexContext s.DS rex.toBitVec)) (r.select (PrefixSegments.ofState s)) := by
    rw [scanContext_seg_cons _ _ r [0xF0, rex]
      (noSegPrefix_cons noSegPrefix_f0 (noSegPrefix_cons hr.noSegPrefix noSegPrefix_nil)), scanContext_lock_cons, scanContext_rex _ _ hr]
  have hstep := btc_lock_m_r_step s h [r.prefixByte, 0xF0, rex] (scanPrefix_seg_cons r (scanPrefix_lock_cons (by simpa using hr.scanPrefix)))
    (by simp) 64 (.inl rfl)
    (by rw [hsc]; exact hrex.operand_size s.DS)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg am hv
    (by rw [hsc]; exact ((AddrContext.rex _ _ am hx hb).withLock).withSeg hseg)
    hcode.bytesAt hlow (by rw [hsc, segAddr_withSeg]; exact ⟨hread.low, hread.mem, htables⟩) (by rw [hsc, segAddr_withSeg]; exact hread.mem)
    (by rw [hsc, segAddr_withSeg]; exact hlk)
  simp only [hsc, segAddr_withSeg] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw h _ _ _ _ _ hread.low htables,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw (n := 64) s _ (by decide) (by decide) _ _ _ _
  · exact btFlags_allows _ _ _ _

theorem btc_lock_m64_r64_seg_triple_of_bytes [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Triple (SegLockedBitRmwPre p r base am 64 (gprNumber 0 (rexR rex.toBitVec) reg) (6 + am.tail.length))
      (codeRange p (r.prefixByte :: 0xF0 :: rex :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (Effect.post (btcMRSegEffect p (6 + am.tail.length) 64 base
        (gprNumber 0 (rexR rex.toBitVec) reg) am)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [btcMRSegEffect_components]; exact mem_components_rmw _ _)
    hpre.rmw.store.code (by simp; omega))
    (btc_lock_m64_r64_seg_effect_step p r base rex hrex reg am hv hx hb)
theorem btc_lock_m32_r32_seg_effect_step [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) :
    StepEffect (SegLockedBitRmwPre p r base am 32 (gprNumber 0 0 reg) (5 + am.tail.length))
      (codeRange p (r.prefixByte :: 0xF0 :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (btcMRSegEffect p (5 + am.tail.length) 32 base
        (gprNumber 0 0 reg) am) := by
  intro s h hcode hpre
  have hlk := segLockedBitRmw_lock hpre
  replace hpre := hpre.rmw
  obtain ⟨hp, hseg, hbase, hread, htables⟩ := segBitRmw_facts hpre
  subst hp hbase
  have hlow : s.RIP.toNat + (5 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [r.prefixByte, 0xF0] =
      withSeg (withLock (scanContext s.DS (PrefixSegments.ofState s) [])) (r.select (PrefixSegments.ofState s)) := by
    rw [scanContext_seg_cons _ _ r [0xF0]
      (noSegPrefix_cons noSegPrefix_f0 noSegPrefix_nil), scanContext_lock_cons]
  have hstep := btc_lock_m_r_step s h [r.prefixByte, 0xF0] (scanPrefix_seg_cons r (scanPrefix_lock_cons (by simp)))
    (by simp) 32 (.inr rfl)
    (by rw [hsc]; exact rfl)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg am hv
    (by rw [hsc]; exact ((AddrContext.legacy _ am hx hb).withLock).withSeg hseg)
    hcode.bytesAt hlow (by rw [hsc, segAddr_withSeg]; exact ⟨hread.low, hread.mem, htables⟩) (by rw [hsc, segAddr_withSeg]; exact hread.mem)
    (by rw [hsc, segAddr_withSeg]; exact hlk)
  simp only [hsc, segAddr_withSeg] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw h _ _ _ _ _ hread.low htables,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw (n := 32) s _ (by decide) (by decide) _ _ _ _
  · exact btFlags_allows _ _ _ _

theorem btc_lock_m32_r32_seg_triple_of_bytes [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) :
    Triple (SegLockedBitRmwPre p r base am 32 (gprNumber 0 0 reg) (5 + am.tail.length))
      (codeRange p (r.prefixByte :: 0xF0 :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (Effect.post (btcMRSegEffect p (5 + am.tail.length) 32 base
        (gprNumber 0 0 reg) am)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [btcMRSegEffect_components]; exact mem_components_rmw _ _)
    hpre.rmw.store.code (by simp; omega))
    (btc_lock_m32_r32_seg_effect_step p r base reg am hv hx hb)
theorem btc_lock_m32_r32_rex_seg_effect_step [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepEffect (SegLockedBitRmwPre p r base am 32 (gprNumber 0 (rexR rex.toBitVec) reg) (6 + am.tail.length))
      (codeRange p (r.prefixByte :: 0xF0 :: rex :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (btcMRSegEffect p (6 + am.tail.length) 32 base
        (gprNumber 0 (rexR rex.toBitVec) reg) am) := by
  have hr := hrex.rexPrefix
  intro s h hcode hpre
  have hlk := segLockedBitRmw_lock hpre
  replace hpre := hpre.rmw
  obtain ⟨hp, hseg, hbase, hread, htables⟩ := segBitRmw_facts hpre
  subst hp hbase
  have hlow : s.RIP.toNat + (6 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [r.prefixByte, 0xF0, rex] =
      withSeg (withLock (rexContext s.DS rex.toBitVec)) (r.select (PrefixSegments.ofState s)) := by
    rw [scanContext_seg_cons _ _ r [0xF0, rex]
      (noSegPrefix_cons noSegPrefix_f0 (noSegPrefix_cons hr.noSegPrefix noSegPrefix_nil)), scanContext_lock_cons, scanContext_rex _ _ hr]
  have hstep := btc_lock_m_r_step s h [r.prefixByte, 0xF0, rex] (scanPrefix_seg_cons r (scanPrefix_lock_cons (by simpa using hr.scanPrefix)))
    (by simp) 32 (.inr rfl)
    (by rw [hsc]; exact hrex.operand_size s.DS)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg am hv
    (by rw [hsc]; exact ((AddrContext.rex _ _ am hx hb).withLock).withSeg hseg)
    hcode.bytesAt hlow (by rw [hsc, segAddr_withSeg]; exact ⟨hread.low, hread.mem, htables⟩) (by rw [hsc, segAddr_withSeg]; exact hread.mem)
    (by rw [hsc, segAddr_withSeg]; exact hlk)
  simp only [hsc, segAddr_withSeg] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw h _ _ _ _ _ hread.low htables,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw (n := 32) s _ (by decide) (by decide) _ _ _ _
  · exact btFlags_allows _ _ _ _

theorem btc_lock_m32_r32_rex_seg_triple_of_bytes [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Triple (SegLockedBitRmwPre p r base am 32 (gprNumber 0 (rexR rex.toBitVec) reg) (6 + am.tail.length))
      (codeRange p (r.prefixByte :: 0xF0 :: rex :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (Effect.post (btcMRSegEffect p (6 + am.tail.length) 32 base
        (gprNumber 0 (rexR rex.toBitVec) reg) am)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [btcMRSegEffect_components]; exact mem_components_rmw _ _)
    hpre.rmw.store.code (by simp; omega))
    (btc_lock_m32_r32_rex_seg_effect_step p r base rex hrex reg am hv hx hb)
theorem btc_lock_m16_r16_seg_effect_step [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) :
    StepEffect (SegLockedBitRmwPre p r base am 16 (gprNumber 0 0 reg) (6 + am.tail.length))
      (codeRange p (r.prefixByte :: 0xF0 :: 0x66 :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (btcMRSegEffect p (6 + am.tail.length) 16 base
        (gprNumber 0 0 reg) am) := by
  intro s h hcode hpre
  have hlk := segLockedBitRmw_lock hpre
  replace hpre := hpre.rmw
  obtain ⟨hp, hseg, hbase, hread, htables⟩ := segBitRmw_facts hpre
  subst hp hbase
  have hlow : s.RIP.toNat + (6 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [r.prefixByte, 0xF0, 0x66] =
      withSeg (withLock (scanContext s.DS (PrefixSegments.ofState s) [0x66])) (r.select (PrefixSegments.ofState s)) := by
    rw [scanContext_seg_cons _ _ r [0xF0, 0x66]
      (noSegPrefix_cons noSegPrefix_f0 (noSegPrefix_cons noSegPrefix_66 noSegPrefix_nil)), scanContext_lock_cons]
  have hstep := btc_lock_m16_r16_step s h [r.prefixByte, 0xF0, 0x66] (scanPrefix_seg_cons r (scanPrefix_lock_cons (by simpa using scanPrefix_66)))
    (by simp)
    (by rw [hsc]; exact rfl)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg am hv
    (by rw [hsc]; exact ((AddrContext.osz _ am hx hb).withLock).withSeg hseg)
    hcode.bytesAt hlow (by rw [hsc, segAddr_withSeg]; exact ⟨hread.low, hread.mem, htables⟩) (by rw [hsc, segAddr_withSeg]; exact hread.mem)
    (by rw [hsc, segAddr_withSeg]; exact hlk)
  simp only [hsc, segAddr_withSeg] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw h _ _ _ _ _ hread.low htables,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw (n := 16) s _ (by decide) (by decide) _ _ _ _
  · exact btFlags_allows _ _ _ _

theorem btc_lock_m16_r16_seg_triple_of_bytes [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) :
    Triple (SegLockedBitRmwPre p r base am 16 (gprNumber 0 0 reg) (6 + am.tail.length))
      (codeRange p (r.prefixByte :: 0xF0 :: 0x66 :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (Effect.post (btcMRSegEffect p (6 + am.tail.length) 16 base
        (gprNumber 0 0 reg) am)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [btcMRSegEffect_components]; exact mem_components_rmw _ _)
    hpre.rmw.store.code (by simp; omega))
    (btc_lock_m16_r16_seg_effect_step p r base reg am hv hx hb)
theorem btc_lock_m16_r16_rex_seg_effect_step [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepEffect (SegLockedBitRmwPre p r base am 16 (gprNumber 0 (rexR rex.toBitVec) reg) (7 + am.tail.length))
      (codeRange p (r.prefixByte :: 0xF0 :: 0x66 :: rex :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (btcMRSegEffect p (7 + am.tail.length) 16 base
        (gprNumber 0 (rexR rex.toBitVec) reg) am) := by
  have hr := hrex.rexPrefix
  intro s h hcode hpre
  have hlk := segLockedBitRmw_lock hpre
  replace hpre := hpre.rmw
  obtain ⟨hp, hseg, hbase, hread, htables⟩ := segBitRmw_facts hpre
  subst hp hbase
  have hlow : s.RIP.toNat + (7 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [r.prefixByte, 0xF0, 0x66, rex] =
      withSeg (withLock (oszRexContext s.DS rex.toBitVec)) (r.select (PrefixSegments.ofState s)) := by
    rw [scanContext_seg_cons _ _ r [0xF0, 0x66, rex]
      (noSegPrefix_cons noSegPrefix_f0 (noSegPrefix_cons noSegPrefix_66 (noSegPrefix_cons hr.noSegPrefix noSegPrefix_nil))), scanContext_lock_cons, scanContext_66_rex _ _ hr]
  have hstep := btc_lock_m16_r16_step s h [r.prefixByte, 0xF0, 0x66, rex] (scanPrefix_seg_cons r (scanPrefix_lock_cons (by simp [scanPrefix_66, hr.scanPrefix])))
    (by simp)
    (by rw [hsc]; exact hrex.operand_size_osz s.DS)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg am hv
    (by rw [hsc]; exact ((AddrContext.oszRex _ _ am hx hb).withLock).withSeg hseg)
    hcode.bytesAt hlow (by rw [hsc, segAddr_withSeg]; exact ⟨hread.low, hread.mem, htables⟩) (by rw [hsc, segAddr_withSeg]; exact hread.mem)
    (by rw [hsc, segAddr_withSeg]; exact hlk)
  simp only [hsc, segAddr_withSeg] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw h _ _ _ _ _ hread.low htables,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw (n := 16) s _ (by decide) (by decide) _ _ _ _
  · exact btFlags_allows _ _ _ _

theorem btc_lock_m16_r16_rex_seg_triple_of_bytes [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Triple (SegLockedBitRmwPre p r base am 16 (gprNumber 0 (rexR rex.toBitVec) reg) (7 + am.tail.length))
      (codeRange p (r.prefixByte :: 0xF0 :: 0x66 :: rex :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (Effect.post (btcMRSegEffect p (7 + am.tail.length) 16 base
        (gprNumber 0 (rexR rex.toBitVec) reg) am)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [btcMRSegEffect_components]; exact mem_components_rmw _ _)
    hpre.rmw.store.code (by simp; omega))
    (btc_lock_m16_r16_rex_seg_effect_step p r base rex hrex reg am hv hx hb)
theorem btc_lock_m64_r64_a32_effect_step [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepEffect (LockedBitRmw32Pre p am 64 (gprNumber 0 (rexR rex.toBitVec) reg) (6 + am.tail.length))
      (codeRange p (0x67 :: 0xF0 :: rex :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (btcMRA32Effect p (6 + am.tail.length) 64
        (gprNumber 0 (rexR rex.toBitVec) reg) am) := by
  have hr := hrex.rexPrefix
  intro s h hcode hpre
  have hlk := lockedBitRmw32_lock hpre
  replace hpre := hpre.rmw
  obtain ⟨hp, hread, htables⟩ := bitRmw32_facts hpre
  subst hp
  have hlow : s.RIP.toNat + (6 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [0x67, 0xF0, rex] =
      withAsz (withLock (rexContext s.DS rex.toBitVec)) := by
    rw [scanContext_asz_cons, scanContext_lock_cons, scanContext_rex _ _ hr]
  have hstep := btc_lock_m_r_a32_step s h [0x67, 0xF0, rex] (scanPrefix_asz_cons (scanPrefix_lock_cons (by simpa using hr.scanPrefix)))
    (by simp) 64 (.inl rfl)
    (by rw [hsc]; exact hrex.operand_size s.DS)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg am hv
    (by rw [hsc]; exact ((AddrContext.rex _ _ am hx hb).withLock).toSeg.withAsz)
    hcode.bytesAt hlow (by rw [hsc]; exact ⟨hread.low, hread.mem, htables⟩) (by rw [hsc]; exact hread.mem)
    (by rw [hsc]; exact hlk)
  simp only [hsc] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw h _ _ _ _ _ hread.low htables,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw (n := 64) s _ (by decide) (by decide) _ _ _ _
  · exact btFlags_allows _ _ _ _

theorem btc_lock_m64_r64_a32_triple_of_bytes [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Triple (LockedBitRmw32Pre p am 64 (gprNumber 0 (rexR rex.toBitVec) reg) (6 + am.tail.length))
      (codeRange p (0x67 :: 0xF0 :: rex :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (Effect.post (btcMRA32Effect p (6 + am.tail.length) 64
        (gprNumber 0 (rexR rex.toBitVec) reg) am)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [btcMRA32Effect_components]; exact mem_components_rmw _ _)
    hpre.rmw.code (by simp; omega))
    (btc_lock_m64_r64_a32_effect_step p rex hrex reg am hv hx hb)
theorem btc_lock_m32_r32_a32_effect_step [Bindings] (p : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) :
    StepEffect (LockedBitRmw32Pre p am 32 (gprNumber 0 0 reg) (5 + am.tail.length))
      (codeRange p (0x67 :: 0xF0 :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (btcMRA32Effect p (5 + am.tail.length) 32
        (gprNumber 0 0 reg) am) := by
  intro s h hcode hpre
  have hlk := lockedBitRmw32_lock hpre
  replace hpre := hpre.rmw
  obtain ⟨hp, hread, htables⟩ := bitRmw32_facts hpre
  subst hp
  have hlow : s.RIP.toNat + (5 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [0x67, 0xF0] =
      withAsz (withLock (scanContext s.DS (PrefixSegments.ofState s) [])) := by
    rw [scanContext_asz_cons, scanContext_lock_cons]
  have hstep := btc_lock_m_r_a32_step s h [0x67, 0xF0] (scanPrefix_asz_cons (scanPrefix_lock_cons (by simp)))
    (by simp) 32 (.inr rfl)
    (by rw [hsc]; exact rfl)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg am hv
    (by rw [hsc]; exact ((AddrContext.legacy _ am hx hb).withLock).toSeg.withAsz)
    hcode.bytesAt hlow (by rw [hsc]; exact ⟨hread.low, hread.mem, htables⟩) (by rw [hsc]; exact hread.mem)
    (by rw [hsc]; exact hlk)
  simp only [hsc] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw h _ _ _ _ _ hread.low htables,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw (n := 32) s _ (by decide) (by decide) _ _ _ _
  · exact btFlags_allows _ _ _ _

theorem btc_lock_m32_r32_a32_triple_of_bytes [Bindings] (p : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) :
    Triple (LockedBitRmw32Pre p am 32 (gprNumber 0 0 reg) (5 + am.tail.length))
      (codeRange p (0x67 :: 0xF0 :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (Effect.post (btcMRA32Effect p (5 + am.tail.length) 32
        (gprNumber 0 0 reg) am)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [btcMRA32Effect_components]; exact mem_components_rmw _ _)
    hpre.rmw.code (by simp; omega))
    (btc_lock_m32_r32_a32_effect_step p reg am hv hx hb)
theorem btc_lock_m32_r32_rex_a32_effect_step [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepEffect (LockedBitRmw32Pre p am 32 (gprNumber 0 (rexR rex.toBitVec) reg) (6 + am.tail.length))
      (codeRange p (0x67 :: 0xF0 :: rex :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (btcMRA32Effect p (6 + am.tail.length) 32
        (gprNumber 0 (rexR rex.toBitVec) reg) am) := by
  have hr := hrex.rexPrefix
  intro s h hcode hpre
  have hlk := lockedBitRmw32_lock hpre
  replace hpre := hpre.rmw
  obtain ⟨hp, hread, htables⟩ := bitRmw32_facts hpre
  subst hp
  have hlow : s.RIP.toNat + (6 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [0x67, 0xF0, rex] =
      withAsz (withLock (rexContext s.DS rex.toBitVec)) := by
    rw [scanContext_asz_cons, scanContext_lock_cons, scanContext_rex _ _ hr]
  have hstep := btc_lock_m_r_a32_step s h [0x67, 0xF0, rex] (scanPrefix_asz_cons (scanPrefix_lock_cons (by simpa using hr.scanPrefix)))
    (by simp) 32 (.inr rfl)
    (by rw [hsc]; exact hrex.operand_size s.DS)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg am hv
    (by rw [hsc]; exact ((AddrContext.rex _ _ am hx hb).withLock).toSeg.withAsz)
    hcode.bytesAt hlow (by rw [hsc]; exact ⟨hread.low, hread.mem, htables⟩) (by rw [hsc]; exact hread.mem)
    (by rw [hsc]; exact hlk)
  simp only [hsc] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw h _ _ _ _ _ hread.low htables,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw (n := 32) s _ (by decide) (by decide) _ _ _ _
  · exact btFlags_allows _ _ _ _

theorem btc_lock_m32_r32_rex_a32_triple_of_bytes [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Triple (LockedBitRmw32Pre p am 32 (gprNumber 0 (rexR rex.toBitVec) reg) (6 + am.tail.length))
      (codeRange p (0x67 :: 0xF0 :: rex :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (Effect.post (btcMRA32Effect p (6 + am.tail.length) 32
        (gprNumber 0 (rexR rex.toBitVec) reg) am)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [btcMRA32Effect_components]; exact mem_components_rmw _ _)
    hpre.rmw.code (by simp; omega))
    (btc_lock_m32_r32_rex_a32_effect_step p rex hrex reg am hv hx hb)
theorem btc_lock_m16_r16_a32_effect_step [Bindings] (p : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) :
    StepEffect (LockedBitRmw32Pre p am 16 (gprNumber 0 0 reg) (6 + am.tail.length))
      (codeRange p (0x67 :: 0xF0 :: 0x66 :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (btcMRA32Effect p (6 + am.tail.length) 16
        (gprNumber 0 0 reg) am) := by
  intro s h hcode hpre
  have hlk := lockedBitRmw32_lock hpre
  replace hpre := hpre.rmw
  obtain ⟨hp, hread, htables⟩ := bitRmw32_facts hpre
  subst hp
  have hlow : s.RIP.toNat + (6 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [0x67, 0xF0, 0x66] =
      withAsz (withLock (scanContext s.DS (PrefixSegments.ofState s) [0x66])) := by
    rw [scanContext_asz_cons, scanContext_lock_cons]
  have hstep := btc_lock_m16_r16_a32_step s h [0x67, 0xF0, 0x66] (scanPrefix_asz_cons (scanPrefix_lock_cons (by simpa using scanPrefix_66)))
    (by simp)
    (by rw [hsc]; exact rfl)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg am hv
    (by rw [hsc]; exact ((AddrContext.osz _ am hx hb).withLock).toSeg.withAsz)
    hcode.bytesAt hlow (by rw [hsc]; exact ⟨hread.low, hread.mem, htables⟩) (by rw [hsc]; exact hread.mem)
    (by rw [hsc]; exact hlk)
  simp only [hsc] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw h _ _ _ _ _ hread.low htables,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw (n := 16) s _ (by decide) (by decide) _ _ _ _
  · exact btFlags_allows _ _ _ _

theorem btc_lock_m16_r16_a32_triple_of_bytes [Bindings] (p : BitVec 64) 
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) :
    Triple (LockedBitRmw32Pre p am 16 (gprNumber 0 0 reg) (6 + am.tail.length))
      (codeRange p (0x67 :: 0xF0 :: 0x66 :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (Effect.post (btcMRA32Effect p (6 + am.tail.length) 16
        (gprNumber 0 0 reg) am)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [btcMRA32Effect_components]; exact mem_components_rmw _ _)
    hpre.rmw.code (by simp; omega))
    (btc_lock_m16_r16_a32_effect_step p reg am hv hx hb)
theorem btc_lock_m16_r16_rex_a32_effect_step [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepEffect (LockedBitRmw32Pre p am 16 (gprNumber 0 (rexR rex.toBitVec) reg) (7 + am.tail.length))
      (codeRange p (0x67 :: 0xF0 :: 0x66 :: rex :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (btcMRA32Effect p (7 + am.tail.length) 16
        (gprNumber 0 (rexR rex.toBitVec) reg) am) := by
  have hr := hrex.rexPrefix
  intro s h hcode hpre
  have hlk := lockedBitRmw32_lock hpre
  replace hpre := hpre.rmw
  obtain ⟨hp, hread, htables⟩ := bitRmw32_facts hpre
  subst hp
  have hlow : s.RIP.toNat + (7 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [0x67, 0xF0, 0x66, rex] =
      withAsz (withLock (oszRexContext s.DS rex.toBitVec)) := by
    rw [scanContext_asz_cons, scanContext_lock_cons, scanContext_66_rex _ _ hr]
  have hstep := btc_lock_m16_r16_a32_step s h [0x67, 0xF0, 0x66, rex] (scanPrefix_asz_cons (scanPrefix_lock_cons (by simp [scanPrefix_66, hr.scanPrefix])))
    (by simp)
    (by rw [hsc]; exact hrex.operand_size_osz s.DS)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg am hv
    (by rw [hsc]; exact ((AddrContext.oszRex _ _ am hx hb).withLock).toSeg.withAsz)
    hcode.bytesAt hlow (by rw [hsc]; exact ⟨hread.low, hread.mem, htables⟩) (by rw [hsc]; exact hread.mem)
    (by rw [hsc]; exact hlk)
  simp only [hsc] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_rmw h _ _ _ _ _ hread.low htables,
    ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_rmw s _ _ _ _ _⟩⟩
  · exact Operand.read_afterStep_rmw (n := 16) s _ (by decide) (by decide) _ _ _ _
  · exact btFlags_allows _ _ _ _

theorem btc_lock_m16_r16_rex_a32_triple_of_bytes [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Triple (LockedBitRmw32Pre p am 16 (gprNumber 0 (rexR rex.toBitVec) reg) (7 + am.tail.length))
      (codeRange p (0x67 :: 0xF0 :: 0x66 :: rex :: 0x0F :: 0xBB :: am.modrm reg :: am.tail))
      (Effect.post (btcMRA32Effect p (7 + am.tail.length) 16
        (gprNumber 0 (rexR rex.toBitVec) reg) am)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [btcMRA32Effect_components]; exact mem_components_rmw _ _)
    hpre.rmw.code (by simp; omega))
    (btc_lock_m16_r16_rex_a32_effect_step p rex hrex reg am hv hx hb)

theorem btc_lock_m64_r64_triple [Bindings] (p : BitVec 64) (src : BitVec 4)
    (am : AddrMode) (hv : am.Valid) :
    Triple (LockedBitRmwPre p am 64 (src.setWidth 5) (5 + am.tail.length))
      (codeRange p (encodeBtcLockM64R64 src am))
      (Effect.post (btcMREffect p (5 + am.tail.length) 64 (src.setWidth 5) am)) := by
  obtain ⟨hrex, hr, hx, hb⟩ := am.rexByte_true_spec src
  have := btc_lock_m64_r64_triple_of_bytes p _ hrex (regLow src) am hv hx hb
  rwa [hr, gprNumber_reg] at this

theorem btc_lock_m32_r32_triple [Bindings] (p : BitVec 64) (src : BitVec 4)
    (am : AddrMode) (hv : am.Valid) :
    Triple (LockedBitRmwPre p am 32 (src.setWidth 5) (encodeBtcLockM32R32 src am).length)
      (codeRange p (encodeBtcLockM32R32 src am))
      (Effect.post (btcMREffect p (encodeBtcLockM32R32 src am).length 32
        (src.setWidth 5) am)) := by
  unfold encodeBtcLockM32R32 encodeBtcM32R32
  split
  · rename_i hc
    obtain ⟨hr, hx, hb⟩ := hc
    have := btc_lock_m32_r32_triple_of_bytes p (regLow src) am hv hx hb
    rw [show gprNumber 0 0 (regLow src) = src.setWidth 5 by rw [← gprNumber_reg src, hr]] at this
    simp only [List.length_cons]
    rwa [show am.tail.length + 1 + 1 + 1 + 1 = 4 + am.tail.length by omega]
  · obtain ⟨hrex, hr, hx, hb⟩ := am.rexByte_false_spec src
    have := btc_lock_m32_r32_rex_triple_of_bytes p _ hrex (regLow src) am hv hx hb
    rw [hr, gprNumber_reg] at this
    simp only [List.length_cons]
    rwa [show am.tail.length + 1 + 1 + 1 + 1 + 1 = 5 + am.tail.length by omega]

theorem btc_lock_m16_r16_triple [Bindings] (p : BitVec 64) (src : BitVec 4)
    (am : AddrMode) (hv : am.Valid) :
    Triple (LockedBitRmwPre p am 16 (src.setWidth 5) (encodeBtcLockM16R16 src am).length)
      (codeRange p (encodeBtcLockM16R16 src am))
      (Effect.post (btcMREffect p (encodeBtcLockM16R16 src am).length 16
        (src.setWidth 5) am)) := by
  unfold encodeBtcLockM16R16 encodeBtcM16R16
  split
  · rename_i hc
    obtain ⟨hr, hx, hb⟩ := hc
    have := btc_lock_m16_r16_triple_of_bytes p (regLow src) am hv hx hb
    rw [show gprNumber 0 0 (regLow src) = src.setWidth 5 by rw [← gprNumber_reg src, hr]] at this
    simp only [List.length_cons]
    rwa [show am.tail.length + 1 + 1 + 1 + 1 + 1 = 5 + am.tail.length by omega]
  · obtain ⟨hrex, hr, hx, hb⟩ := am.rexByte_false_spec src
    have := btc_lock_m16_r16_rex_triple_of_bytes p _ hrex (regLow src) am hv hx hb
    rw [hr, gprNumber_reg] at this
    simp only [List.length_cons]
    rwa [show am.tail.length + 1 + 1 + 1 + 1 + 1 + 1 = 6 + am.tail.length by omega]

theorem btc_lock_m64_r64_seg_triple [Bindings] (p : BitVec 64) (r : SegReg) (base : BitVec 64) (src : BitVec 4)
    (am : AddrMode) (hv : am.Valid) :
    Triple (SegLockedBitRmwPre p r base am 64 (src.setWidth 5) (6 + am.tail.length))
      (codeRange p (r.prefixByte :: encodeBtcLockM64R64 src am))
      (Effect.post (btcMRSegEffect p (6 + am.tail.length) 64 base (src.setWidth 5) am)) := by
  obtain ⟨hrex, hr, hx, hb⟩ := am.rexByte_true_spec src
  have := btc_lock_m64_r64_seg_triple_of_bytes p r base _ hrex (regLow src) am hv hx hb
  rwa [hr, gprNumber_reg] at this

theorem btc_lock_m32_r32_seg_triple [Bindings] (p : BitVec 64) (r : SegReg) (base : BitVec 64) (src : BitVec 4)
    (am : AddrMode) (hv : am.Valid) :
    Triple (SegLockedBitRmwPre p r base am 32 (src.setWidth 5) (r.prefixByte :: encodeBtcLockM32R32 src am).length)
      (codeRange p (r.prefixByte :: encodeBtcLockM32R32 src am))
      (Effect.post (btcMRSegEffect p (r.prefixByte :: encodeBtcLockM32R32 src am).length 32 base
        (src.setWidth 5) am)) := by
  unfold encodeBtcLockM32R32 encodeBtcM32R32
  split
  · rename_i hc
    obtain ⟨hr, hx, hb⟩ := hc
    have := btc_lock_m32_r32_seg_triple_of_bytes p r base (regLow src) am hv hx hb
    rw [show gprNumber 0 0 (regLow src) = src.setWidth 5 by rw [← gprNumber_reg src, hr]] at this
    simp only [List.length_cons]
    rwa [show am.tail.length + 1 + 1 + 1 + 1 + 1 = 5 + am.tail.length by omega]
  · obtain ⟨hrex, hr, hx, hb⟩ := am.rexByte_false_spec src
    have := btc_lock_m32_r32_rex_seg_triple_of_bytes p r base _ hrex (regLow src) am hv hx hb
    rw [hr, gprNumber_reg] at this
    simp only [List.length_cons]
    rwa [show am.tail.length + 1 + 1 + 1 + 1 + 1 + 1 = 6 + am.tail.length by omega]

theorem btc_lock_m16_r16_seg_triple [Bindings] (p : BitVec 64) (r : SegReg) (base : BitVec 64) (src : BitVec 4)
    (am : AddrMode) (hv : am.Valid) :
    Triple (SegLockedBitRmwPre p r base am 16 (src.setWidth 5) (r.prefixByte :: encodeBtcLockM16R16 src am).length)
      (codeRange p (r.prefixByte :: encodeBtcLockM16R16 src am))
      (Effect.post (btcMRSegEffect p (r.prefixByte :: encodeBtcLockM16R16 src am).length 16 base
        (src.setWidth 5) am)) := by
  unfold encodeBtcLockM16R16 encodeBtcM16R16
  split
  · rename_i hc
    obtain ⟨hr, hx, hb⟩ := hc
    have := btc_lock_m16_r16_seg_triple_of_bytes p r base (regLow src) am hv hx hb
    rw [show gprNumber 0 0 (regLow src) = src.setWidth 5 by rw [← gprNumber_reg src, hr]] at this
    simp only [List.length_cons]
    rwa [show am.tail.length + 1 + 1 + 1 + 1 + 1 + 1 = 6 + am.tail.length by omega]
  · obtain ⟨hrex, hr, hx, hb⟩ := am.rexByte_false_spec src
    have := btc_lock_m16_r16_rex_seg_triple_of_bytes p r base _ hrex (regLow src) am hv hx hb
    rw [hr, gprNumber_reg] at this
    simp only [List.length_cons]
    rwa [show am.tail.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 7 + am.tail.length by omega]

theorem btc_lock_m64_r64_a32_triple [Bindings] (p : BitVec 64) (src : BitVec 4)
    (am : AddrMode) (hv : am.Valid) :
    Triple (LockedBitRmw32Pre p am 64 (src.setWidth 5) (6 + am.tail.length))
      (codeRange p (0x67 :: encodeBtcLockM64R64 src am))
      (Effect.post (btcMRA32Effect p (6 + am.tail.length) 64 (src.setWidth 5) am)) := by
  obtain ⟨hrex, hr, hx, hb⟩ := am.rexByte_true_spec src
  have := btc_lock_m64_r64_a32_triple_of_bytes p _ hrex (regLow src) am hv hx hb
  rwa [hr, gprNumber_reg] at this

theorem btc_lock_m32_r32_a32_triple [Bindings] (p : BitVec 64) (src : BitVec 4)
    (am : AddrMode) (hv : am.Valid) :
    Triple (LockedBitRmw32Pre p am 32 (src.setWidth 5) (0x67 :: encodeBtcLockM32R32 src am).length)
      (codeRange p (0x67 :: encodeBtcLockM32R32 src am))
      (Effect.post (btcMRA32Effect p (0x67 :: encodeBtcLockM32R32 src am).length 32
        (src.setWidth 5) am)) := by
  unfold encodeBtcLockM32R32 encodeBtcM32R32
  split
  · rename_i hc
    obtain ⟨hr, hx, hb⟩ := hc
    have := btc_lock_m32_r32_a32_triple_of_bytes p (regLow src) am hv hx hb
    rw [show gprNumber 0 0 (regLow src) = src.setWidth 5 by rw [← gprNumber_reg src, hr]] at this
    simp only [List.length_cons]
    rwa [show am.tail.length + 1 + 1 + 1 + 1 + 1 = 5 + am.tail.length by omega]
  · obtain ⟨hrex, hr, hx, hb⟩ := am.rexByte_false_spec src
    have := btc_lock_m32_r32_rex_a32_triple_of_bytes p _ hrex (regLow src) am hv hx hb
    rw [hr, gprNumber_reg] at this
    simp only [List.length_cons]
    rwa [show am.tail.length + 1 + 1 + 1 + 1 + 1 + 1 = 6 + am.tail.length by omega]

theorem btc_lock_m16_r16_a32_triple [Bindings] (p : BitVec 64) (src : BitVec 4)
    (am : AddrMode) (hv : am.Valid) :
    Triple (LockedBitRmw32Pre p am 16 (src.setWidth 5) (0x67 :: encodeBtcLockM16R16 src am).length)
      (codeRange p (0x67 :: encodeBtcLockM16R16 src am))
      (Effect.post (btcMRA32Effect p (0x67 :: encodeBtcLockM16R16 src am).length 16
        (src.setWidth 5) am)) := by
  unfold encodeBtcLockM16R16 encodeBtcM16R16
  split
  · rename_i hc
    obtain ⟨hr, hx, hb⟩ := hc
    have := btc_lock_m16_r16_a32_triple_of_bytes p (regLow src) am hv hx hb
    rw [show gprNumber 0 0 (regLow src) = src.setWidth 5 by rw [← gprNumber_reg src, hr]] at this
    simp only [List.length_cons]
    rwa [show am.tail.length + 1 + 1 + 1 + 1 + 1 + 1 = 6 + am.tail.length by omega]
  · obtain ⟨hrex, hr, hx, hb⟩ := am.rexByte_false_spec src
    have := btc_lock_m16_r16_rex_a32_triple_of_bytes p _ hrex (regLow src) am hv hx hb
    rw [hr, gprNumber_reg] at this
    simp only [List.length_cons]
    rwa [show am.tail.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 7 + am.tail.length by omega]

end X86Proofs
