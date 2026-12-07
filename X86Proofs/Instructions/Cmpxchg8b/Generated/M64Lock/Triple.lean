import X86Proofs.Instructions.Cmpxchg8b.Generated.M64Lock.Step
import X86Proofs.Instructions.Cmpxchg8b.Generated.M64Lock.Encode
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Program.Compose
import X86Proofs.Instructions.Cmpxchg8b.Generated.M64.Triple

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {τ : Type} [PhysicalMemory τ] {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem cmpxchg8b_lock_m64_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (c : Bool) :
    StepEffect (σ := σ) (fun s => DataLockedRmwPre p (fun s => am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length))) 8 s ∧
      (concat32 ((Operand.reg 2 : Operand 64).read s) ((Operand.reg 0 : Operand 64).read s) ==
        (Operand.mem (am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length))) : Operand 64).read s) = c)
      (codeRange p (0xF0 :: 0x0F :: 0xC7 :: am.modrm 1 :: am.tail))
      (cmpxchg8bM64Effect p (4 + am.tail.length) am c) := by
  rintro s h hcode ⟨⟨⟨hp, hw, hrmw⟩, hlk⟩, hc⟩
  subst hp
  have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hstep := cmpxchg8b_lock_m64_step s h [0xF0]
    (scanPrefix_lock_cons (by simp)) (by simp)
    (by rw [scanContext_lock_cons]; rfl) (by rw [scanContext_lock_cons]; rfl)
    (by rw [scanContext_lock_cons]; rfl) (by rw [scanContext_lock_cons]; rfl) am hv
    (by rw [scanContext_lock_cons]; exact (AddrContext.legacy _ am hx hb).withLock.toSeg)
    hcode.bytesAt hlow (by rw [scanContext_lock_cons]; exact hw) (by rw [scanContext_lock_cons]; exact hrmw)
    (by rw [scanContext_lock_cons]; exact hlk)
  simp only [scanContext_lock_cons] at hstep
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hstep
  rw [show segAddr (withLock (scanContext s.DS (PrefixSegments.ofState s) [])) (am.addrAt s (4 + am.tail.length)) =
    am.addrAt s (4 + am.tail.length) from rfl] at hstep
  cases c
  · have hne : ¬concat32 ((Operand.reg 2 : Operand 64).read s)
        ((Operand.reg 0 : Operand 64).read s) =
        (Operand.mem (am.addrAt s (4 + am.tail.length)) : Operand 64).read s :=
      fun h' => (beq_eq_false_iff_ne.mp hc) h'
    simp only [eq_false hne, ↓reduceIte, cmpxchg8bSpec, decide_false] at hstep
    refine ⟨_, hstep, ReadyToStep.afterStep_rmwRegPair_data h _ _ _ _ _ _ _ _ _ hw.low hw.safe,
      ⟨afterStep_rmwRegPair_rip h _ _ _ _ _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
        AgreesExcept.afterStep_rmwRegPair s _ _ _ _ _ _ _ _ _⟩⟩
    · show Operand.read _ _ = _ ∧ Operand.read _ _ = _ ∧ Operand.read _ _ = _
      refine ⟨Operand.read_afterStep_rmwRegPair_mem_of_accessible (n := 64) s _ (by decide)
        (by decide) _ _ _ _ _ _ _ _ hw.mem hw.low, ?_, ?_⟩
      · rw [Operand.read_afterStep_rmwRegPair_reg₁ _ _ _ _ _ _ _ _ _ _ (by decide)]
        rfl
      · rw [Operand.read_afterStep_rmwRegPair_reg₂ _ _ _ _ _ _ _ _ _ _ (by decide)]
        rfl
    · exact StatusFlagsOutcome.allows_ofStatusFlags _
  · have heq : concat32 ((Operand.reg 2 : Operand 64).read s)
        ((Operand.reg 0 : Operand 64).read s) =
        (Operand.mem (am.addrAt s (4 + am.tail.length)) : Operand 64).read s :=
      beq_iff_eq.mp hc
    simp only [eq_true heq, ↓reduceIte, cmpxchg8bSpec, decide_true] at hstep
    have hsub : ∀ x ∈ [Component.mem (am.addrAt s (4 + am.tail.length)) (64 / 8), .flags, .rip],
        x ∈ [Component.mem (am.addrAt s (4 + am.tail.length)) (64 / 8), .reg 2, .reg 0, .flags,
          .rip] := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> simp
    refine ⟨_, hstep, ReadyToStep.afterStep_rmw_data h _ _ _ _ _ hw.low hw.safe,
      ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
        (AgreesExcept.afterStep_rmw s _ _ _ _ _).mono hsub⟩⟩
    · show Operand.read _ _ = _ ∧ Operand.read _ _ = _ ∧ Operand.read _ _ = _
      exact ⟨Operand.read_afterStep_rmw_of_accessible (n := 64) s _ (by decide) (by decide)
          _ _ _ _ hw.mem hw.low,
          (AgreesExcept.afterStep_rmw s _ _ _ _ _).read (by simp),
          (AgreesExcept.afterStep_rmw s _ _ _ _ _).read (by simp)⟩
    · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem cmpxchg8b_lock_m64_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (c : Bool) :
    StepExact (σ := σ) (fun s => DataLockedRmwPre p (fun s => am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length))) 8 s ∧
      (concat32 ((Operand.reg 2 : Operand 64).read s) ((Operand.reg 0 : Operand 64).read s) ==
        (Operand.mem (am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length))) : Operand 64).read s) = c)
      (codeRange p (0xF0 :: 0x0F :: 0xC7 :: am.modrm 1 :: am.tail))
      (cmpxchg8bM64Effect p (4 + am.tail.length) am c) :=
  StepExact.of_step fun s h hcode hpre => by
    revert hpre
    rintro ⟨⟨⟨hp, hw, hrmw⟩, hlk⟩, hc⟩
    subst hp
    have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ memoryLimit σ := by
      have := am.tail_length_le
      have := hcode.below (by simp) (by simp; omega)
      simp only [List.length_cons] at this
      omega
    have hstep := cmpxchg8b_lock_m64_step s h [0xF0]
      (scanPrefix_lock_cons (by simp)) (by simp)
      (by rw [scanContext_lock_cons]; rfl) (by rw [scanContext_lock_cons]; rfl)
      (by rw [scanContext_lock_cons]; rfl) (by rw [scanContext_lock_cons]; rfl) am hv
      (by rw [scanContext_lock_cons]; exact (AddrContext.legacy _ am hx hb).withLock.toSeg)
      hcode.bytesAt hlow (by rw [scanContext_lock_cons]; exact hw) (by rw [scanContext_lock_cons]; exact hrmw)
      (by rw [scanContext_lock_cons]; exact hlk)
    simp only [scanContext_lock_cons] at hstep
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hstep
    rw [show segAddr (withLock (scanContext s.DS (PrefixSegments.ofState s) [])) (am.addrAt s (4 + am.tail.length)) =
      am.addrAt s (4 + am.tail.length) from rfl] at hstep
    cases c
    · have hne : ¬concat32 ((Operand.reg 2 : Operand 64).read s)
          ((Operand.reg 0 : Operand 64).read s) =
          (Operand.mem (am.addrAt s (4 + am.tail.length)) : Operand 64).read s :=
        fun h' => (beq_eq_false_iff_ne.mp hc) h'
      simp only [eq_false hne, ↓reduceIte, cmpxchg8bSpec, decide_false] at hstep
      exact ⟨_, hstep, rfl⟩
    · have heq : concat32 ((Operand.reg 2 : Operand 64).read s)
          ((Operand.reg 0 : Operand 64).read s) =
          (Operand.mem (am.addrAt s (4 + am.tail.length)) : Operand 64).read s :=
        beq_iff_eq.mp hc
      simp only [eq_true heq, ↓reduceIte, cmpxchg8bSpec, decide_true] at hstep
      refine ⟨_, hstep, ?_⟩
      rw [afterStep_rmw_external]
      simp only [cmpxchg8bM64Effect, applyWrites, List.foldl, Write.apply, Operand.write, ↓reduceIte]
      rfl

theorem cmpxchg8b_lock_m64_effect_step [Bindings] (p : BitVec 64) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (c : Bool) :
    StepEffect (fun s => LockedRmwPre p am 8 (4 + am.tail.length) s ∧
      (concat32 ((Operand.reg 2 : Operand 64).read s) ((Operand.reg 0 : Operand 64).read s) ==
        (Operand.mem (am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length))) :
          Operand 64).read s) = c)
      (codeRange p (0xF0 :: 0x0F :: 0xC7 :: am.modrm 1 :: am.tail))
      (cmpxchg8bM64Effect p (4 + am.tail.length) am c) :=
  (cmpxchg8b_lock_m64_effect_step_data p am hv hx hb c).mono_pre fun _ h => ⟨LockedRmwPre.data h.1, h.2⟩

theorem cmpxchg8b_lock_m64_triple_of_bytes [Bindings] (p : BitVec 64) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (c : Bool) :
    Triple (fun s => LockedRmwPre p am 8 (4 + am.tail.length) s ∧
      (concat32 ((Operand.reg 2 : Operand 64).read s) ((Operand.reg 0 : Operand 64).read s) ==
        (Operand.mem (am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length))) :
          Operand 64).read s) = c)
      (codeRange p (0xF0 :: 0x0F :: 0xC7 :: am.modrm 1 :: am.tail))
      (Effect.post (cmpxchg8bM64Effect p (4 + am.tail.length) am c)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [cmpxchg8bM64Effect_components]; exact mem_components_rmwRegPair _ _ _ _) hpre.1.rmw.code
    (by simp; omega))
    (cmpxchg8b_lock_m64_effect_step p am hv hx hb c)

theorem cmpxchg8b_lock_m64_rex_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (c : Bool) :
    StepEffect (σ := σ) (fun s => DataLockedRmwPre p (fun s => am.addr s (p + BitVec.ofNat 64 (5 + am.tail.length))) 8 s ∧
      (concat32 ((Operand.reg 2 : Operand 64).read s) ((Operand.reg 0 : Operand 64).read s) ==
        (Operand.mem (am.addr s (p + BitVec.ofNat 64 (5 + am.tail.length))) : Operand 64).read s) = c)
      (codeRange p (0xF0 :: rex :: 0x0F :: 0xC7 :: am.modrm 1 :: am.tail))
      (cmpxchg8bM64Effect p (5 + am.tail.length) am c) := by
  have hr := hrex.rexPrefix
  rintro s h hcode ⟨⟨⟨hp, hw, hrmw⟩, hlk⟩, hc⟩
  subst hp
  have hlow : s.RIP.toNat + (5 + am.tail.length) ≤ memoryLimit σ := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hstep := cmpxchg8b_lock_m64_step s h [0xF0, rex]
    (scanPrefix_lock_cons (by simpa using hr.scanPrefix)) (by simp)
    (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; rfl) (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact hrex.rex_w s.DS)
    (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; rfl) (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; rfl) am hv
    (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact (AddrContext.rex _ _ am hx hb).withLock.toSeg)
    hcode.bytesAt hlow (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact hw) (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact hrmw)
    (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact hlk)
  simp only [scanContext_lock_cons, scanContext_rex _ _ hr] at hstep
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hstep
  rw [show segAddr (withLock (rexContext s.DS rex.toBitVec)) (am.addrAt s (5 + am.tail.length)) =
    am.addrAt s (5 + am.tail.length) from rfl] at hstep
  cases c
  · have hne : ¬concat32 ((Operand.reg 2 : Operand 64).read s)
        ((Operand.reg 0 : Operand 64).read s) =
        (Operand.mem (am.addrAt s (5 + am.tail.length)) : Operand 64).read s :=
      fun h' => (beq_eq_false_iff_ne.mp hc) h'
    simp only [eq_false hne, ↓reduceIte, cmpxchg8bSpec, decide_false] at hstep
    refine ⟨_, hstep, ReadyToStep.afterStep_rmwRegPair_data h _ _ _ _ _ _ _ _ _ hw.low hw.safe,
      ⟨afterStep_rmwRegPair_rip h _ _ _ _ _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
        AgreesExcept.afterStep_rmwRegPair s _ _ _ _ _ _ _ _ _⟩⟩
    · show Operand.read _ _ = _ ∧ Operand.read _ _ = _ ∧ Operand.read _ _ = _
      refine ⟨Operand.read_afterStep_rmwRegPair_mem_of_accessible (n := 64) s _ (by decide)
        (by decide) _ _ _ _ _ _ _ _ hw.mem hw.low, ?_, ?_⟩
      · rw [Operand.read_afterStep_rmwRegPair_reg₁ _ _ _ _ _ _ _ _ _ _ (by decide)]
        rfl
      · rw [Operand.read_afterStep_rmwRegPair_reg₂ _ _ _ _ _ _ _ _ _ _ (by decide)]
        rfl
    · exact StatusFlagsOutcome.allows_ofStatusFlags _
  · have heq : concat32 ((Operand.reg 2 : Operand 64).read s)
        ((Operand.reg 0 : Operand 64).read s) =
        (Operand.mem (am.addrAt s (5 + am.tail.length)) : Operand 64).read s :=
      beq_iff_eq.mp hc
    simp only [eq_true heq, ↓reduceIte, cmpxchg8bSpec, decide_true] at hstep
    have hsub : ∀ x ∈ [Component.mem (am.addrAt s (5 + am.tail.length)) (64 / 8), .flags, .rip],
        x ∈ [Component.mem (am.addrAt s (5 + am.tail.length)) (64 / 8), .reg 2, .reg 0, .flags,
          .rip] := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> simp
    refine ⟨_, hstep, ReadyToStep.afterStep_rmw_data h _ _ _ _ _ hw.low hw.safe,
      ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
        (AgreesExcept.afterStep_rmw s _ _ _ _ _).mono hsub⟩⟩
    · show Operand.read _ _ = _ ∧ Operand.read _ _ = _ ∧ Operand.read _ _ = _
      exact ⟨Operand.read_afterStep_rmw_of_accessible (n := 64) s _ (by decide) (by decide)
          _ _ _ _ hw.mem hw.low,
          (AgreesExcept.afterStep_rmw s _ _ _ _ _).read (by simp),
          (AgreesExcept.afterStep_rmw s _ _ _ _ _).read (by simp)⟩
    · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem cmpxchg8b_lock_m64_rex_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (c : Bool) :
    StepExact (σ := σ) (fun s => DataLockedRmwPre p (fun s => am.addr s (p + BitVec.ofNat 64 (5 + am.tail.length))) 8 s ∧
      (concat32 ((Operand.reg 2 : Operand 64).read s) ((Operand.reg 0 : Operand 64).read s) ==
        (Operand.mem (am.addr s (p + BitVec.ofNat 64 (5 + am.tail.length))) : Operand 64).read s) = c)
      (codeRange p (0xF0 :: rex :: 0x0F :: 0xC7 :: am.modrm 1 :: am.tail))
      (cmpxchg8bM64Effect p (5 + am.tail.length) am c) :=
  StepExact.of_step fun s h hcode hpre => by
    revert hpre
    have hr := hrex.rexPrefix
    rintro ⟨⟨⟨hp, hw, hrmw⟩, hlk⟩, hc⟩
    subst hp
    have hlow : s.RIP.toNat + (5 + am.tail.length) ≤ memoryLimit σ := by
      have := am.tail_length_le
      have := hcode.below (by simp) (by simp; omega)
      simp only [List.length_cons] at this
      omega
    have hstep := cmpxchg8b_lock_m64_step s h [0xF0, rex]
      (scanPrefix_lock_cons (by simpa using hr.scanPrefix)) (by simp)
      (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; rfl) (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact hrex.rex_w s.DS)
      (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; rfl) (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; rfl) am hv
      (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact (AddrContext.rex _ _ am hx hb).withLock.toSeg)
      hcode.bytesAt hlow (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact hw) (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact hrmw)
      (by rw [scanContext_lock_cons, scanContext_rex _ _ hr]; exact hlk)
    simp only [scanContext_lock_cons, scanContext_rex _ _ hr] at hstep
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hstep
    rw [show segAddr (withLock (rexContext s.DS rex.toBitVec)) (am.addrAt s (5 + am.tail.length)) =
      am.addrAt s (5 + am.tail.length) from rfl] at hstep
    cases c
    · have hne : ¬concat32 ((Operand.reg 2 : Operand 64).read s)
          ((Operand.reg 0 : Operand 64).read s) =
          (Operand.mem (am.addrAt s (5 + am.tail.length)) : Operand 64).read s :=
        fun h' => (beq_eq_false_iff_ne.mp hc) h'
      simp only [eq_false hne, ↓reduceIte, cmpxchg8bSpec, decide_false] at hstep
      exact ⟨_, hstep, rfl⟩
    · have heq : concat32 ((Operand.reg 2 : Operand 64).read s)
          ((Operand.reg 0 : Operand 64).read s) =
          (Operand.mem (am.addrAt s (5 + am.tail.length)) : Operand 64).read s :=
        beq_iff_eq.mp hc
      simp only [eq_true heq, ↓reduceIte, cmpxchg8bSpec, decide_true] at hstep
      refine ⟨_, hstep, ?_⟩
      rw [afterStep_rmw_external]
      simp only [cmpxchg8bM64Effect, applyWrites, List.foldl, Write.apply, Operand.write, ↓reduceIte]
      rfl

theorem cmpxchg8b_lock_m64_rex_effect_step [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (c : Bool) :
    StepEffect (fun s => LockedRmwPre p am 8 (5 + am.tail.length) s ∧
      (concat32 ((Operand.reg 2 : Operand 64).read s) ((Operand.reg 0 : Operand 64).read s) ==
        (Operand.mem (am.addr s (p + BitVec.ofNat 64 (5 + am.tail.length))) :
          Operand 64).read s) = c)
      (codeRange p (0xF0 :: rex :: 0x0F :: 0xC7 :: am.modrm 1 :: am.tail))
      (cmpxchg8bM64Effect p (5 + am.tail.length) am c) :=
  (cmpxchg8b_lock_m64_rex_effect_step_data p rex hrex am hv hx hb c).mono_pre fun _ h => ⟨LockedRmwPre.data h.1, h.2⟩

theorem cmpxchg8b_lock_m64_rex_triple_of_bytes [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (c : Bool) :
    Triple (fun s => LockedRmwPre p am 8 (5 + am.tail.length) s ∧
      (concat32 ((Operand.reg 2 : Operand 64).read s) ((Operand.reg 0 : Operand 64).read s) ==
        (Operand.mem (am.addr s (p + BitVec.ofNat 64 (5 + am.tail.length))) :
          Operand 64).read s) = c)
      (codeRange p (0xF0 :: rex :: 0x0F :: 0xC7 :: am.modrm 1 :: am.tail))
      (Effect.post (cmpxchg8bM64Effect p (5 + am.tail.length) am c)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [cmpxchg8bM64Effect_components]; exact mem_components_rmwRegPair _ _ _ _) hpre.1.rmw.code
    (by simp; omega))
    (cmpxchg8b_lock_m64_rex_effect_step p rex hrex am hv hx hb c)

theorem cmpxchg8b_lock_m64_triple [Bindings] (p : BitVec 64) (am : AddrMode) (hv : am.Valid)
    (c : Bool) :
    Triple (fun s => LockedRmwPre p am 8 (encodeCmpxchg8bLockM64 am).length s ∧
      (concat32 ((Operand.reg 2 : Operand 64).read s) ((Operand.reg 0 : Operand 64).read s) ==
        (Operand.mem (am.addr s (p + BitVec.ofNat 64 (encodeCmpxchg8bLockM64 am).length)) :
          Operand 64).read s) = c)
      (codeRange p (encodeCmpxchg8bLockM64 am))
      (Effect.post (cmpxchg8bM64Effect p (encodeCmpxchg8bLockM64 am).length am c)) := by
  unfold encodeCmpxchg8bLockM64 encodeCmpxchg8bM64
  split
  · rename_i hc
    obtain ⟨hx, hb⟩ := hc
    have := cmpxchg8b_lock_m64_triple_of_bytes p am hv hx hb c
    rwa [show (0xF0 :: 0x0F :: 0xC7 :: am.modrm 1 :: am.tail).length = 4 + am.tail.length by
      simp; omega]
  · obtain ⟨hrex, -, hx, hb⟩ := am.rexByte_false_spec 0
    have := cmpxchg8b_lock_m64_rex_triple_of_bytes p _ hrex am hv hx hb c
    rwa [show (0xF0 :: am.rexByte false 0 :: 0x0F :: 0xC7 :: am.modrm 1 :: am.tail).length =
      5 + am.tail.length by simp; omega]

theorem cmpxchg8b_lock_m64_seg_effect_step [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (c : Bool) :
    StepEffect (fun s => SegLockedRmwPre p r base am 8 (5 + am.tail.length) s ∧
      (concat32 ((Operand.reg 2 : Operand 64).read s) ((Operand.reg 0 : Operand 64).read s) ==
        (Operand.mem (base + am.addr s (p + BitVec.ofNat 64 (5 + am.tail.length))) :
          Operand 64).read s) = c)
      (codeRange p (r.prefixByte :: 0xF0 :: 0x0F :: 0xC7 :: am.modrm 1 :: am.tail))
      (cmpxchg8bM64SegEffect p (5 + am.tail.length) base am c) := by
  intro s h hcode ⟨hpre, hc⟩
  have hlk := segLockedRmw_lock hpre
  replace hpre := hpre.rmw
  obtain ⟨hp, hseg, hbase, hread, htables⟩ := segRmw_facts hpre
  subst hp hbase
  have hlow : s.RIP.toNat + (5 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [r.prefixByte, 0xF0] =
      withSeg (withLock (scanContext s.DS (PrefixSegments.ofState s) [])) (r.select (PrefixSegments.ofState s)) := by
    rw [scanContext_seg_cons _ _ r [0xF0] (noSegPrefix_cons noSegPrefix_f0 noSegPrefix_nil),
      scanContext_lock_cons]
  have hstep := cmpxchg8b_lock_m64_step s h [r.prefixByte, 0xF0]
    (scanPrefix_seg_cons r (scanPrefix_lock_cons (by simp))) (by simp)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl) am hv
    (by rw [hsc]; exact (AddrContext.legacy _ am hx hb).withLock.withSeg hseg)
    hcode.bytesAt hlow (by rw [hsc, segAddr_withSeg]; exact ⟨hread.low, hread.mem, htables⟩) (by rw [hsc, segAddr_withSeg]; exact hread.mem)
    (by rw [hsc, segAddr_withSeg]; exact hlk)
  simp only [hsc, segAddr_withSeg, List.length_cons, List.length_nil, Nat.zero_add,
    Nat.reduceAdd] at hstep
  cases c
  · have hne : ¬concat32 ((Operand.reg 2 : Operand 64).read s)
        ((Operand.reg 0 : Operand 64).read s) =
        (Operand.mem (segBase (r.read s) + am.addrAt s (5 + am.tail.length)) : Operand 64).read s :=
      fun h' => (beq_eq_false_iff_ne.mp hc) h'
    simp only [eq_false hne, ↓reduceIte, cmpxchg8bSpec, decide_false] at hstep
    refine ⟨_, hstep, ReadyToStep.afterStep_rmwRegPair h _ _ _ _ _ _ _ _ _ hread.low htables,
      ⟨afterStep_rmwRegPair_rip h _ _ _ _ _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
        AgreesExcept.afterStep_rmwRegPair s _ _ _ _ _ _ _ _ _⟩⟩
    · show Operand.read _ _ = _ ∧ Operand.read _ _ = _ ∧ Operand.read _ _ = _
      refine ⟨Operand.read_afterStep_rmwRegPair_mem (n := 64) s _ (by decide) (by decide) _ _ _ _
        _ _ _ _, ?_, ?_⟩
      · rw [Operand.read_afterStep_rmwRegPair_reg₁ _ _ _ _ _ _ _ _ _ _ (by decide)]
        rfl
      · rw [Operand.read_afterStep_rmwRegPair_reg₂ _ _ _ _ _ _ _ _ _ _ (by decide)]
        rfl
    · exact StatusFlagsOutcome.allows_ofStatusFlags _
  · have heq : concat32 ((Operand.reg 2 : Operand 64).read s)
        ((Operand.reg 0 : Operand 64).read s) =
        (Operand.mem (segBase (r.read s) + am.addrAt s (5 + am.tail.length)) : Operand 64).read s :=
      beq_iff_eq.mp hc
    simp only [eq_true heq, ↓reduceIte, cmpxchg8bSpec, decide_true] at hstep
    have hsub : ∀ x ∈ [Component.mem (segBase (r.read s) + am.addrAt s (5 + am.tail.length)) (64 / 8), .flags, .rip],
        x ∈ [Component.mem (segBase (r.read s) + am.addrAt s (5 + am.tail.length)) (64 / 8), .reg 2, .reg 0, .flags,
          .rip] := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> simp
    refine ⟨_, hstep, ReadyToStep.afterStep_rmw h _ _ _ _ _ hread.low htables,
      ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
        (AgreesExcept.afterStep_rmw s _ _ _ _ _).mono hsub⟩⟩
    · show Operand.read _ _ = _ ∧ Operand.read _ _ = _ ∧ Operand.read _ _ = _
      exact ⟨Operand.read_afterStep_rmw (n := 64) s _ (by decide) (by decide) _ _ _ _,
          (AgreesExcept.afterStep_rmw s _ _ _ _ _).read (by simp),
          (AgreesExcept.afterStep_rmw s _ _ _ _ _).read (by simp)⟩
    · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem cmpxchg8b_lock_m64_seg_triple_of_bytes [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (c : Bool) :
    Triple (fun s => SegLockedRmwPre p r base am 8 (5 + am.tail.length) s ∧
      (concat32 ((Operand.reg 2 : Operand 64).read s) ((Operand.reg 0 : Operand 64).read s) ==
        (Operand.mem (base + am.addr s (p + BitVec.ofNat 64 (5 + am.tail.length))) :
          Operand 64).read s) = c)
      (codeRange p (r.prefixByte :: 0xF0 :: 0x0F :: 0xC7 :: am.modrm 1 :: am.tail))
      (Effect.post (cmpxchg8bM64SegEffect p (5 + am.tail.length) base am c)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [cmpxchg8bM64SegEffect_components]; exact mem_components_rmwRegPair _ _ _ _) hpre.1.rmw.store.code
    (by simp; omega))
    (cmpxchg8b_lock_m64_seg_effect_step p r base am hv hx hb c)

theorem cmpxchg8b_lock_m64_rex_seg_effect_step [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (c : Bool) :
    StepEffect (fun s => SegLockedRmwPre p r base am 8 (6 + am.tail.length) s ∧
      (concat32 ((Operand.reg 2 : Operand 64).read s) ((Operand.reg 0 : Operand 64).read s) ==
        (Operand.mem (base + am.addr s (p + BitVec.ofNat 64 (6 + am.tail.length))) :
          Operand 64).read s) = c)
      (codeRange p (r.prefixByte :: 0xF0 :: rex :: 0x0F :: 0xC7 :: am.modrm 1 :: am.tail))
      (cmpxchg8bM64SegEffect p (6 + am.tail.length) base am c) := by
  have hr := hrex.rexPrefix
  intro s h hcode ⟨hpre, hc⟩
  have hlk := segLockedRmw_lock hpre
  replace hpre := hpre.rmw
  obtain ⟨hp, hseg, hbase, hread, htables⟩ := segRmw_facts hpre
  subst hp hbase
  have hlow : s.RIP.toNat + (6 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [r.prefixByte, 0xF0, rex] =
      withSeg (withLock (rexContext s.DS rex.toBitVec)) (r.select (PrefixSegments.ofState s)) := by
    rw [scanContext_seg_cons _ _ r [0xF0, rex] (noSegPrefix_cons noSegPrefix_f0 (noSegPrefix_cons hr.noSegPrefix noSegPrefix_nil)),
      scanContext_lock_cons,
      scanContext_rex _ _ hr]
  have hstep := cmpxchg8b_lock_m64_step s h [r.prefixByte, 0xF0, rex]
    (scanPrefix_seg_cons r (scanPrefix_lock_cons (by simpa using hr.scanPrefix))) (by simp)
    (by rw [hsc]; rfl) (by rw [hsc]; exact hrex.rex_w s.DS)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl) am hv
    (by rw [hsc]; exact (AddrContext.rex _ _ am hx hb).withLock.withSeg hseg)
    hcode.bytesAt hlow (by rw [hsc, segAddr_withSeg]; exact ⟨hread.low, hread.mem, htables⟩) (by rw [hsc, segAddr_withSeg]; exact hread.mem)
    (by rw [hsc, segAddr_withSeg]; exact hlk)
  simp only [hsc, segAddr_withSeg, List.length_cons, List.length_nil, Nat.zero_add,
    Nat.reduceAdd] at hstep
  cases c
  · have hne : ¬concat32 ((Operand.reg 2 : Operand 64).read s)
        ((Operand.reg 0 : Operand 64).read s) =
        (Operand.mem (segBase (r.read s) + am.addrAt s (6 + am.tail.length)) : Operand 64).read s :=
      fun h' => (beq_eq_false_iff_ne.mp hc) h'
    simp only [eq_false hne, ↓reduceIte, cmpxchg8bSpec, decide_false] at hstep
    refine ⟨_, hstep, ReadyToStep.afterStep_rmwRegPair h _ _ _ _ _ _ _ _ _ hread.low htables,
      ⟨afterStep_rmwRegPair_rip h _ _ _ _ _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
        AgreesExcept.afterStep_rmwRegPair s _ _ _ _ _ _ _ _ _⟩⟩
    · show Operand.read _ _ = _ ∧ Operand.read _ _ = _ ∧ Operand.read _ _ = _
      refine ⟨Operand.read_afterStep_rmwRegPair_mem (n := 64) s _ (by decide) (by decide) _ _ _ _
        _ _ _ _, ?_, ?_⟩
      · rw [Operand.read_afterStep_rmwRegPair_reg₁ _ _ _ _ _ _ _ _ _ _ (by decide)]
        rfl
      · rw [Operand.read_afterStep_rmwRegPair_reg₂ _ _ _ _ _ _ _ _ _ _ (by decide)]
        rfl
    · exact StatusFlagsOutcome.allows_ofStatusFlags _
  · have heq : concat32 ((Operand.reg 2 : Operand 64).read s)
        ((Operand.reg 0 : Operand 64).read s) =
        (Operand.mem (segBase (r.read s) + am.addrAt s (6 + am.tail.length)) : Operand 64).read s :=
      beq_iff_eq.mp hc
    simp only [eq_true heq, ↓reduceIte, cmpxchg8bSpec, decide_true] at hstep
    have hsub : ∀ x ∈ [Component.mem (segBase (r.read s) + am.addrAt s (6 + am.tail.length)) (64 / 8), .flags, .rip],
        x ∈ [Component.mem (segBase (r.read s) + am.addrAt s (6 + am.tail.length)) (64 / 8), .reg 2, .reg 0, .flags,
          .rip] := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> simp
    refine ⟨_, hstep, ReadyToStep.afterStep_rmw h _ _ _ _ _ hread.low htables,
      ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
        (AgreesExcept.afterStep_rmw s _ _ _ _ _).mono hsub⟩⟩
    · show Operand.read _ _ = _ ∧ Operand.read _ _ = _ ∧ Operand.read _ _ = _
      exact ⟨Operand.read_afterStep_rmw (n := 64) s _ (by decide) (by decide) _ _ _ _,
          (AgreesExcept.afterStep_rmw s _ _ _ _ _).read (by simp),
          (AgreesExcept.afterStep_rmw s _ _ _ _ _).read (by simp)⟩
    · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem cmpxchg8b_lock_m64_rex_seg_triple_of_bytes [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (c : Bool) :
    Triple (fun s => SegLockedRmwPre p r base am 8 (6 + am.tail.length) s ∧
      (concat32 ((Operand.reg 2 : Operand 64).read s) ((Operand.reg 0 : Operand 64).read s) ==
        (Operand.mem (base + am.addr s (p + BitVec.ofNat 64 (6 + am.tail.length))) :
          Operand 64).read s) = c)
      (codeRange p (r.prefixByte :: 0xF0 :: rex :: 0x0F :: 0xC7 :: am.modrm 1 :: am.tail))
      (Effect.post (cmpxchg8bM64SegEffect p (6 + am.tail.length) base am c)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [cmpxchg8bM64SegEffect_components]; exact mem_components_rmwRegPair _ _ _ _) hpre.1.rmw.store.code
    (by simp; omega))
    (cmpxchg8b_lock_m64_rex_seg_effect_step p r base rex hrex am hv hx hb c)

theorem cmpxchg8b_lock_m64_seg_triple [Bindings] (p : BitVec 64) (r : SegReg) (base : BitVec 64)
    (am : AddrMode) (hv : am.Valid) (c : Bool) :
    Triple (fun s => SegLockedRmwPre p r base am 8 (r.prefixByte :: encodeCmpxchg8bLockM64 am).length s ∧
      (concat32 ((Operand.reg 2 : Operand 64).read s) ((Operand.reg 0 : Operand 64).read s) ==
        (Operand.mem (base + am.addr s (p + BitVec.ofNat 64 (r.prefixByte :: encodeCmpxchg8bLockM64 am).length)) :
          Operand 64).read s) = c)
      (codeRange p (r.prefixByte :: encodeCmpxchg8bLockM64 am))
      (Effect.post (cmpxchg8bM64SegEffect p (r.prefixByte :: encodeCmpxchg8bLockM64 am).length base am
        c)) := by
  unfold encodeCmpxchg8bLockM64 encodeCmpxchg8bM64
  split
  · rename_i hc
    obtain ⟨hx, hb⟩ := hc
    have := cmpxchg8b_lock_m64_seg_triple_of_bytes p r base am hv hx hb c
    rwa [show (r.prefixByte :: 0xF0 :: 0x0F :: 0xC7 :: am.modrm 1 :: am.tail).length =
      5 + am.tail.length by simp; omega]
  · obtain ⟨hrex, -, hx, hb⟩ := am.rexByte_false_spec 0
    have := cmpxchg8b_lock_m64_rex_seg_triple_of_bytes p r base _ hrex am hv hx hb c
    rwa [show (r.prefixByte :: 0xF0 :: am.rexByte false 0 :: 0x0F :: 0xC7 :: am.modrm 1 ::
      am.tail).length = 6 + am.tail.length by simp; omega]

theorem cmpxchg8b_lock_m64_a32_effect_step [Bindings] (p : BitVec 64) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (c : Bool) :
    StepEffect (fun s => LockedRmw32Pre p am 8 (5 + am.tail.length) s ∧
      (concat32 ((Operand.reg 2 : Operand 64).read s) ((Operand.reg 0 : Operand 64).read s) ==
        (Operand.mem (am.addr32 s (p + BitVec.ofNat 64 (5 + am.tail.length))) :
          Operand 64).read s) = c)
      (codeRange p (0x67 :: 0xF0 :: 0x0F :: 0xC7 :: am.modrm 1 :: am.tail))
      (cmpxchg8bM64A32Effect p (5 + am.tail.length) am c) := by
  intro s h hcode ⟨hpre, hc⟩
  have hlk := lockedRmw32_lock hpre
  replace hpre := hpre.rmw
  obtain ⟨hread, htables⟩ := rmw32_facts hpre
  obtain ⟨hp, -⟩ := hpre
  subst hp
  have hlow : s.RIP.toNat + (5 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [0x67, 0xF0] =
      withAsz (withLock (scanContext s.DS (PrefixSegments.ofState s) [])) := by
    rw [scanContext_asz_cons, scanContext_lock_cons]
  have hstep := cmpxchg8b_lock_m64_a32_step s h [0x67, 0xF0]
    (scanPrefix_asz_cons (scanPrefix_lock_cons (by simp))) (by simp)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl) am hv
    (by rw [hsc]; exact (AddrContext.legacy _ am hx hb).withLock.toSeg.withAsz)
    hcode.bytesAt hlow (by rw [hsc]; exact ⟨hread.low, hread.mem, htables⟩) (by rw [hsc]; exact hread.mem)
    (by rw [hsc]; exact hlk)
  simp only [hsc] at hstep
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hstep
  rw [show segAddr (withAsz (withLock (scanContext s.DS (PrefixSegments.ofState s) []))) (am.addrAt32 s (5 + am.tail.length)) =
    am.addrAt32 s (5 + am.tail.length) from rfl] at hstep
  cases c
  · have hne : ¬concat32 ((Operand.reg 2 : Operand 64).read s)
        ((Operand.reg 0 : Operand 64).read s) =
        (Operand.mem (am.addrAt32 s (5 + am.tail.length)) : Operand 64).read s :=
      fun h' => (beq_eq_false_iff_ne.mp hc) h'
    simp only [eq_false hne, ↓reduceIte, cmpxchg8bSpec, decide_false] at hstep
    refine ⟨_, hstep, ReadyToStep.afterStep_rmwRegPair h _ _ _ _ _ _ _ _ _ hread.low htables,
      ⟨afterStep_rmwRegPair_rip h _ _ _ _ _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
        AgreesExcept.afterStep_rmwRegPair s _ _ _ _ _ _ _ _ _⟩⟩
    · show Operand.read _ _ = _ ∧ Operand.read _ _ = _ ∧ Operand.read _ _ = _
      refine ⟨Operand.read_afterStep_rmwRegPair_mem (n := 64) s _ (by decide) (by decide) _ _ _ _
        _ _ _ _, ?_, ?_⟩
      · rw [Operand.read_afterStep_rmwRegPair_reg₁ _ _ _ _ _ _ _ _ _ _ (by decide)]
        rfl
      · rw [Operand.read_afterStep_rmwRegPair_reg₂ _ _ _ _ _ _ _ _ _ _ (by decide)]
        rfl
    · exact StatusFlagsOutcome.allows_ofStatusFlags _
  · have heq : concat32 ((Operand.reg 2 : Operand 64).read s)
        ((Operand.reg 0 : Operand 64).read s) =
        (Operand.mem (am.addrAt32 s (5 + am.tail.length)) : Operand 64).read s :=
      beq_iff_eq.mp hc
    simp only [eq_true heq, ↓reduceIte, cmpxchg8bSpec, decide_true] at hstep
    have hsub : ∀ x ∈ [Component.mem (am.addrAt32 s (5 + am.tail.length)) (64 / 8), .flags, .rip],
        x ∈ [Component.mem (am.addrAt32 s (5 + am.tail.length)) (64 / 8), .reg 2, .reg 0, .flags,
          .rip] := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> simp
    refine ⟨_, hstep, ReadyToStep.afterStep_rmw h _ _ _ _ _ hread.low htables,
      ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
        (AgreesExcept.afterStep_rmw s _ _ _ _ _).mono hsub⟩⟩
    · show Operand.read _ _ = _ ∧ Operand.read _ _ = _ ∧ Operand.read _ _ = _
      exact ⟨Operand.read_afterStep_rmw (n := 64) s _ (by decide) (by decide) _ _ _ _,
          (AgreesExcept.afterStep_rmw s _ _ _ _ _).read (by simp),
          (AgreesExcept.afterStep_rmw s _ _ _ _ _).read (by simp)⟩
    · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem cmpxchg8b_lock_m64_a32_triple_of_bytes [Bindings] (p : BitVec 64) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (c : Bool) :
    Triple (fun s => LockedRmw32Pre p am 8 (5 + am.tail.length) s ∧
      (concat32 ((Operand.reg 2 : Operand 64).read s) ((Operand.reg 0 : Operand 64).read s) ==
        (Operand.mem (am.addr32 s (p + BitVec.ofNat 64 (5 + am.tail.length))) :
          Operand 64).read s) = c)
      (codeRange p (0x67 :: 0xF0 :: 0x0F :: 0xC7 :: am.modrm 1 :: am.tail))
      (Effect.post (cmpxchg8bM64A32Effect p (5 + am.tail.length) am c)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [cmpxchg8bM64A32Effect_components]; exact mem_components_rmwRegPair _ _ _ _) hpre.1.rmw.code
    (by simp; omega))
    (cmpxchg8b_lock_m64_a32_effect_step p am hv hx hb c)

theorem cmpxchg8b_lock_m64_rex_a32_effect_step [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (c : Bool) :
    StepEffect (fun s => LockedRmw32Pre p am 8 (6 + am.tail.length) s ∧
      (concat32 ((Operand.reg 2 : Operand 64).read s) ((Operand.reg 0 : Operand 64).read s) ==
        (Operand.mem (am.addr32 s (p + BitVec.ofNat 64 (6 + am.tail.length))) :
          Operand 64).read s) = c)
      (codeRange p (0x67 :: 0xF0 :: rex :: 0x0F :: 0xC7 :: am.modrm 1 :: am.tail))
      (cmpxchg8bM64A32Effect p (6 + am.tail.length) am c) := by
  have hr := hrex.rexPrefix
  intro s h hcode ⟨hpre, hc⟩
  have hlk := lockedRmw32_lock hpre
  replace hpre := hpre.rmw
  obtain ⟨hread, htables⟩ := rmw32_facts hpre
  obtain ⟨hp, -⟩ := hpre
  subst hp
  have hlow : s.RIP.toNat + (6 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [0x67, 0xF0, rex] =
      withAsz (withLock (rexContext s.DS rex.toBitVec)) := by
    rw [scanContext_asz_cons, scanContext_lock_cons, scanContext_rex _ _ hr]
  have hstep := cmpxchg8b_lock_m64_a32_step s h [0x67, 0xF0, rex]
    (scanPrefix_asz_cons (scanPrefix_lock_cons (by simpa using hr.scanPrefix))) (by simp)
    (by rw [hsc]; rfl) (by rw [hsc]; exact hrex.rex_w s.DS)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl) am hv
    (by rw [hsc]; exact (AddrContext.rex _ _ am hx hb).withLock.toSeg.withAsz)
    hcode.bytesAt hlow (by rw [hsc]; exact ⟨hread.low, hread.mem, htables⟩) (by rw [hsc]; exact hread.mem)
    (by rw [hsc]; exact hlk)
  simp only [hsc] at hstep
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hstep
  rw [show segAddr (withAsz (withLock (rexContext s.DS rex.toBitVec))) (am.addrAt32 s (6 + am.tail.length)) =
    am.addrAt32 s (6 + am.tail.length) from rfl] at hstep
  cases c
  · have hne : ¬concat32 ((Operand.reg 2 : Operand 64).read s)
        ((Operand.reg 0 : Operand 64).read s) =
        (Operand.mem (am.addrAt32 s (6 + am.tail.length)) : Operand 64).read s :=
      fun h' => (beq_eq_false_iff_ne.mp hc) h'
    simp only [eq_false hne, ↓reduceIte, cmpxchg8bSpec, decide_false] at hstep
    refine ⟨_, hstep, ReadyToStep.afterStep_rmwRegPair h _ _ _ _ _ _ _ _ _ hread.low htables,
      ⟨afterStep_rmwRegPair_rip h _ _ _ _ _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
        AgreesExcept.afterStep_rmwRegPair s _ _ _ _ _ _ _ _ _⟩⟩
    · show Operand.read _ _ = _ ∧ Operand.read _ _ = _ ∧ Operand.read _ _ = _
      refine ⟨Operand.read_afterStep_rmwRegPair_mem (n := 64) s _ (by decide) (by decide) _ _ _ _
        _ _ _ _, ?_, ?_⟩
      · rw [Operand.read_afterStep_rmwRegPair_reg₁ _ _ _ _ _ _ _ _ _ _ (by decide)]
        rfl
      · rw [Operand.read_afterStep_rmwRegPair_reg₂ _ _ _ _ _ _ _ _ _ _ (by decide)]
        rfl
    · exact StatusFlagsOutcome.allows_ofStatusFlags _
  · have heq : concat32 ((Operand.reg 2 : Operand 64).read s)
        ((Operand.reg 0 : Operand 64).read s) =
        (Operand.mem (am.addrAt32 s (6 + am.tail.length)) : Operand 64).read s :=
      beq_iff_eq.mp hc
    simp only [eq_true heq, ↓reduceIte, cmpxchg8bSpec, decide_true] at hstep
    have hsub : ∀ x ∈ [Component.mem (am.addrAt32 s (6 + am.tail.length)) (64 / 8), .flags, .rip],
        x ∈ [Component.mem (am.addrAt32 s (6 + am.tail.length)) (64 / 8), .reg 2, .reg 0, .flags,
          .rip] := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> simp
    refine ⟨_, hstep, ReadyToStep.afterStep_rmw h _ _ _ _ _ hread.low htables,
      ⟨afterStep_rmw_rip h _ _ _ _ _, ?_, StatusFlagsOutcome.allows_store ?_ _,
        (AgreesExcept.afterStep_rmw s _ _ _ _ _).mono hsub⟩⟩
    · show Operand.read _ _ = _ ∧ Operand.read _ _ = _ ∧ Operand.read _ _ = _
      exact ⟨Operand.read_afterStep_rmw (n := 64) s _ (by decide) (by decide) _ _ _ _,
          (AgreesExcept.afterStep_rmw s _ _ _ _ _).read (by simp),
          (AgreesExcept.afterStep_rmw s _ _ _ _ _).read (by simp)⟩
    · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem cmpxchg8b_lock_m64_rex_a32_triple_of_bytes [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (c : Bool) :
    Triple (fun s => LockedRmw32Pre p am 8 (6 + am.tail.length) s ∧
      (concat32 ((Operand.reg 2 : Operand 64).read s) ((Operand.reg 0 : Operand 64).read s) ==
        (Operand.mem (am.addr32 s (p + BitVec.ofNat 64 (6 + am.tail.length))) :
          Operand 64).read s) = c)
      (codeRange p (0x67 :: 0xF0 :: rex :: 0x0F :: 0xC7 :: am.modrm 1 :: am.tail))
      (Effect.post (cmpxchg8bM64A32Effect p (6 + am.tail.length) am c)) :=
  Triple.of_effect (fun s hpre => Effect.avoids_of_mem
    (by rw [cmpxchg8bM64A32Effect_components]; exact mem_components_rmwRegPair _ _ _ _) hpre.1.rmw.code
    (by simp; omega))
    (cmpxchg8b_lock_m64_rex_a32_effect_step p rex hrex am hv hx hb c)

theorem cmpxchg8b_lock_m64_a32_triple [Bindings] (p : BitVec 64) (am : AddrMode) (hv : am.Valid)
    (c : Bool) :
    Triple (fun s => LockedRmw32Pre p am 8 (0x67 :: encodeCmpxchg8bLockM64 am).length s ∧
      (concat32 ((Operand.reg 2 : Operand 64).read s) ((Operand.reg 0 : Operand 64).read s) ==
        (Operand.mem (am.addr32 s (p + BitVec.ofNat 64 (0x67 :: encodeCmpxchg8bLockM64 am).length)) :
          Operand 64).read s) = c)
      (codeRange p (0x67 :: encodeCmpxchg8bLockM64 am))
      (Effect.post (cmpxchg8bM64A32Effect p (0x67 :: encodeCmpxchg8bLockM64 am).length am c)) := by
  unfold encodeCmpxchg8bLockM64 encodeCmpxchg8bM64
  split
  · rename_i hc
    obtain ⟨hx, hb⟩ := hc
    have := cmpxchg8b_lock_m64_a32_triple_of_bytes p am hv hx hb c
    rwa [show (0x67 :: 0xF0 :: 0x0F :: 0xC7 :: am.modrm 1 :: am.tail).length =
      5 + am.tail.length by simp; omega]
  · obtain ⟨hrex, -, hx, hb⟩ := am.rexByte_false_spec 0
    have := cmpxchg8b_lock_m64_rex_a32_triple_of_bytes p _ hrex am hv hx hb c
    rwa [show (0x67 :: 0xF0 :: am.rexByte false 0 :: 0x0F :: 0xC7 :: am.modrm 1 ::
      am.tail).length = 6 + am.tail.length by simp; omega]

end X86Proofs
