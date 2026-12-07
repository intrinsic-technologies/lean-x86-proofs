import X86Proofs.Instructions.Movups.Generated.MX.Step
import X86Proofs.Instructions.Movups.Generated.MX.Encode
import X86Proofs.Program.Effect
import X86Proofs.Program.Compose

namespace X86Proofs

open X86 X86.Machine X86.UserProcess

variable {σ : Type} [PhysicalMemory σ]
  [translation : X86.Helpers.Translate_Linear_To_Physical.Semantics σ]
  [events : X86.Helpers.Handle_Vectored_Event.Semantics σ]

def movupsM128XmmEffect {τ : Type} [PhysicalMemory τ] (p : BitVec 64) (len : Nat) (src : BitVec 5)
    (am : AddrMode) : X86.State τ → Effect :=
  storeEffect p len (fun s => am.addr s (p + BitVec.ofNat 64 len))
    fun s => ((Operand.xmm src : Operand 128).read s)

@[simp] theorem movupsM128XmmEffect_components {τ : Type} [PhysicalMemory τ] (p : BitVec 64) (len : Nat)
    (src : BitVec 5) (am : AddrMode) (s : X86.State τ) : (movupsM128XmmEffect p len src am s).components =
      [.mem (am.addr s (p + BitVec.ofNat 64 len)) 16, .rip] := by
  simp [movupsM128XmmEffect]

def movupsM128XmmSegEffect (p : BitVec 64) (len : Nat) (base : BitVec 64) (src : BitVec 5)
    (am : AddrMode) : RamState → Effect :=
  storeEffect p len (fun s => base + am.addr s (p + BitVec.ofNat 64 len))
    fun s => ((Operand.xmm src : Operand 128).read s)

@[simp] theorem movupsM128XmmSegEffect_components (p : BitVec 64) (len : Nat) (base : BitVec 64)
    (src : BitVec 5) (am : AddrMode) (s : RamState) :
    (movupsM128XmmSegEffect p len base src am s).components =
      [.mem (base + am.addr s (p + BitVec.ofNat 64 len)) 16, .rip] := by
  simp [movupsM128XmmSegEffect]

def movupsM128XmmA32Effect (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    RamState → Effect :=
  storeEffect p len (fun s => am.addr32 s (p + BitVec.ofNat 64 len))
    fun s => ((Operand.xmm src : Operand 128).read s)

@[simp] theorem movupsM128XmmA32Effect_components (p : BitVec 64) (len : Nat) (src : BitVec 5)
    (am : AddrMode) (s : RamState) : (movupsM128XmmA32Effect p len src am s).components =
      [.mem (am.addr32 s (p + BitVec.ofNat 64 len)) 16, .rip] := by
  simp [movupsM128XmmA32Effect]
theorem movups_m128_xmm_effect_step [Bindings] (p : BitVec 64) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
    StepEffect
      (SseStoreNPre p (3 + am.tail.length)
        (fun s => am.addr s (p + BitVec.ofNat 64 (3 + am.tail.length))) 16)
      (codeRange p (0x0F :: 0x11 :: am.modrm reg :: am.tail))
      (movupsM128XmmEffect p (3 + am.tail.length)
        (gprNumber 0 0 reg) am) := by
  refine StepEffect.of_store_pre (n := 128) (by decide) (by decide) _ _
    (fun _ hpre => hpre.store) fun s h hcode hpre => ?_
  have hp := hpre.store.rip
  subst hp
  have hlow : s.RIP.toNat + (3 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hstep := movups_m128_xmm_step s h hpre.sse hpre.sse.feature []
    (by simp) (by simp)
    rfl rfl rfl
    rfl rfl
    reg am hv (AddrContext.legacy _ am hx hb).toSeg
    hcode.bytesAt hlow hpre.store.write
  dsimp only at hstep
  have hsrc : gprNumber (scanContext s.DS (PrefixSegments.ofState s) []).rex_r4
      (scanContext s.DS (PrefixSegments.ofState s) []).rex_r3 reg = (gprNumber 0 0 reg) := rfl
  rw [hsrc] at hstep
  exact hstep

theorem movups_m128_xmm_triple_of_bytes [Bindings]
    (p : BitVec 64) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
    Triple
      (SseStoreNPre p (3 + am.tail.length)
        (fun s => am.addr s (p + BitVec.ofNat 64 (3 + am.tail.length))) 16)
      (codeRange p (0x0F :: 0x11 :: am.modrm reg :: am.tail))
      (Effect.post (movupsM128XmmEffect p (3 + am.tail.length)
        (gprNumber 0 0 reg) am)) :=
  Triple.of_effect (fun _ hpre => storeEffect_avoids (by simp; omega) _ _ hpre.store)
    (movups_m128_xmm_effect_step p reg am hv hx hb)

theorem movups_m128_xmm_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
    StepEffect (σ := σ)
      (DataSseStorePre p (fun s => am.addr s (p + BitVec.ofNat 64 (3 + am.tail.length))) 16)
      (codeRange p (0x0F :: 0x11 :: am.modrm reg :: am.tail))
      (movupsM128XmmEffect p (3 + am.tail.length)
        (gprNumber 0 0 reg) am) :=
  StepEffect.of_store_data (n := 128) (by decide) (by decide) _ _
    (fun _ h => ⟨h.rip, h.write⟩) fun s h hcode hpre => by
    have hp := hpre.rip
    subst hp
    have hlow : s.RIP.toNat + (3 + am.tail.length) ≤ memoryLimit σ := by
      have := am.tail_length_le
      have := hcode.below (by simp) (by simp; omega)
      simp only [List.length_cons] at this
      omega
    have hstep := movups_m128_xmm_step_data s h hpre.sse hpre.sse.feature []
      (by simp) (by simp)
      rfl rfl rfl
      rfl rfl
      reg am hv (AddrContext.legacy _ am hx hb)
      hcode.bytesAt hlow hpre.write
    dsimp only at hstep
    have hsrc : gprNumber (scanContext s.DS (PrefixSegments.ofState s) []).rex_r4
        (scanContext s.DS (PrefixSegments.ofState s) []).rex_r3 reg = (gprNumber 0 0 reg) := rfl
    rw [hsrc] at hstep
    exact hstep

theorem movups_m128_xmm_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
    StepExact (σ := σ)
      (DataSseStorePre p (fun s => am.addr s (p + BitVec.ofNat 64 (3 + am.tail.length))) 16)
      (codeRange p (0x0F :: 0x11 :: am.modrm reg :: am.tail))
      (movupsM128XmmEffect p (3 + am.tail.length)
        (gprNumber 0 0 reg) am) :=
  StepExact.of_store_data _ _ fun s h hcode hpre => by
    have hp := hpre.rip
    subst hp
    have hlow : s.RIP.toNat + (3 + am.tail.length) ≤ memoryLimit σ := by
      have := am.tail_length_le
      have := hcode.below (by simp) (by simp; omega)
      simp only [List.length_cons] at this
      omega
    have hstep := movups_m128_xmm_step_data s h hpre.sse hpre.sse.feature []
      (by simp) (by simp)
      rfl rfl rfl
      rfl rfl
      reg am hv (AddrContext.legacy _ am hx hb)
      hcode.bytesAt hlow hpre.write
    dsimp only at hstep
    have hsrc : gprNumber (scanContext s.DS (PrefixSegments.ofState s) []).rex_r4
        (scanContext s.DS (PrefixSegments.ofState s) []).rex_r3 reg = (gprNumber 0 0 reg) := rfl
    rw [hsrc] at hstep
    exact hstep
theorem movups_m128_xmm_rex_effect_step [Bindings] (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepEffect
      (SseStoreNPre p (4 + am.tail.length)
        (fun s => am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length))) 16)
      (codeRange p (rex :: 0x0F :: 0x11 :: am.modrm reg :: am.tail))
      (movupsM128XmmEffect p (4 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am) := by
  refine StepEffect.of_store_pre (n := 128) (by decide) (by decide) _ _
    (fun _ hpre => hpre.store) fun s h hcode hpre => ?_
  have hp := hpre.store.rip
  subst hp
  have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hc := scanContext_rex s.DS (PrefixSegments.ofState s) hr
  have hstep := movups_m128_xmm_step s h hpre.sse hpre.sse.feature [rex]
    (by simpa using hr.scanPrefix) (by simp)
    (by rw [hc]; rfl) (by rw [hc]; rfl) (by rw [hc]; rfl)
    (by rw [hc]; rfl) (by rw [hc]; rfl)
    reg am hv (by rw [hc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    hcode.bytesAt hlow (by rw [hc]; exact hpre.store.write)
  simp only [hc] at hstep
  have hsrc : gprNumber (rexContext s.DS rex.toBitVec).rex_r4
      (rexContext s.DS rex.toBitVec).rex_r3 reg = (gprNumber 0 (rexR rex.toBitVec) reg) := rfl
  rw [hsrc] at hstep
  exact hstep

theorem movups_m128_xmm_rex_triple_of_bytes [Bindings]
    (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Triple
      (SseStoreNPre p (4 + am.tail.length)
        (fun s => am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length))) 16)
      (codeRange p (rex :: 0x0F :: 0x11 :: am.modrm reg :: am.tail))
      (Effect.post (movupsM128XmmEffect p (4 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am)) :=
  Triple.of_effect (fun _ hpre => storeEffect_avoids (by simp; omega) _ _ hpre.store)
    (movups_m128_xmm_rex_effect_step p rex hr reg am hv hx hb)

theorem movups_m128_xmm_rex_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepEffect (σ := σ)
      (DataSseStorePre p (fun s => am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length))) 16)
      (codeRange p (rex :: 0x0F :: 0x11 :: am.modrm reg :: am.tail))
      (movupsM128XmmEffect p (4 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am) :=
  StepEffect.of_store_data (n := 128) (by decide) (by decide) _ _
    (fun _ h => ⟨h.rip, h.write⟩) fun s h hcode hpre => by
    have hc := scanContext_rex s.DS (PrefixSegments.ofState s) hr
    have hp := hpre.rip
    subst hp
    have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ memoryLimit σ := by
      have := am.tail_length_le
      have := hcode.below (by simp) (by simp; omega)
      simp only [List.length_cons] at this
      omega
    have hstep := movups_m128_xmm_step_data s h hpre.sse hpre.sse.feature [rex]
      (by simpa using hr.scanPrefix) (by simp)
      (by rw [hc]; rfl) (by rw [hc]; rfl) (by rw [hc]; rfl)
      (by rw [hc]; rfl) (by rw [hc]; rfl)
      reg am hv (by rw [hc]; exact AddrContext.rex _ _ am hx hb)
      hcode.bytesAt hlow hpre.write
    dsimp only at hstep
    simp only [hc] at hstep
    have hsrc : gprNumber (rexContext s.DS rex.toBitVec).rex_r4
        (rexContext s.DS rex.toBitVec).rex_r3 reg = (gprNumber 0 (rexR rex.toBitVec) reg) := rfl
    rw [hsrc] at hstep
    exact hstep

theorem movups_m128_xmm_rex_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepExact (σ := σ)
      (DataSseStorePre p (fun s => am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length))) 16)
      (codeRange p (rex :: 0x0F :: 0x11 :: am.modrm reg :: am.tail))
      (movupsM128XmmEffect p (4 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am) :=
  StepExact.of_store_data _ _ fun s h hcode hpre => by
    have hc := scanContext_rex s.DS (PrefixSegments.ofState s) hr
    have hp := hpre.rip
    subst hp
    have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ memoryLimit σ := by
      have := am.tail_length_le
      have := hcode.below (by simp) (by simp; omega)
      simp only [List.length_cons] at this
      omega
    have hstep := movups_m128_xmm_step_data s h hpre.sse hpre.sse.feature [rex]
      (by simpa using hr.scanPrefix) (by simp)
      (by rw [hc]; rfl) (by rw [hc]; rfl) (by rw [hc]; rfl)
      (by rw [hc]; rfl) (by rw [hc]; rfl)
      reg am hv (by rw [hc]; exact AddrContext.rex _ _ am hx hb)
      hcode.bytesAt hlow hpre.write
    dsimp only at hstep
    simp only [hc] at hstep
    have hsrc : gprNumber (rexContext s.DS rex.toBitVec).rex_r4
        (rexContext s.DS rex.toBitVec).rex_r3 reg = (gprNumber 0 (rexR rex.toBitVec) reg) := rfl
    rw [hsrc] at hstep
    exact hstep
theorem movups_m128_xmm_seg_effect_step [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
    StepEffect
      (fun s => SseStoreNPre p (4 + am.tail.length)
        (fun t => base + am.addr t (p + BitVec.ofNat 64 (4 + am.tail.length))) 16 s ∧ r.Ready base s)
      (codeRange p (r.prefixByte :: 0x0F :: 0x11 :: am.modrm reg :: am.tail))
      (movupsM128XmmSegEffect p (4 + am.tail.length) base
        (gprNumber 0 0 reg) am) := by
  refine StepEffect.of_store_pre (n := 128) (by decide) (by decide) _ _
    (fun _ hpre => hpre.1.store) fun s h hcode hpre => ?_
  obtain ⟨hpre, hseg, hbase⟩ := hpre
  have hp := hpre.store.rip
  subst hp hbase
  have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [r.prefixByte] =
      withSeg (scanContext s.DS (PrefixSegments.ofState s) []) (r.select (PrefixSegments.ofState s)) := by
    rw [scanContext_seg_cons _ _ r []
      noSegPrefix_nil]
  have hstep := movups_m128_xmm_step s h hpre.sse hpre.sse.feature [r.prefixByte]
    (scanPrefix_seg_cons r (by simp)) (by simp)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    reg am hv (by rw [hsc]; exact (AddrContext.legacy _ am hx hb).withSeg hseg)
    hcode.bytesAt hlow (by rw [hsc, segAddr_withSeg]; exact hpre.store.write)
  simp only [hsc, segAddr_withSeg] at hstep
  have hsrc : gprNumber (withSeg (scanContext s.DS (PrefixSegments.ofState s) []) (r.select (PrefixSegments.ofState s))).rex_r4
      (withSeg (scanContext s.DS (PrefixSegments.ofState s) []) (r.select (PrefixSegments.ofState s))).rex_r3 reg = (gprNumber 0 0 reg) := rfl
  rw [hsrc] at hstep
  exact hstep

theorem movups_m128_xmm_seg_triple_of_bytes [Bindings]
    (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
    Triple
      (fun s => SseStoreNPre p (4 + am.tail.length)
        (fun t => base + am.addr t (p + BitVec.ofNat 64 (4 + am.tail.length))) 16 s ∧ r.Ready base s)
      (codeRange p (r.prefixByte :: 0x0F :: 0x11 :: am.modrm reg :: am.tail))
      (Effect.post (movupsM128XmmSegEffect p (4 + am.tail.length) base
        (gprNumber 0 0 reg) am)) :=
  Triple.of_effect (fun _ hpre => storeEffect_avoids (by simp; omega) _ _ hpre.1.store)
    (movups_m128_xmm_seg_effect_step p r base reg am hv hx hb)
theorem movups_m128_xmm_rex_seg_effect_step [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepEffect
      (fun s => SseStoreNPre p (5 + am.tail.length)
        (fun t => base + am.addr t (p + BitVec.ofNat 64 (5 + am.tail.length))) 16 s ∧ r.Ready base s)
      (codeRange p (r.prefixByte :: rex :: 0x0F :: 0x11 :: am.modrm reg :: am.tail))
      (movupsM128XmmSegEffect p (5 + am.tail.length) base
        (gprNumber 0 (rexR rex.toBitVec) reg) am) := by
  refine StepEffect.of_store_pre (n := 128) (by decide) (by decide) _ _
    (fun _ hpre => hpre.1.store) fun s h hcode hpre => ?_
  obtain ⟨hpre, hseg, hbase⟩ := hpre
  have hp := hpre.store.rip
  subst hp hbase
  have hlow : s.RIP.toNat + (5 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [r.prefixByte, rex] =
      withSeg (rexContext s.DS rex.toBitVec) (r.select (PrefixSegments.ofState s)) := by
    rw [scanContext_seg_cons _ _ r [rex]
      (noSegPrefix_cons hr.noSegPrefix noSegPrefix_nil), scanContext_rex s.DS (PrefixSegments.ofState s) hr]
  have hstep := movups_m128_xmm_step s h hpre.sse hpre.sse.feature [r.prefixByte, rex]
    (scanPrefix_seg_cons r (by simpa using hr.scanPrefix)) (by simp)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    reg am hv (by rw [hsc]; exact (AddrContext.rex _ _ am hx hb).withSeg hseg)
    hcode.bytesAt hlow (by rw [hsc, segAddr_withSeg]; exact hpre.store.write)
  simp only [hsc, segAddr_withSeg] at hstep
  have hsrc : gprNumber (withSeg (rexContext s.DS rex.toBitVec) (r.select (PrefixSegments.ofState s))).rex_r4
      (withSeg (rexContext s.DS rex.toBitVec) (r.select (PrefixSegments.ofState s))).rex_r3 reg = (gprNumber 0 (rexR rex.toBitVec) reg) := rfl
  rw [hsrc] at hstep
  exact hstep

theorem movups_m128_xmm_rex_seg_triple_of_bytes [Bindings]
    (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Triple
      (fun s => SseStoreNPre p (5 + am.tail.length)
        (fun t => base + am.addr t (p + BitVec.ofNat 64 (5 + am.tail.length))) 16 s ∧ r.Ready base s)
      (codeRange p (r.prefixByte :: rex :: 0x0F :: 0x11 :: am.modrm reg :: am.tail))
      (Effect.post (movupsM128XmmSegEffect p (5 + am.tail.length) base
        (gprNumber 0 (rexR rex.toBitVec) reg) am)) :=
  Triple.of_effect (fun _ hpre => storeEffect_avoids (by simp; omega) _ _ hpre.1.store)
    (movups_m128_xmm_rex_seg_effect_step p r base rex hr reg am hv hx hb)
theorem movups_m128_xmm_a32_effect_step [Bindings] (p : BitVec 64) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
    StepEffect
      (SseStoreNPre p (4 + am.tail.length)
        (fun s => am.addr32 s (p + BitVec.ofNat 64 (4 + am.tail.length))) 16)
      (codeRange p (0x67 :: 0x0F :: 0x11 :: am.modrm reg :: am.tail))
      (movupsM128XmmA32Effect p (4 + am.tail.length)
        (gprNumber 0 0 reg) am) := by
  refine StepEffect.of_store_pre (n := 128) (by decide) (by decide) _ _
    (fun _ hpre => hpre.store) fun s h hcode hpre => ?_
  have hp := hpre.store.rip
  subst hp
  have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [0x67] =
      withAsz (scanContext s.DS (PrefixSegments.ofState s) []) := by
    rw [scanContext_asz_cons]
  have hstep := movups_m128_xmm_a32_step s h hpre.sse hpre.sse.feature [0x67]
    (scanPrefix_asz_cons (by simp)) (by simp)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    reg am hv (by rw [hsc]; exact (AddrContext.legacy _ am hx hb).toSeg.withAsz)
    hcode.bytesAt hlow (by rw [hsc]; exact hpre.store.write)
  simp only [hsc] at hstep
  have hsrc : gprNumber (withAsz (scanContext s.DS (PrefixSegments.ofState s) [])).rex_r4
      (withAsz (scanContext s.DS (PrefixSegments.ofState s) [])).rex_r3 reg = (gprNumber 0 0 reg) := rfl
  rw [hsrc] at hstep
  exact hstep

theorem movups_m128_xmm_a32_triple_of_bytes [Bindings]
    (p : BitVec 64) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
    Triple
      (SseStoreNPre p (4 + am.tail.length)
        (fun s => am.addr32 s (p + BitVec.ofNat 64 (4 + am.tail.length))) 16)
      (codeRange p (0x67 :: 0x0F :: 0x11 :: am.modrm reg :: am.tail))
      (Effect.post (movupsM128XmmA32Effect p (4 + am.tail.length)
        (gprNumber 0 0 reg) am)) :=
  Triple.of_effect (fun _ hpre => storeEffect_avoids (by simp; omega) _ _ hpre.store)
    (movups_m128_xmm_a32_effect_step p reg am hv hx hb)
theorem movups_m128_xmm_rex_a32_effect_step [Bindings] (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepEffect
      (SseStoreNPre p (5 + am.tail.length)
        (fun s => am.addr32 s (p + BitVec.ofNat 64 (5 + am.tail.length))) 16)
      (codeRange p (0x67 :: rex :: 0x0F :: 0x11 :: am.modrm reg :: am.tail))
      (movupsM128XmmA32Effect p (5 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am) := by
  refine StepEffect.of_store_pre (n := 128) (by decide) (by decide) _ _
    (fun _ hpre => hpre.store) fun s h hcode hpre => ?_
  have hp := hpre.store.rip
  subst hp
  have hlow : s.RIP.toNat + (5 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [0x67, rex] =
      withAsz (rexContext s.DS rex.toBitVec) := by
    rw [scanContext_asz_cons, scanContext_rex s.DS (PrefixSegments.ofState s) hr]
  have hstep := movups_m128_xmm_a32_step s h hpre.sse hpre.sse.feature [0x67, rex]
    (scanPrefix_asz_cons (by simpa using hr.scanPrefix)) (by simp)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    reg am hv (by rw [hsc]; exact (AddrContext.rex _ _ am hx hb).toSeg.withAsz)
    hcode.bytesAt hlow (by rw [hsc]; exact hpre.store.write)
  simp only [hsc] at hstep
  have hsrc : gprNumber (withAsz (rexContext s.DS rex.toBitVec)).rex_r4
      (withAsz (rexContext s.DS rex.toBitVec)).rex_r3 reg = (gprNumber 0 (rexR rex.toBitVec) reg) := rfl
  rw [hsrc] at hstep
  exact hstep

theorem movups_m128_xmm_rex_a32_triple_of_bytes [Bindings]
    (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Triple
      (SseStoreNPre p (5 + am.tail.length)
        (fun s => am.addr32 s (p + BitVec.ofNat 64 (5 + am.tail.length))) 16)
      (codeRange p (0x67 :: rex :: 0x0F :: 0x11 :: am.modrm reg :: am.tail))
      (Effect.post (movupsM128XmmA32Effect p (5 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am)) :=
  Triple.of_effect (fun _ hpre => storeEffect_avoids (by simp; omega) _ _ hpre.store)
    (movups_m128_xmm_rex_a32_effect_step p rex hr reg am hv hx hb)

theorem movups_m128_xmm_triple [Bindings] (p : BitVec 64) (src : BitVec 4) (am : AddrMode)
    (hv : am.Valid) :
    Triple
      (SseStoreNPre p (encodeMovupsM128Xmm src am).length
        (fun s => am.addr s (p + BitVec.ofNat 64 (encodeMovupsM128Xmm src am).length)) 16)
      (codeRange p (encodeMovupsM128Xmm src am))
      (Effect.post (movupsM128XmmEffect p (encodeMovupsM128Xmm src am).length
        (src.setWidth 5) am)) := by
  unfold encodeMovupsM128Xmm
  rcases encodeSseMem_spec 0x11 src am with ⟨hbytes, hx, hb, hreg⟩ | hbytes
  · have hl : (0x0F :: 0x11 :: am.modrm (regLow src) :: am.tail :
        List UInt8).length = 3 + am.tail.length := by simp; omega
    rw [hbytes, ← hreg, hl]
    exact movups_m128_xmm_triple_of_bytes p (regLow src) am hv hx hb
  · obtain ⟨hrex, hr, hx, hb⟩ := am.rexByte_false_spec src
    have := movups_m128_xmm_rex_triple_of_bytes p _ hrex.rexPrefix (regLow src) am hv hx hb
    rw [hr, gprNumber_reg] at this
    have hl : (am.rexByte false src :: 0x0F :: 0x11 :: am.modrm (regLow src) ::
        am.tail).length = 4 + am.tail.length := by simp; omega
    rw [hbytes, hl]
    exact this

theorem movups_m128_xmm_seg_triple [Bindings] (p : BitVec 64) (r : SegReg) (base : BitVec 64)
    (src : BitVec 4) (am : AddrMode) (hv : am.Valid) :
    Triple
      (fun s => SseStoreNPre p (r.prefixByte :: encodeMovupsM128Xmm src am).length
        (fun t => base + am.addr t (p + BitVec.ofNat 64 (r.prefixByte :: encodeMovupsM128Xmm src am).length)) 16 s ∧ r.Ready base s)
      (codeRange p (r.prefixByte :: encodeMovupsM128Xmm src am))
      (Effect.post (movupsM128XmmSegEffect p (r.prefixByte :: encodeMovupsM128Xmm src am).length base
        (src.setWidth 5) am)) := by
  unfold encodeMovupsM128Xmm
  rcases encodeSseMem_spec 0x11 src am with ⟨hbytes, hx, hb, hreg⟩ | hbytes
  · have hl : (r.prefixByte :: 0x0F :: 0x11 :: am.modrm (regLow src) ::
        am.tail : List UInt8).length = 4 + am.tail.length := by simp; omega
    rw [hbytes, ← hreg, hl]
    exact movups_m128_xmm_seg_triple_of_bytes p r base (regLow src) am hv hx hb
  · obtain ⟨hrex, hr, hx, hb⟩ := am.rexByte_false_spec src
    have := movups_m128_xmm_rex_seg_triple_of_bytes p r base _
      hrex.rexPrefix (regLow src) am hv hx hb
    rw [hr, gprNumber_reg] at this
    have hl : (r.prefixByte :: am.rexByte false src :: 0x0F :: 0x11 ::
        am.modrm (regLow src) :: am.tail).length = 5 + am.tail.length := by
      simp; omega
    rw [hbytes, hl]
    exact this

attribute [x86_compose] movupsM128XmmEffect

@[x86_local] theorem movupsM128XmmEffect_local {p : BitVec 64} {len : Nat} {src : BitVec 5}
    {am : AddrMode} {τ : Type} [PhysicalMemory τ] :
    Effect.Local (σ := τ) (movupsM128XmmEffect p len src am) := by
  effect_local [movupsM128XmmEffect, storeEffect]

attribute [x86_compose] movupsM128XmmSegEffect

@[x86_local] theorem movupsM128XmmSegEffect_local {p : BitVec 64} {len : Nat} {base : BitVec 64}
    {src : BitVec 5} {am : AddrMode} :
    Effect.Local (movupsM128XmmSegEffect p len base src am) := by
  effect_local [movupsM128XmmSegEffect, storeEffect]

theorem movups_m128_xmm_a32_triple [Bindings] (p : BitVec 64) (src : BitVec 4) (am : AddrMode)
    (hv : am.Valid) :
    Triple
      (SseStoreNPre p (0x67 :: encodeMovupsM128Xmm src am).length
        (fun s => am.addr32 s (p + BitVec.ofNat 64 (0x67 :: encodeMovupsM128Xmm src am).length)) 16)
      (codeRange p (0x67 :: encodeMovupsM128Xmm src am))
      (Effect.post (movupsM128XmmA32Effect p (0x67 :: encodeMovupsM128Xmm src am).length
        (src.setWidth 5) am)) := by
  unfold encodeMovupsM128Xmm
  rcases encodeSseMem_spec 0x11 src am with ⟨hbytes, hx, hb, hreg⟩ | hbytes
  · have hl : (0x67 :: 0x0F :: 0x11 :: am.modrm (regLow src) ::
        am.tail : List UInt8).length = 4 + am.tail.length := by simp; omega
    rw [hbytes, ← hreg, hl]
    exact movups_m128_xmm_a32_triple_of_bytes p (regLow src) am hv hx hb
  · obtain ⟨hrex, hr, hx, hb⟩ := am.rexByte_false_spec src
    have := movups_m128_xmm_rex_a32_triple_of_bytes p _
      hrex.rexPrefix (regLow src) am hv hx hb
    rw [hr, gprNumber_reg] at this
    have hl : (0x67 :: am.rexByte false src :: 0x0F :: 0x11 ::
        am.modrm (regLow src) :: am.tail).length = 5 + am.tail.length := by
      simp; omega
    rw [hbytes, hl]
    exact this

attribute [x86_compose] movupsM128XmmA32Effect

@[x86_local] theorem movupsM128XmmA32Effect_local {p : BitVec 64} {len : Nat}
    {src : BitVec 5} {am : AddrMode} :
    Effect.Local (movupsM128XmmA32Effect p len src am) := by
  effect_local [movupsM128XmmA32Effect, storeEffect]

end X86Proofs
