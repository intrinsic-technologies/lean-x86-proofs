
import X86Proofs.Instructions.Punpckhqdq.Generated.XM.Step
import X86Proofs.Instructions.Punpckhqdq.Generated.XM.Encode
import X86Proofs.Program.Effect
import X86Proofs.Program.Compose

namespace X86Proofs

open X86 X86.Machine X86.UserProcess

variable {σ : Type} [PhysicalMemory σ]
  [translation : X86.Helpers.Translate_Linear_To_Physical.Semantics σ]
  [events : X86.Helpers.Handle_Vectored_Event.Semantics σ]
def punpckhqdqXmmM128Effect {τ : Type} [PhysicalMemory τ] (p : BitVec 64) (len : Nat) (dst : BitVec 5)
    (am : AddrMode) (s : X86.State τ) : Effect :=
  let a := (Operand.xmm dst : Operand 128).read s
  let b := (Operand.mem (am.addr s (p + BitVec.ofNat 64 len)) : Operand 128).read s
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.xmm dst : Operand 128), punpckhSpec 64 a b⟩] }

@[simp] theorem punpckhqdqXmmM128Effect_components {τ : Type} [PhysicalMemory τ] (p : BitVec 64) (len : Nat)
    (dst : BitVec 5) (am : AddrMode) (s : X86.State τ) :
    (punpckhqdqXmmM128Effect p len dst am s).components = [.xmm dst, .rip] := rfl

def punpckhqdqXmmM128SegEffect (p : BitVec 64) (len : Nat) (base : BitVec 64) (dst : BitVec 5)
    (am : AddrMode) (s : RamState) : Effect :=
  let a := (Operand.xmm dst : Operand 128).read s
  let b := (Operand.mem (base + am.addr s (p + BitVec.ofNat 64 len)) : Operand 128).read s
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.xmm dst : Operand 128), punpckhSpec 64 a b⟩] }

@[simp] theorem punpckhqdqXmmM128SegEffect_components (p : BitVec 64) (len : Nat) (base : BitVec 64)
    (dst : BitVec 5) (am : AddrMode) (s : RamState) :
    (punpckhqdqXmmM128SegEffect p len base dst am s).components = [.xmm dst, .rip] := rfl

def punpckhqdqXmmM128A32Effect (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode)
    (s : RamState) : Effect :=
  let a := (Operand.xmm dst : Operand 128).read s
  let b := (Operand.mem (am.addr32 s (p + BitVec.ofNat 64 len)) : Operand 128).read s
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.xmm dst : Operand 128), punpckhSpec 64 a b⟩] }

@[simp] theorem punpckhqdqXmmM128A32Effect_components (p : BitVec 64) (len : Nat) (dst : BitVec 5)
    (am : AddrMode) (s : RamState) :
    (punpckhqdqXmmM128A32Effect p len dst am s).components = [.xmm dst, .rip] := rfl

theorem punpckhqdq_xmm_m128_effect_step [Bindings] (p : BitVec 64) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
    StepEffect
      (Sse2AlignedLoadPre p
        (fun s => am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length))))
      (codeRange p (0x66 :: 0x0F :: 0x6D :: am.modrm reg :: am.tail))
      (punpckhqdqXmmM128Effect p (4 + am.tail.length)
        (gprNumber 0 0 reg) am) := by
  rintro s h hcode ⟨⟨⟨hp, hsse, hread⟩, halign⟩, hfeat⟩
  subst hp
  have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hstep := punpckhqdq_xmm_m128_step s h hsse hfeat [0x66]
    (by simpa using scanPrefix_66) (by simp)
    rfl rfl rfl
    rfl rfl rfl
    rfl reg am hv (AddrContext.osz _ am hx hb).toSeg
    hcode.bytesAt hlow halign hread
  dsimp only at hstep
  have hdst : gprNumber (scanContext s.DS (PrefixSegments.ofState s) [0x66]).rex_r4
      (scanContext s.DS (PrefixSegments.ofState s) [0x66]).rex_r3 reg = (gprNumber 0 0 reg) := rfl
  rw [hdst] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_load_xmm h _ _ _ _,
    ⟨afterStep_load_rip h _ _ _ _, ?_, trivial, AgreesExcept.afterStep_load_xmm s _ _ _ _⟩⟩
  show Operand.read _ _ = _
  rw [Operand.read_afterStep_load_xmm]
  simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
  rfl

theorem punpckhqdq_xmm_m128_triple_of_bytes [Bindings]
    (p : BitVec 64) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
    Triple
      (Sse2AlignedLoadPre p
        (fun s => am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length))))
      (codeRange p (0x66 :: 0x0F :: 0x6D :: am.modrm reg :: am.tail))
      (Effect.post (punpckhqdqXmmM128Effect p (4 + am.tail.length)
        (gprNumber 0 0 reg) am)) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [punpckhqdqXmmM128Effect_components]; simp [Component.Covers]) _)
    (punpckhqdq_xmm_m128_effect_step p reg am hv hx hb)

theorem punpckhqdq_xmm_m128_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
    StepEffect (σ := σ)
      (DataSse2AlignedLoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length))))
      (codeRange p (0x66 :: 0x0F :: 0x6D :: am.modrm reg :: am.tail))
      (punpckhqdqXmmM128Effect p (4 + am.tail.length)
        (gprNumber 0 0 reg) am) := by
    intro s h hcode hpre
    have hp := hpre.rip
    subst hp
    have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ memoryLimit σ := by
      have := am.tail_length_le
      have := hcode.below (by simp) (by simp; omega)
      simp only [List.length_cons] at this
      omega
    have hstep := punpckhqdq_xmm_m128_step_data s h hpre.sse hpre.sse2 [0x66]
      (by simpa using scanPrefix_66) (by simp)
      rfl rfl rfl
      rfl rfl rfl
      rfl
      reg am hv (AddrContext.osz _ am hx hb)
      hcode.bytesAt hlow hpre.aligned hpre.read
    dsimp only at hstep
    have hdst : gprNumber (scanContext s.DS (PrefixSegments.ofState s) [0x66]).rex_r4
        (scanContext s.DS (PrefixSegments.ofState s) [0x66]).rex_r3 reg = (gprNumber 0 0 reg) := rfl
    rw [hdst] at hstep
    refine ⟨_, hstep, ReadyToStep.afterStep_load_xmm h _ _ _ _,
      ⟨afterStep_load_rip h _ _ _ _, ?_, trivial, AgreesExcept.afterStep_load_xmm s _ _ _ _⟩⟩
    show Operand.read _ _ = _
    rw [Operand.read_afterStep_load_xmm]
    simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    rfl

theorem punpckhqdq_xmm_m128_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
    StepExact (σ := σ)
      (DataSse2AlignedLoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length))))
      (codeRange p (0x66 :: 0x0F :: 0x6D :: am.modrm reg :: am.tail))
      (punpckhqdqXmmM128Effect p (4 + am.tail.length)
        (gprNumber 0 0 reg) am) :=
  StepExact.of_keeps (fun s h hcode hpre => by
    have hp := hpre.rip
    subst hp
    have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ memoryLimit σ := by
      have := am.tail_length_le
      have := hcode.below (by simp) (by simp; omega)
      simp only [List.length_cons] at this
      omega
    have hstep := punpckhqdq_xmm_m128_step_data s h hpre.sse hpre.sse2 [0x66]
      (by simpa using scanPrefix_66) (by simp)
      rfl rfl rfl
      rfl rfl rfl
      rfl
      reg am hv (AddrContext.osz _ am hx hb)
      hcode.bytesAt hlow hpre.aligned hpre.read
    dsimp only at hstep
    exact ⟨_, hstep, rfl⟩)
    (fun _ _ => by simp [punpckhqdqXmmM128Effect_components, Component.isMem])

theorem punpckhqdq_xmm_m128_rex_effect_step [Bindings] (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepEffect
      (Sse2AlignedLoadPre p
        (fun s => am.addr s (p + BitVec.ofNat 64 (5 + am.tail.length))))
      (codeRange p (0x66 :: rex :: 0x0F :: 0x6D :: am.modrm reg :: am.tail))
      (punpckhqdqXmmM128Effect p (5 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am) := by
  rintro s h hcode ⟨⟨⟨hp, hsse, hread⟩, halign⟩, hfeat⟩
  subst hp
  have hlow : s.RIP.toNat + (5 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hc := scanContext_66_rex s.DS (PrefixSegments.ofState s) hr
  have hstep := punpckhqdq_xmm_m128_step s h hsse hfeat [0x66, rex]
    (by simp [scanPrefix_66, hr.scanPrefix]) (by simp)
    (by rw [hc]; rfl) (by rw [hc]; rfl) (by rw [hc]; rfl)
    (by rw [hc]; rfl) (by rw [hc]; rfl) (by rw [hc]; rfl)
    (by rw [hc]; rfl) reg am hv (by rw [hc]; exact (AddrContext.oszRex _ _ am hx hb).toSeg)
    hcode.bytesAt hlow (by rw [hc]; exact halign) (by rw [hc]; exact hread)
  simp only [hc] at hstep
  have hdst : gprNumber (oszRexContext s.DS rex.toBitVec).rex_r4
      (oszRexContext s.DS rex.toBitVec).rex_r3 reg = (gprNumber 0 (rexR rex.toBitVec) reg) := rfl
  rw [hdst] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_load_xmm h _ _ _ _,
    ⟨afterStep_load_rip h _ _ _ _, ?_, trivial, AgreesExcept.afterStep_load_xmm s _ _ _ _⟩⟩
  show Operand.read _ _ = _
  rw [Operand.read_afterStep_load_xmm]
  simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
  rfl

theorem punpckhqdq_xmm_m128_rex_triple_of_bytes [Bindings]
    (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Triple
      (Sse2AlignedLoadPre p
        (fun s => am.addr s (p + BitVec.ofNat 64 (5 + am.tail.length))))
      (codeRange p (0x66 :: rex :: 0x0F :: 0x6D :: am.modrm reg :: am.tail))
      (Effect.post (punpckhqdqXmmM128Effect p (5 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am)) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [punpckhqdqXmmM128Effect_components]; simp [Component.Covers]) _)
    (punpckhqdq_xmm_m128_rex_effect_step p rex hr reg am hv hx hb)

theorem punpckhqdq_xmm_m128_rex_effect_step_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepEffect (σ := σ)
      (DataSse2AlignedLoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (5 + am.tail.length))))
      (codeRange p (0x66 :: rex :: 0x0F :: 0x6D :: am.modrm reg :: am.tail))
      (punpckhqdqXmmM128Effect p (5 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am) := by
    intro s h hcode hpre
    have hc := scanContext_66_rex s.DS (PrefixSegments.ofState s) hr
    have hp := hpre.rip
    subst hp
    have hlow : s.RIP.toNat + (5 + am.tail.length) ≤ memoryLimit σ := by
      have := am.tail_length_le
      have := hcode.below (by simp) (by simp; omega)
      simp only [List.length_cons] at this
      omega
    have hstep := punpckhqdq_xmm_m128_step_data s h hpre.sse hpre.sse2 [0x66, rex]
      (by simp [scanPrefix_66, hr.scanPrefix]) (by simp)
      (by rw [hc]; rfl) (by rw [hc]; rfl) (by rw [hc]; rfl)
      (by rw [hc]; rfl) (by rw [hc]; rfl) (by rw [hc]; rfl)
      (by rw [hc]; rfl)
      reg am hv (by rw [hc]; exact AddrContext.oszRex _ _ am hx hb)
      hcode.bytesAt hlow hpre.aligned hpre.read
    dsimp only at hstep
    simp only [hc] at hstep
    have hdst : gprNumber (oszRexContext s.DS rex.toBitVec).rex_r4
        (oszRexContext s.DS rex.toBitVec).rex_r3 reg = (gprNumber 0 (rexR rex.toBitVec) reg) := rfl
    rw [hdst] at hstep
    refine ⟨_, hstep, ReadyToStep.afterStep_load_xmm h _ _ _ _,
      ⟨afterStep_load_rip h _ _ _ _, ?_, trivial, AgreesExcept.afterStep_load_xmm s _ _ _ _⟩⟩
    show Operand.read _ _ = _
    rw [Operand.read_afterStep_load_xmm]
    simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
    rfl

theorem punpckhqdq_xmm_m128_rex_effect_exact_data [Bindings] [MemoryModel σ] [DataModel σ]
    (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepExact (σ := σ)
      (DataSse2AlignedLoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 (5 + am.tail.length))))
      (codeRange p (0x66 :: rex :: 0x0F :: 0x6D :: am.modrm reg :: am.tail))
      (punpckhqdqXmmM128Effect p (5 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am) :=
  StepExact.of_keeps (fun s h hcode hpre => by
    have hc := scanContext_66_rex s.DS (PrefixSegments.ofState s) hr
    have hp := hpre.rip
    subst hp
    have hlow : s.RIP.toNat + (5 + am.tail.length) ≤ memoryLimit σ := by
      have := am.tail_length_le
      have := hcode.below (by simp) (by simp; omega)
      simp only [List.length_cons] at this
      omega
    have hstep := punpckhqdq_xmm_m128_step_data s h hpre.sse hpre.sse2 [0x66, rex]
      (by simp [scanPrefix_66, hr.scanPrefix]) (by simp)
      (by rw [hc]; rfl) (by rw [hc]; rfl) (by rw [hc]; rfl)
      (by rw [hc]; rfl) (by rw [hc]; rfl) (by rw [hc]; rfl)
      (by rw [hc]; rfl)
      reg am hv (by rw [hc]; exact AddrContext.oszRex _ _ am hx hb)
      hcode.bytesAt hlow hpre.aligned hpre.read
    dsimp only at hstep
    simp only [hc] at hstep
    exact ⟨_, hstep, rfl⟩)
    (fun _ _ => by simp [punpckhqdqXmmM128Effect_components, Component.isMem])

theorem punpckhqdq_xmm_m128_seg_effect_step [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
    StepEffect
      (fun s => Sse2AlignedLoadPre p
        (fun t => base + am.addr t (p + BitVec.ofNat 64 (5 + am.tail.length))) s ∧ r.Ready base s)
      (codeRange p (r.prefixByte :: 0x66 :: 0x0F :: 0x6D :: am.modrm reg :: am.tail))
      (punpckhqdqXmmM128SegEffect p (5 + am.tail.length) base
        (gprNumber 0 0 reg) am) := by
  rintro s h hcode ⟨⟨⟨⟨hp, hsse, hread⟩, halign⟩, hfeat⟩, hseg, hbase⟩
  subst hp hbase
  have hlow : s.RIP.toNat + (5 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [r.prefixByte, 0x66] =
      withSeg (scanContext s.DS (PrefixSegments.ofState s) [0x66]) (r.select (PrefixSegments.ofState s)) := by
    rw [scanContext_seg_cons _ _ r [0x66]
      (noSegPrefix_cons noSegPrefix_66 noSegPrefix_nil)]
  have hstep := punpckhqdq_xmm_m128_step s h hsse hfeat [r.prefixByte, 0x66]
    (scanPrefix_seg_cons r (by simpa using scanPrefix_66)) (by simp)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg am hv (by rw [hsc]; exact (AddrContext.osz _ am hx hb).withSeg hseg)
    hcode.bytesAt hlow (by rw [hsc, segAddr_withSeg]; exact halign) (by rw [hsc, segAddr_withSeg]; exact hread)
  simp only [hsc, segAddr_withSeg] at hstep
  have hdst : gprNumber (withSeg (scanContext s.DS (PrefixSegments.ofState s) [0x66]) (r.select (PrefixSegments.ofState s))).rex_r4
      (withSeg (scanContext s.DS (PrefixSegments.ofState s) [0x66]) (r.select (PrefixSegments.ofState s))).rex_r3 reg = (gprNumber 0 0 reg) := rfl
  rw [hdst] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_load_xmm h _ _ _ _,
    ⟨afterStep_load_rip h _ _ _ _, ?_, trivial, AgreesExcept.afterStep_load_xmm s _ _ _ _⟩⟩
  show Operand.read _ _ = _
  rw [Operand.read_afterStep_load_xmm]
  simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
  rfl

theorem punpckhqdq_xmm_m128_seg_triple_of_bytes [Bindings]
    (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
    Triple
      (fun s => Sse2AlignedLoadPre p
        (fun t => base + am.addr t (p + BitVec.ofNat 64 (5 + am.tail.length))) s ∧ r.Ready base s)
      (codeRange p (r.prefixByte :: 0x66 :: 0x0F :: 0x6D :: am.modrm reg :: am.tail))
      (Effect.post (punpckhqdqXmmM128SegEffect p (5 + am.tail.length) base
        (gprNumber 0 0 reg) am)) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [punpckhqdqXmmM128SegEffect_components]; simp [Component.Covers]) _)
    (punpckhqdq_xmm_m128_seg_effect_step p r base reg am hv hx hb)

theorem punpckhqdq_xmm_m128_rex_seg_effect_step [Bindings] (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepEffect
      (fun s => Sse2AlignedLoadPre p
        (fun t => base + am.addr t (p + BitVec.ofNat 64 (6 + am.tail.length))) s ∧ r.Ready base s)
      (codeRange p (r.prefixByte :: 0x66 :: rex :: 0x0F :: 0x6D :: am.modrm reg :: am.tail))
      (punpckhqdqXmmM128SegEffect p (6 + am.tail.length) base
        (gprNumber 0 (rexR rex.toBitVec) reg) am) := by
  rintro s h hcode ⟨⟨⟨⟨hp, hsse, hread⟩, halign⟩, hfeat⟩, hseg, hbase⟩
  subst hp hbase
  have hlow : s.RIP.toNat + (6 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [r.prefixByte, 0x66, rex] =
      withSeg (oszRexContext s.DS rex.toBitVec) (r.select (PrefixSegments.ofState s)) := by
    rw [scanContext_seg_cons _ _ r [0x66, rex]
      (noSegPrefix_cons noSegPrefix_66 (noSegPrefix_cons hr.noSegPrefix noSegPrefix_nil)), scanContext_66_rex s.DS (PrefixSegments.ofState s) hr]
  have hstep := punpckhqdq_xmm_m128_step s h hsse hfeat [r.prefixByte, 0x66, rex]
    (scanPrefix_seg_cons r (by simp [scanPrefix_66, hr.scanPrefix])) (by simp)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg am hv (by rw [hsc]; exact (AddrContext.oszRex _ _ am hx hb).withSeg hseg)
    hcode.bytesAt hlow (by rw [hsc, segAddr_withSeg]; exact halign) (by rw [hsc, segAddr_withSeg]; exact hread)
  simp only [hsc, segAddr_withSeg] at hstep
  have hdst : gprNumber (withSeg (oszRexContext s.DS rex.toBitVec) (r.select (PrefixSegments.ofState s))).rex_r4
      (withSeg (oszRexContext s.DS rex.toBitVec) (r.select (PrefixSegments.ofState s))).rex_r3 reg = (gprNumber 0 (rexR rex.toBitVec) reg) := rfl
  rw [hdst] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_load_xmm h _ _ _ _,
    ⟨afterStep_load_rip h _ _ _ _, ?_, trivial, AgreesExcept.afterStep_load_xmm s _ _ _ _⟩⟩
  show Operand.read _ _ = _
  rw [Operand.read_afterStep_load_xmm]
  simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
  rfl

theorem punpckhqdq_xmm_m128_rex_seg_triple_of_bytes [Bindings]
    (p : BitVec 64) (r : SegReg)
    (base : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Triple
      (fun s => Sse2AlignedLoadPre p
        (fun t => base + am.addr t (p + BitVec.ofNat 64 (6 + am.tail.length))) s ∧ r.Ready base s)
      (codeRange p (r.prefixByte :: 0x66 :: rex :: 0x0F :: 0x6D :: am.modrm reg :: am.tail))
      (Effect.post (punpckhqdqXmmM128SegEffect p (6 + am.tail.length) base
        (gprNumber 0 (rexR rex.toBitVec) reg) am)) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [punpckhqdqXmmM128SegEffect_components]; simp [Component.Covers]) _)
    (punpckhqdq_xmm_m128_rex_seg_effect_step p r base rex hr reg am hv hx hb)

theorem punpckhqdq_xmm_m128_a32_effect_step [Bindings] (p : BitVec 64) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
    StepEffect
      (Sse2AlignedLoadPre p
        (fun s => am.addr32 s (p + BitVec.ofNat 64 (5 + am.tail.length))))
      (codeRange p (0x67 :: 0x66 :: 0x0F :: 0x6D :: am.modrm reg :: am.tail))
      (punpckhqdqXmmM128A32Effect p (5 + am.tail.length)
        (gprNumber 0 0 reg) am) := by
  rintro s h hcode ⟨⟨⟨hp, hsse, hread⟩, halign⟩, hfeat⟩
  subst hp
  have hlow : s.RIP.toNat + (5 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [0x67, 0x66] =
      withAsz (scanContext s.DS (PrefixSegments.ofState s) [0x66]) := by
    rw [scanContext_asz_cons]
  have hstep := punpckhqdq_xmm_m128_a32_step s h hsse hfeat [0x67, 0x66]
    (scanPrefix_asz_cons (by simpa using scanPrefix_66)) (by simp)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg am hv (by rw [hsc]; exact (AddrContext.osz _ am hx hb).toSeg.withAsz)
    hcode.bytesAt hlow (by rw [hsc]; exact halign) (by rw [hsc]; exact hread)
  simp only [hsc] at hstep
  have hdst : gprNumber (withAsz (scanContext s.DS (PrefixSegments.ofState s) [0x66])).rex_r4
      (withAsz (scanContext s.DS (PrefixSegments.ofState s) [0x66])).rex_r3 reg = (gprNumber 0 0 reg) := rfl
  rw [hdst] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_load_xmm h _ _ _ _,
    ⟨afterStep_load_rip h _ _ _ _, ?_, trivial, AgreesExcept.afterStep_load_xmm s _ _ _ _⟩⟩
  show Operand.read _ _ = _
  rw [Operand.read_afterStep_load_xmm]
  simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
  rfl

theorem punpckhqdq_xmm_m128_a32_triple_of_bytes [Bindings]
    (p : BitVec 64) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
    Triple
      (Sse2AlignedLoadPre p
        (fun s => am.addr32 s (p + BitVec.ofNat 64 (5 + am.tail.length))))
      (codeRange p (0x67 :: 0x66 :: 0x0F :: 0x6D :: am.modrm reg :: am.tail))
      (Effect.post (punpckhqdqXmmM128A32Effect p (5 + am.tail.length)
        (gprNumber 0 0 reg) am)) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [punpckhqdqXmmM128A32Effect_components]; simp [Component.Covers]) _)
    (punpckhqdq_xmm_m128_a32_effect_step p reg am hv hx hb)

theorem punpckhqdq_xmm_m128_rex_a32_effect_step [Bindings] (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepEffect
      (Sse2AlignedLoadPre p
        (fun s => am.addr32 s (p + BitVec.ofNat 64 (6 + am.tail.length))))
      (codeRange p (0x67 :: 0x66 :: rex :: 0x0F :: 0x6D :: am.modrm reg :: am.tail))
      (punpckhqdqXmmM128A32Effect p (6 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am) := by
  rintro s h hcode ⟨⟨⟨hp, hsse, hread⟩, halign⟩, hfeat⟩
  subst hp
  have hlow : s.RIP.toNat + (6 + am.tail.length) ≤ 2^32 := by
    have := am.tail_length_le
    have := hcode.low (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hsc : scanContext s.DS (PrefixSegments.ofState s) [0x67, 0x66, rex] =
      withAsz (oszRexContext s.DS rex.toBitVec) := by
    rw [scanContext_asz_cons, scanContext_66_rex s.DS (PrefixSegments.ofState s) hr]
  have hstep := punpckhqdq_xmm_m128_a32_step s h hsse hfeat [0x67, 0x66, rex]
    (scanPrefix_asz_cons (by simp [scanPrefix_66, hr.scanPrefix])) (by simp)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) (by rw [hsc]; rfl) (by rw [hsc]; rfl)
    (by rw [hsc]; rfl) reg am hv (by rw [hsc]; exact (AddrContext.oszRex _ _ am hx hb).toSeg.withAsz)
    hcode.bytesAt hlow (by rw [hsc]; exact halign) (by rw [hsc]; exact hread)
  simp only [hsc] at hstep
  have hdst : gprNumber (withAsz (oszRexContext s.DS rex.toBitVec)).rex_r4
      (withAsz (oszRexContext s.DS rex.toBitVec)).rex_r3 reg = (gprNumber 0 (rexR rex.toBitVec) reg) := rfl
  rw [hdst] at hstep
  refine ⟨_, hstep, ReadyToStep.afterStep_load_xmm h _ _ _ _,
    ⟨afterStep_load_rip h _ _ _ _, ?_, trivial, AgreesExcept.afterStep_load_xmm s _ _ _ _⟩⟩
  show Operand.read _ _ = _
  rw [Operand.read_afterStep_load_xmm]
  simp only [Operand.read_afterFetches, Operand.read_beforeFetch]
  rfl

theorem punpckhqdq_xmm_m128_rex_a32_triple_of_bytes [Bindings]
    (p : BitVec 64) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Triple
      (Sse2AlignedLoadPre p
        (fun s => am.addr32 s (p + BitVec.ofNat 64 (6 + am.tail.length))))
      (codeRange p (0x67 :: 0x66 :: rex :: 0x0F :: 0x6D :: am.modrm reg :: am.tail))
      (Effect.post (punpckhqdqXmmM128A32Effect p (6 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am)) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [punpckhqdqXmmM128A32Effect_components]; simp [Component.Covers]) _)
    (punpckhqdq_xmm_m128_rex_a32_effect_step p rex hr reg am hv hx hb)

theorem punpckhqdq_xmm_m128_triple [Bindings] (p : BitVec 64) (dst : BitVec 4) (am : AddrMode)
    (hv : am.Valid) :
    Triple
      (Sse2AlignedLoadPre p
        (fun s => am.addr s (p + BitVec.ofNat 64 (encodePunpckhqdqXmmM128 dst am).length)))
      (codeRange p (encodePunpckhqdqXmmM128 dst am))
      (Effect.post (punpckhqdqXmmM128Effect p (encodePunpckhqdqXmmM128 dst am).length
        (dst.setWidth 5) am)) := by
  unfold encodePunpckhqdqXmmM128
  rcases encodeSseMem_spec 0x6D dst am with ⟨hbytes, hx, hb, hreg⟩ | hbytes
  · have hl : (0x66 :: 0x0F :: 0x6D :: am.modrm (regLow dst) :: am.tail :
        List UInt8).length = 4 + am.tail.length := by simp; omega
    rw [hbytes, ← hreg, hl]
    exact punpckhqdq_xmm_m128_triple_of_bytes p (regLow dst) am hv hx hb
  · obtain ⟨hrex, hr, hx, hb⟩ := am.rexByte_false_spec dst
    have := punpckhqdq_xmm_m128_rex_triple_of_bytes p _ hrex.rexPrefix (regLow dst) am hv hx hb
    rw [hr, gprNumber_reg] at this
    have hl : (0x66 :: am.rexByte false dst :: 0x0F :: 0x6D :: am.modrm (regLow dst) ::
        am.tail).length = 5 + am.tail.length := by simp; omega
    rw [hbytes, hl]
    exact this

theorem punpckhqdq_xmm_m128_seg_triple [Bindings] (p : BitVec 64) (r : SegReg) (base : BitVec 64)
    (dst : BitVec 4) (am : AddrMode) (hv : am.Valid) :
    Triple
      (fun s => Sse2AlignedLoadPre p
        (fun t => base + am.addr t (p + BitVec.ofNat 64 (r.prefixByte :: encodePunpckhqdqXmmM128 dst am).length)) s ∧ r.Ready base s)
      (codeRange p (r.prefixByte :: encodePunpckhqdqXmmM128 dst am))
      (Effect.post (punpckhqdqXmmM128SegEffect p (r.prefixByte :: encodePunpckhqdqXmmM128 dst am).length base
        (dst.setWidth 5) am)) := by
  unfold encodePunpckhqdqXmmM128
  rcases encodeSseMem_spec 0x6D dst am with ⟨hbytes, hx, hb, hreg⟩ | hbytes
  · have hl : (r.prefixByte :: 0x66 :: 0x0F :: 0x6D :: am.modrm (regLow dst) :: am.tail :
        List UInt8).length = 5 + am.tail.length := by simp; omega
    rw [hbytes, ← hreg, hl]
    exact punpckhqdq_xmm_m128_seg_triple_of_bytes p r base (regLow dst) am hv hx hb
  · obtain ⟨hrex, hr, hx, hb⟩ := am.rexByte_false_spec dst
    have := punpckhqdq_xmm_m128_rex_seg_triple_of_bytes p r base _ hrex.rexPrefix (regLow dst) am hv
      hx hb
    rw [hr, gprNumber_reg] at this
    have hl : (r.prefixByte :: 0x66 :: am.rexByte false dst :: 0x0F :: 0x6D ::
        am.modrm (regLow dst) :: am.tail).length = 6 + am.tail.length := by simp; omega
    rw [hbytes, hl]
    exact this

theorem punpckhqdq_xmm_m128_a32_triple [Bindings] (p : BitVec 64) (dst : BitVec 4) (am : AddrMode)
    (hv : am.Valid) :
    Triple
      (Sse2AlignedLoadPre p
        (fun s => am.addr32 s (p + BitVec.ofNat 64 (0x67 :: encodePunpckhqdqXmmM128 dst am).length)))
      (codeRange p (0x67 :: encodePunpckhqdqXmmM128 dst am))
      (Effect.post (punpckhqdqXmmM128A32Effect p (0x67 :: encodePunpckhqdqXmmM128 dst am).length
        (dst.setWidth 5) am)) := by
  unfold encodePunpckhqdqXmmM128
  rcases encodeSseMem_spec 0x6D dst am with ⟨hbytes, hx, hb, hreg⟩ | hbytes
  · have hl : (0x67 :: 0x66 :: 0x0F :: 0x6D :: am.modrm (regLow dst) :: am.tail :
        List UInt8).length = 5 + am.tail.length := by simp; omega
    rw [hbytes, ← hreg, hl]
    exact punpckhqdq_xmm_m128_a32_triple_of_bytes p (regLow dst) am hv hx hb
  · obtain ⟨hrex, hr, hx, hb⟩ := am.rexByte_false_spec dst
    have := punpckhqdq_xmm_m128_rex_a32_triple_of_bytes p _ hrex.rexPrefix (regLow dst) am hv hx hb
    rw [hr, gprNumber_reg] at this
    have hl : (0x67 :: 0x66 :: am.rexByte false dst :: 0x0F :: 0x6D ::
        am.modrm (regLow dst) :: am.tail).length = 6 + am.tail.length := by simp; omega
    rw [hbytes, hl]
    exact this

attribute [x86_compose] punpckhqdqXmmM128Effect

@[x86_local] theorem punpckhqdqXmmM128Effect_local {τ : Type} [PhysicalMemory τ] {p : BitVec 64} {len : Nat} {dst : BitVec 5}
    {am : AddrMode} :
    Effect.Local (σ := τ) (punpckhqdqXmmM128Effect p len dst am) := by
  effect_local [punpckhqdqXmmM128Effect]

attribute [x86_compose] punpckhqdqXmmM128SegEffect

@[x86_local] theorem punpckhqdqXmmM128SegEffect_local {p : BitVec 64} {len : Nat} {base : BitVec 64}
    {dst : BitVec 5} {am : AddrMode} :
    Effect.Local (punpckhqdqXmmM128SegEffect p len base dst am) := by
  effect_local [punpckhqdqXmmM128SegEffect]

attribute [x86_compose] punpckhqdqXmmM128A32Effect

@[x86_local] theorem punpckhqdqXmmM128A32Effect_local {p : BitVec 64} {len : Nat} {dst : BitVec 5}
    {am : AddrMode} :
    Effect.Local (punpckhqdqXmmM128A32Effect p len dst am) := by
  effect_local [punpckhqdqXmmM128A32Effect]

end X86Proofs
