import X86Proofs.Lift.Lemma.Eval
import X86Proofs.Instructions.Movs.RepTriple
import X86Proofs.Instructions.Movs.Generated.Rep.Triple
import X86Proofs.Instructions.Stos.Generated.Rep.Triple

/-!
# Lemmas for `rep` string instructions

What `Lift/Rep.lean` and the effects' footprints use of the library's whole-loop effects of
`rep movsb`, `rep movsd`, `rep movsq`, `rep stosb` and `rep stosq` (`repMovsbEffect`, …):

- each effect reads only RSI, RDI, RCX (and RAX for `stos`) and memory (`<effect>_congr`), so it
  reads only its registers at an instruction state (`<effect>_reads`) and is local
  (`<effect>_local`, by `Effect.Local.of_congr`; `repMovsdEffect_local` and `repMovsqEffect_local`
  are the library's). The written operand's width is a function of RCX, so RCX is rewritten
  everywhere at once;
- with RCX zero the instruction is one step that keeps all but RIP, and its effect holds
  (`rep_<kind>_zero`, by `rep_zero`), whatever its pointers;
- an iteration with more to come keeps RIP (`<Loop>.rip_next`);
- the guard of an `exec` of one is a condition on the store (`RepMovsOk.guard_iff`,
  `RepStosOk.guard_iff`, given the library's precondition as the condition with no code, as
  `RepMovsbPre.iff` states it), and the memory after it the one write (`<effect>_external`).
-/

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

/-! ### What the effects read -/

section Reads

variable {p : BitVec 64} {s t : RamState}

theorem repMovsbEffect_congr (h6 : rsi.read t = rsi.read s) (h7 : rdi.read t = rdi.read s)
    (h1 : rcx.read t = rcx.read s)
    (hm : ∀ a n, (Operand.mem a : Operand n).read t = (Operand.mem a : Operand n).read s) :
    repMovsbEffect p t = repMovsbEffect p s := by
  unfold repMovsbEffect
  rw [h1, h6, h7, hm]

theorem repMovsdEffect_congr (h6 : rsi.read t = rsi.read s) (h7 : rdi.read t = rdi.read s)
    (h1 : rcx.read t = rcx.read s)
    (hm : ∀ a n, (Operand.mem a : Operand n).read t = (Operand.mem a : Operand n).read s) :
    repMovsdEffect p t = repMovsdEffect p s := by
  unfold repMovsdEffect
  rw [h1, h6, h7, hm]

theorem repMovsqEffect_congr (h6 : rsi.read t = rsi.read s) (h7 : rdi.read t = rdi.read s)
    (h1 : rcx.read t = rcx.read s)
    (hm : ∀ a n, (Operand.mem a : Operand n).read t = (Operand.mem a : Operand n).read s) :
    repMovsqEffect p t = repMovsqEffect p s := by
  unfold repMovsqEffect
  rw [h1, h6, h7, hm]

theorem repStosbEffect_congr (h0 : (Operand.reg 0 : Operand 8).read t = (Operand.reg 0).read s)
    (h7 : rdi.read t = rdi.read s) (h1 : rcx.read t = rcx.read s) :
    repStosbEffect p t = repStosbEffect p s := by
  unfold repStosbEffect
  rw [h1, h7, h0]

theorem repStoswEffect_congr (h0 : (Operand.reg 0 : Operand 16).read t = (Operand.reg 0).read s)
    (h7 : rdi.read t = rdi.read s) (h1 : rcx.read t = rcx.read s) :
    repStoswEffect p t = repStoswEffect p s := by
  unfold repStoswEffect
  rw [h1, h7, h0]

theorem repStosdEffect_congr (h0 : (Operand.reg 0 : Operand 32).read t = (Operand.reg 0).read s)
    (h7 : rdi.read t = rdi.read s) (h1 : rcx.read t = rcx.read s) :
    repStosdEffect p t = repStosdEffect p s := by
  unfold repStosdEffect
  rw [h1, h7, h0]

theorem repStosqEffect_congr (h0 : (Operand.reg 0 : Operand 64).read t = (Operand.reg 0).read s)
    (h7 : rdi.read t = rdi.read s) (h1 : rcx.read t = rcx.read s) :
    repStosqEffect p t = repStosqEffect p s := by
  unfold repStosqEffect
  rw [h1, h7, h0]

end Reads

theorem repMovsbEffect_reads (p : BitVec 64) :
    ReadsOnly p (repMovsbEffect p) [.gpr 6, .gpr 7, .gpr 1, .df] := fun s =>
  (repMovsbEffect_congr (read_reg_stateOf s (by simp)) (read_reg_stateOf s (by simp))
    (read_reg_stateOf s (by simp)) fun a _ => read_mem_stateOf s a).symm

theorem repMovsdEffect_reads (p : BitVec 64) :
    ReadsOnly p (repMovsdEffect p) [.gpr 6, .gpr 7, .gpr 1, .df] := fun s =>
  (repMovsdEffect_congr (read_reg_stateOf s (by simp)) (read_reg_stateOf s (by simp))
    (read_reg_stateOf s (by simp)) fun a _ => read_mem_stateOf s a).symm

theorem repMovsqEffect_reads (p : BitVec 64) :
    ReadsOnly p (repMovsqEffect p) [.gpr 6, .gpr 7, .gpr 1, .df] := fun s =>
  (repMovsqEffect_congr (read_reg_stateOf s (by simp)) (read_reg_stateOf s (by simp))
    (read_reg_stateOf s (by simp)) fun a _ => read_mem_stateOf s a).symm

theorem repStosbEffect_reads (p : BitVec 64) :
    ReadsOnly p (repStosbEffect p) [.gpr 0, .gpr 7, .gpr 1, .df] := fun s =>
  (repStosbEffect_congr (read_reg_stateOf s (by simp)) (read_reg_stateOf s (by simp))
    (read_reg_stateOf s (by simp))).symm

theorem repStoswEffect_reads (p : BitVec 64) :
    ReadsOnly p (repStoswEffect p) [.gpr 0, .gpr 7, .gpr 1, .df] := fun s =>
  (repStoswEffect_congr (read_reg_stateOf s (by simp)) (read_reg_stateOf s (by simp))
    (read_reg_stateOf s (by simp))).symm

theorem repStosdEffect_reads (p : BitVec 64) :
    ReadsOnly p (repStosdEffect p) [.gpr 0, .gpr 7, .gpr 1, .df] := fun s =>
  (repStosdEffect_congr (read_reg_stateOf s (by simp)) (read_reg_stateOf s (by simp))
    (read_reg_stateOf s (by simp))).symm

theorem repStosqEffect_reads (p : BitVec 64) :
    ReadsOnly p (repStosqEffect p) [.gpr 0, .gpr 7, .gpr 1, .df] := fun s =>
  (repStosqEffect_congr (read_reg_stateOf s (by simp)) (read_reg_stateOf s (by simp))
    (read_reg_stateOf s (by simp))).symm

theorem repMovsbEffect_local {p : BitVec 64} : Effect.Local (repMovsbEffect p) :=
  .of_congr (fun _ _ h => repMovsbEffect_congr (h.read_reg 6) (h.read_reg 7) (h.read_reg 1)
    fun a _ => h.read_mem a) (fun _ => rfl) fun _ w hw => by
    simp only [repMovsbEffect, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> first | rfl | exact mul_mod_eight _ rfl

theorem repStosbEffect_local {p : BitVec 64} : Effect.Local (repStosbEffect p) :=
  .of_congr (fun _ _ h => repStosbEffect_congr (h.read_reg 0) (h.read_reg 7) (h.read_reg 1))
    (fun _ => rfl) fun _ w hw => by
    simp only [repStosbEffect, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> first | rfl | exact mul_mod_eight _ rfl

theorem repStoswEffect_local {p : BitVec 64} : Effect.Local (repStoswEffect p) :=
  .of_congr (fun _ _ h => repStoswEffect_congr (h.read_reg 0) (h.read_reg 7) (h.read_reg 1))
    (fun _ => rfl) fun _ w hw => by
    simp only [repStoswEffect, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> first | rfl | exact mul_mod_eight _ rfl

theorem repStosdEffect_local {p : BitVec 64} : Effect.Local (repStosdEffect p) :=
  .of_congr (fun _ _ h => repStosdEffect_congr (h.read_reg 0) (h.read_reg 7) (h.read_reg 1))
    (fun _ => rfl) fun _ w hw => by
    simp only [repStosdEffect, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> first | rfl | exact mul_mod_eight _ rfl

theorem repStosqEffect_local {p : BitVec 64} : Effect.Local (repStosqEffect p) :=
  .of_congr (fun _ _ h => repStosqEffect_congr (h.read_reg 0) (h.read_reg 7) (h.read_reg 1))
    (fun _ => rfl) fun _ w hw => by
    simp only [repStosqEffect, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> first | rfl | exact mul_mod_eight _ rfl

/-! ### With RCX zero: one step -/

section Zero

variable [Bindings] {p : BitVec 64}

/-- A step to a state that keeps all but RIP, at the next RIP of an effect that leaves the flags
and whose writes hold there, has the effect (a `rep` string instruction's with RCX zero, whose
writes write what is there: no bytes, RCX zero, RSI and RDI advanced by nothing). -/
theorem rep_zero {e : Effect} {s s' : RamState} (h : ReadyToStep s)
    (hstep : X86.Machine.step s = some (.next s')) (hag : AgreesExcept [.rip] s s')
    (hext : s'.external = s.external) (hrip : s'.RIP = e.rip) (hflags : e.flags = none)
    (hwrites : Write.AllHold s' e.writes) :
    ∃ s', X86.Machine.step s = some (.next s') ∧ ReadyToStep s' ∧ e.Holds s s' :=
  ⟨s', hstep, ReadyToStep.of_agreesExcept h hag (hext ▸ h.ram.memory.tables), hrip, hwrites,
    by simp only [Effect.FlagsHold, hflags], hag.mono (by simp [Effect.components])⟩

theorem rep_movsb_zero :
    StepEffect (σ := Ram) (fun s => s.RIP = p ∧ rcx.read s = 0) (codeRange p [0xF3, 0xA4])
      (repMovsbEffect p) := by
  rintro s h hcode ⟨rfl, hz⟩
  have hn : (rcx.read s).toNat = 0 := by rw [hz]; rfl
  have hag := (AgreesExcept.repZero 2 s).of_clearRep h.ready.repeatClear (repZeroAfter_repeat 2 s)
  refine rep_zero (s' := repZeroAfter 2 s) h (rep_movsb_step_zero s h.midRep [0xF3]
    (by simpa using scanPrefix_f3) (by simp) rfl rfl rfl rfl hcode.bytesAt
    (hcode.low (by simp) (by simp)) hz) hag rfl
    (by rw [repZeroAfter_rip _ s h.ready.msr]; rfl) rfl
    ⟨?_, ?_, ?_, BitVec.eq_of_getLsbD_eq fun i (hi : i < 8 * _) => absurd hi (by omega)⟩
  · rw [hag.read (by simp), hn]; simp
  · rw [hag.read (by simp), hn]; simp
  · rw [hag.read (by simp), hz]

theorem rep_movsd_zero :
    StepEffect (σ := Ram) (fun s => s.RIP = p ∧ rcx.read s = 0) (codeRange p [0xF3, 0xA5])
      (repMovsdEffect p) := by
  rintro s h hcode ⟨rfl, hz⟩
  have hn : (rcx.read s).toNat = 0 := by rw [hz]; rfl
  have hag := (AgreesExcept.repZero 2 s).of_clearRep h.ready.repeatClear (repZeroAfter_repeat 2 s)
  refine rep_zero (s' := repZeroAfter 2 s) h (rep_movsd_step_zero s h.midRep [0xF3]
    (by simpa using scanPrefix_f3) (by simp) rfl rfl rfl rfl rfl rfl hcode.bytesAt
    (hcode.low (by simp) (by simp)) hz) hag rfl
    (by rw [repZeroAfter_rip _ s h.ready.msr]; rfl) rfl
    ⟨?_, ?_, ?_, BitVec.eq_of_getLsbD_eq fun i (hi : i < 32 * _) => absurd hi (by omega)⟩
  · rw [hag.read (by simp), hn]; simp
  · rw [hag.read (by simp), hn]; simp
  · rw [hag.read (by simp), hz]

theorem rep_movsq_zero {rex : UInt8} (hrex : RexWPrefix rex.toBitVec) :
    StepEffect (σ := Ram) (fun s => s.RIP = p ∧ rcx.read s = 0) (codeRange p [0xF3, rex, 0xA5])
      (repMovsqEffect p) := by
  rintro s h hcode ⟨rfl, hz⟩
  have hn : (rcx.read s).toNat = 0 := by rw [hz]; rfl
  have hag := (AgreesExcept.repMovsqZero s).of_clearRep h.ready.repeatClear
    (repMovsqZeroAfter_repeat s)
  refine rep_zero h (rep_movsq_step_zero s h.midRep rex hrex hcode.bytesAt
    (hcode.low (by simp) (by simp)) hz) hag rfl
    (by rw [repMovsqZeroAfter_rip s h.ready.msr]; rfl) rfl
    ⟨?_, ?_, ?_, BitVec.eq_of_getLsbD_eq fun i (hi : i < 64 * _) => absurd hi (by omega)⟩
  · rw [hag.read (by simp), hn]; simp
  · rw [hag.read (by simp), hn]; simp
  · rw [hag.read (by simp), hz]

theorem rep_stosb_zero :
    StepEffect (σ := Ram) (fun s => s.RIP = p ∧ rcx.read s = 0) (codeRange p [0xF3, 0xAA])
      (repStosbEffect p) := by
  rintro s h hcode ⟨rfl, hz⟩
  have hn : (rcx.read s).toNat = 0 := by rw [hz]; rfl
  have hag := (AgreesExcept.repZero 2 s).of_clearRep h.ready.repeatClear (repZeroAfter_repeat 2 s)
  refine rep_zero (s' := repZeroAfter 2 s) h (rep_stosb_step_zero s h.midRep [0xF3]
    (by simpa using scanPrefix_f3) (by simp) rfl rfl rfl rfl hcode.bytesAt
    (hcode.low (by simp) (by simp)) hz) hag rfl
    (by rw [repZeroAfter_rip _ s h.ready.msr]; rfl) rfl
    ⟨?_, ?_, BitVec.eq_of_getLsbD_eq fun i (hi : i < 8 * _) => absurd hi (by omega)⟩
  · rw [hag.read (by simp), hn]; simp
  · rw [hag.read (by simp), hz]

theorem rep_stosw_zero :
    StepEffect (σ := Ram) (fun s => s.RIP = p ∧ rcx.read s = 0) (codeRange p [0xF3, 0x66, 0xAB])
      (repStoswEffect p) := by
  rintro s h hcode ⟨rfl, hz⟩
  have hn : (rcx.read s).toNat = 0 := by rw [hz]; rfl
  have hag := (AgreesExcept.repZero 3 s).of_clearRep h.ready.repeatClear (repZeroAfter_repeat 3 s)
  refine rep_zero (s' := repZeroAfter 3 s) h (rep_stosw_step_zero s h.midRep [0xF3, 0x66]
    (by simp [scanPrefix_f3, scanPrefix_66]) (by simp) rfl rfl rfl rfl rfl rfl hcode.bytesAt
    (hcode.low (by simp) (by simp)) hz) hag rfl
    (by rw [repZeroAfter_rip _ s h.ready.msr]; rfl) rfl
    ⟨?_, ?_, BitVec.eq_of_getLsbD_eq fun i (hi : i < 16 * _) => absurd hi (by omega)⟩
  · rw [hag.read (by simp), hn]; simp
  · rw [hag.read (by simp), hz]

theorem rep_stosw_66_zero :
    StepEffect (σ := Ram) (fun s => s.RIP = p ∧ rcx.read s = 0) (codeRange p [0x66, 0xF3, 0xAB])
      (repStoswEffect p) := by
  rintro s h hcode ⟨rfl, hz⟩
  have hn : (rcx.read s).toNat = 0 := by rw [hz]; rfl
  have hag := (AgreesExcept.repZero 3 s).of_clearRep h.ready.repeatClear (repZeroAfter_repeat 3 s)
  refine rep_zero (s' := repZeroAfter 3 s) h (rep_stosw_step_zero s h.midRep [0x66, 0xF3]
    (by simp [scanPrefix_66, scanPrefix_f3]) (by simp) rfl rfl rfl rfl rfl rfl hcode.bytesAt
    (hcode.low (by simp) (by simp)) hz) hag rfl
    (by rw [repZeroAfter_rip _ s h.ready.msr]; rfl) rfl
    ⟨?_, ?_, BitVec.eq_of_getLsbD_eq fun i (hi : i < 16 * _) => absurd hi (by omega)⟩
  · rw [hag.read (by simp), hn]; simp
  · rw [hag.read (by simp), hz]

theorem rep_stosd_zero :
    StepEffect (σ := Ram) (fun s => s.RIP = p ∧ rcx.read s = 0) (codeRange p [0xF3, 0xAB])
      (repStosdEffect p) := by
  rintro s h hcode ⟨rfl, hz⟩
  have hn : (rcx.read s).toNat = 0 := by rw [hz]; rfl
  have hag := (AgreesExcept.repZero 2 s).of_clearRep h.ready.repeatClear (repZeroAfter_repeat 2 s)
  refine rep_zero (s' := repZeroAfter 2 s) h (rep_stosd_step_zero s h.midRep [0xF3]
    (by simpa using scanPrefix_f3) (by simp) rfl rfl rfl rfl rfl rfl hcode.bytesAt
    (hcode.low (by simp) (by simp)) hz) hag rfl
    (by rw [repZeroAfter_rip _ s h.ready.msr]; rfl) rfl
    ⟨?_, ?_, BitVec.eq_of_getLsbD_eq fun i (hi : i < 32 * _) => absurd hi (by omega)⟩
  · rw [hag.read (by simp), hn]; simp
  · rw [hag.read (by simp), hz]

theorem rep_stosq_zero {rex : UInt8} (hrex : RexWPrefix rex.toBitVec) :
    StepEffect (σ := Ram) (fun s => s.RIP = p ∧ rcx.read s = 0) (codeRange p [0xF3, rex, 0xAB])
      (repStosqEffect p) := by
  rintro s h hcode ⟨rfl, hz⟩
  have hr := hrex.rexPrefix
  have hn : (rcx.read s).toNat = 0 := by rw [hz]; rfl
  have hag := (AgreesExcept.repZero 3 s).of_clearRep h.ready.repeatClear (repZeroAfter_repeat 3 s)
  refine rep_zero (s' := repZeroAfter 3 s) h (rep_stosq_step_zero s h.midRep [0xF3, rex]
    (by simp [scanPrefix_f3, hr.scanPrefix]) (by simp) (by rw [scanContext_f3_rex _ _ hr]; rfl)
    (by rw [scanContext_f3_rex _ _ hr]; exact hrex.rex_w s.DS)
    (by rw [scanContext_f3_rex _ _ hr]; rfl) (by rw [scanContext_f3_rex _ _ hr]; rfl)
    (by rw [scanContext_f3_rex _ _ hr]; rfl) hcode.bytesAt (hcode.low (by simp) (by simp)) hz)
    hag rfl (by rw [repZeroAfter_rip _ s h.ready.msr]; rfl) rfl
    ⟨?_, ?_, BitVec.eq_of_getLsbD_eq fun i (hi : i < 64 * _) => absurd hi (by omega)⟩
  · rw [hag.read (by simp), hn]; simp
  · rw [hag.read (by simp), hz]

end Zero

/-! ### The loops keep RIP -/

section Loops

variable [Bindings] {s : RamState} {c : Nat}

theorem RepMovsbLoop.rip_next (h : RepMovsbLoop s (c + 2)) : (repMovsAfter 8 2 s).RIP = s.RIP := by
  have := h.dstLow
  rw [repMovsAfter_rip 8 2 s h.ready.msr, h.counter]
  simp only [ofNat_succ_sub_one, ofNat_ne_zero (c := c + 1) (by omega) (by omega), ↓reduceIte]

theorem RepMovsdLoop.rip_next (h : RepMovsdLoop s (c + 2)) :
    (repMovsAfter 32 2 s).RIP = s.RIP := by
  have := h.dstLow
  rw [repMovsAfter_rip 32 2 s h.ready.msr, h.counter]
  simp only [ofNat_succ_sub_one, ofNat_ne_zero (c := c + 1) (by omega) (by omega), ↓reduceIte]

theorem ReadyRepLoop.rip_next {rex : UInt8} (h : ReadyRepLoop rex s (c + 2)) :
    (repMovsqAfter s).RIP = s.RIP := by
  have := h.dstLow
  rw [repMovsqAfter_rip s h.ready.msr, h.counter]
  simp only [ofNat_succ_sub_one, ofNat_ne_zero (c := c + 1) (by omega) (by omega), ↓reduceIte]

theorem RepStosbLoop.rip_next (h : RepStosbLoop s (c + 2)) : (repStosAfter 8 2 s).RIP = s.RIP := by
  have := h.dstLow
  rw [repStosAfter_rip 8 2 s h.ready.msr, h.counter]
  simp only [ofNat_succ_sub_one, ofNat_ne_zero (c := c + 1) (by omega) (by omega), ↓reduceIte]

theorem RepStoswLoop.rip_next (h : RepStoswLoop s (c + 2)) : (repStosAfter 16 3 s).RIP = s.RIP := by
  have := h.dstLow
  rw [repStosAfter_rip 16 3 s h.ready.msr, h.counter]
  simp only [ofNat_succ_sub_one, ofNat_ne_zero (c := c + 1) (by omega) (by omega), ↓reduceIte]

end Loops

section Stosw66

/-- Loop invariant for `rep stosw` encoded with operand-size prefix first (`66 F3 AB`, as GNU `as`
emits it). -/
structure RepStosw66Loop [Bindings] (s : RamState) (count : Nat) : Prop where
  ready : ReadyMidRep s
  df : DirectionFlagClear s.RFLAGS
  code : BytesAt s s.RIP [0x66, 0xF3, 0xAB]
  codeLow : s.RIP.toNat + 3 ≤ 2^32
  counter : rcx.read s = BitVec.ofNat 64 count
  dstLow : (rdi.read s).toNat + 2 * count ≤ 2^32
  dstMem : ∀ i < 2 * count, (s.external[rdi.read s + BitVec.ofNat 64 i]?).isSome
  dstTables : PageTableEntriesApart (rdi.read s).toNat (2 * count)
  dstCode : RangeApart (rdi.read s) (2 * count) s.RIP 3

theorem RepStosw66Loop.rcx_ne [Bindings] {s : RamState} {c : Nat} (h : RepStosw66Loop s c)
    (hpos : 0 < c) : rcx.read s ≠ 0 := by
  rw [h.counter]
  exact ofNat_ne_zero hpos (by have := h.dstLow; omega)

theorem RepStosw66Loop.step [inst : Bindings] (hstride : Prelude.UnitStringStride inst)
    {s : RamState} {count : Nat} (h : RepStosw66Loop s count) (hpos : 0 < count) :
    X86.Machine.step s = some (.next (repStosAfter 16 3 s)) := by
  have := h.dstLow
  exact rep_stosw_step hstride s h.ready [0x66, 0xF3] (by simp [scanPrefix_66, scanPrefix_f3])
    (by simp) rfl rfl rfl rfl rfl rfl h.df h.code h.codeLow (h.rcx_ne hpos)
    ⟨by omega, fun i hi => h.dstMem i (by omega), by have := h.dstTables; omega⟩

theorem RepStosw66Loop.rcx_after [Bindings] {s : RamState} {c : Nat} (h : RepStosw66Loop s (c + 1)) :
    rcx.read (repStosAfter 16 3 s) = BitVec.ofNat 64 c := by
  rw [repStosAfter_rcx, h.counter, ofNat_succ_sub_one]

theorem RepStosw66Loop.rip_next [Bindings] {s : RamState} {c : Nat} (h : RepStosw66Loop s (c + 2)) :
    (repStosAfter 16 3 s).RIP = s.RIP := by
  have := h.dstLow
  rw [repStosAfter_rip 16 3 s h.ready.msr, h.counter]
  simp only [ofNat_succ_sub_one, ofNat_ne_zero (c := c + 1) (by omega) (by omega), ↓reduceIte]

theorem RepStosw66Loop.next [Bindings] {s : RamState} {c : Nat} (h : RepStosw66Loop s (c + 2)) :
    RepStosw66Loop (repStosAfter 16 3 s) (c + 1) := by
  have hdl := h.dstLow
  have hrip : (repStosAfter 16 3 s).RIP = s.RIP := h.rip_next
  have hd : rdi.read (repStosAfter 16 3 s) = rdi.read s + BitVec.ofNat 64 2 :=
    repStosAfter_rdi 16 3 s
  have hdn : (rdi.read (repStosAfter 16 3 s)).toNat = (rdi.read s).toNat + 2 := by
    rw [hd, toNat_add_ofNat _ _ (by omega)]
  refine ⟨h.ready.repStos 16 3 (by omega) (by have := h.dstTables; omega), h.df, ?_, ?_,
    h.rcx_after, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hrip, repStosAfter_external, codeByte_ram, memStore_getElem?_of_ne]
    · exact h.code i hi
    · intro j hj he
      exact h.dstCode j (by omega) i (by simpa using hi) he
  · rw [hrip]; exact h.codeLow
  · rw [hdn]; omega
  · intro i hi
    rw [hd, add_ofNat_add_ofNat, repStosAfter_external]
    exact memStore_isSome _ _ _ _ (h.dstMem (2 + i) (by omega))
  · rw [hdn]; have := h.dstTables; omega
  · intro i hi j hj
    rw [hd, add_ofNat_add_ofNat, hrip]
    exact h.dstCode (2 + i) (by omega) j hj

theorem rep_stosw_66_loop [inst : Bindings] (hstride : Prelude.UnitStringStride inst) (count : Nat)
    (s : RamState) (h : RepStosw66Loop s (count + 1)) :
    RepStoswDone s (nextStates (count + 1) s) (count + 1) := by
  induction count generalizing s with
  | zero =>
    have hnext : nextState s = (repStosAfter 16 3 s) :=
      nextState_of_step (h.step hstride (by omega))
    have hdl := h.dstLow
    rw [nextStates_succ, hnext, nextStates_zero]
    have hc : rcx.read s - 1 = 0 := by rw [h.counter]; rfl
    have hflag : (repStosAfter 16 3 s).Repeat_String_Operation = false := by
      rw [repStosAfter_repeat, hc]; rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (h.ready.repStos 16 3 (by omega) (by have := h.dstTables; omega)).ready hflag
    · rw [repStosAfter_rip 16 3 s h.ready.msr, hc]; rfl
    · rw [repStosAfter_rcx, hc]
    · exact repStosAfter_rdi 16 3 s
    · intro i hi
      rw [Nat.mod_eq_of_lt (show i < 2 by omega)]
      exact repStosAfter_fill 16 3 s (by decide) i (by omega)
    · rw [← clearRep_eq hflag]
      exact AgreesExcept.repStos 16 3 s
  | succ m ih =>
    have hnext : nextState s = (repStosAfter 16 3 s) :=
      nextState_of_step (h.step hstride (by omega))
    have hdl := h.dstLow
    have hd : rdi.read (repStosAfter 16 3 s) = rdi.read s + BitVec.ofNat 64 2 :=
      repStosAfter_rdi 16 3 s
    have hfirst (i : Nat) (hi : i < 2) :
        (repStosAfter 16 3 s).external[rdi.read s + BitVec.ofNat 64 i]? =
          some (storedByte ((Operand.reg 0 : Operand 16).read s) i) :=
      repStosAfter_fill 16 3 s (by decide) i hi
    have ih' := ih (repStosAfter 16 3 s) h.next
    rw [nextStates_succ, hnext]
    have hrip : (repStosAfter 16 3 s).RIP = s.RIP := h.rip_next
    refine ⟨ih'.ready, by rw [ih'.rip, hrip], ih'.rcxZero, ?_, ?_, ?_⟩
    · rw [ih'.rdiAfter, hd, add_ofNat_add_ofNat]; congr 2; omega
    · intro i hi
      by_cases hsmall : i < 2
      · rw [Nat.mod_eq_of_lt hsmall]
        refine (ih'.agrees.byte ?_).trans ((clearRep_external _).symm ▸ hfirst i hsmall)
        intro comp hc hcov
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl <;> try exact hcov
        obtain ⟨j, hj, he⟩ := hcov
        rw [hd, add_ofNat_add_ofNat] at he
        have hn := congrArg BitVec.toNat he
        rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at hn
        omega
      · have hc := ih'.fill (i - 2) (by omega)
        rw [hd, add_ofNat_add_ofNat, Nat.add_sub_cancel' (by omega), repStosAfter_rax,
          show (i - 2) % 2 = i % 2 by omega] at hc
        exact hc
    · refine (AgreesExcept.repStos 16 3 s |>.trans ih'.agrees).widen ?_ ?_
      · intro comp hc hm
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp_all [Component.isMem]
      · intro x comp hc hcov
        refine ⟨.mem (rdi.read s) (2 * (m + 1 + 1)), by simp, ?_⟩
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          try exact absurd hcov id
        · obtain ⟨j, hj, he⟩ := hcov
          exact ⟨j, by omega, he⟩
        · obtain ⟨j, hj, he⟩ := hcov
          rw [hd, add_ofNat_add_ofNat] at he
          exact ⟨2 + j, by omega, he⟩

theorem repStoswEffect_avoids_66 {p : BitVec 64} {s : RamState}
    (h : RangeApart (rdi.read s) (2 * (rcx.read s).toNat) p 3) :
    (repStoswEffect p s).Avoids (codeRange p [0x66, 0xF3, 0xAB]) :=
  Effect.avoids_of_mem (by rw [repStoswEffect_components]; simp [Component.isMem]) h rfl

theorem rep_stosw_66_steps [inst : Bindings] (hstride : Prelude.UnitStringStride inst)
    (p : BitVec 64) (s : RamState) (h : ReadyToStep s)
    (hcode : CodeIn (codeRange p [0x66, 0xF3, 0xAB]) s) (hpre : RepStoswPre p s) :
    let t := nextStates (max (rcx.read s).toNat 1) s
    ReadyToStep t ∧ CodeIn (codeRange p [0x66, 0xF3, 0xAB]) t ∧ (repStoswEffect p s).Holds s t := by
  intro t
  have hcodeS : BytesAt s s.RIP [0x66, 0xF3, 0xAB] := hpre.rip ▸ hcode.bytesAt
  have hlow : s.RIP.toNat + 3 ≤ 2^32 := hpre.rip ▸ hcode.low (by simp) (by simp)
  suffices hh : ReadyToStep t ∧ (repStoswEffect p s).Holds s t from
    ⟨hh.1, hh.2.codeIn (repStoswEffect_avoids_66 hpre.dstCode) hcode, hh.2⟩
  have hrep := h.ready.repeatClear
  rcases hn : (rcx.read s).toNat with _ | c'
  · have hz : rcx.read s = 0 := BitVec.eq_of_toNat_eq hn
    have ht : t = repZeroAfter 3 s := by
      simp only [t, hn]
      exact nextState_of_step (rep_stosw_step_zero s h.midRep [0x66, 0xF3]
        (by simp [scanPrefix_66, scanPrefix_f3]) (by simp) rfl rfl rfl rfl rfl rfl hcodeS hlow hz)
    rw [ht]
    have hag : AgreesExcept [.rip] s (repZeroAfter 3 s) :=
      (AgreesExcept.repZero 3 s).of_clearRep hrep (repZeroAfter_repeat 3 s)
    refine ⟨ReadyToStep.of_agreesExcept h hag h.ram.memory.tables, ?_, ?_, trivial, ?_⟩
    · rw [repZeroAfter_rip _ s h.ready.msr, hpre.rip]; rfl
    · refine ⟨?_, ?_, ?_⟩
      · rw [hag.read (by simp), hn]; simp
      · rw [hag.read (by simp), hz]
      · apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have hi' : i < 16 * (rcx.read s).toNat := hi
        omega
    · exact hag.mono (by simp)
  · have hc : rcx.read s = BitVec.ofNat 64 (c' + 1) := by
      apply BitVec.eq_of_toNat_eq
      have := hpre.dstLow
      rw [hn, BitVec.toNat_ofNat]
      omega
    have hready : RepStosw66Loop s (c' + 1) :=
      ⟨h.midRep, hpre.df, hcodeS, hlow, hc, hn ▸ hpre.dstLow,
        hn ▸ hpre.dstMem, hn ▸ hpre.dstTables, hpre.rip ▸ hn ▸ hpre.dstCode⟩
    have hd := rep_stosw_66_loop hstride c' s hready
    have ht : t = nextStates (c' + 1) s := by
      simp only [t, hn, show max (c' + 1) 1 = c' + 1 by omega]
    rw [ht]
    have hag := hd.agrees
    rw [clearRep_eq hrep] at hag
    refine ⟨hd.ready, ?_, ?_, trivial, ?_⟩
    · rw [hd.rip, hpre.rip]; rfl
    · refine ⟨?_, ?_, ?_⟩
      · rw [hd.rdiAfter, hn]
      · exact hd.rcxZero
      · show memLoad (nextStates (c' + 1) s).external (rdi.read s) (16 * (rcx.read s).toNat) = _
        apply memLoad_eq_of_memByte (by omega)
        intro i hi
        rw [storedByte_replicate _ (by decide) _ i (by omega)]
        have hf := hd.fill i (by omega)
        simp only [memByte, PhysicalMemory.read]
        exact congrArg (fun o : Option UInt8 => o.getD 0) hf
    · rw [repStoswEffect_components, hn]
      exact hag.mono (by simp)

end Stosw66

section LoopsTail

variable [Bindings] {s : RamState} {c : Nat}

theorem RepStosdLoop.rip_next (h : RepStosdLoop s (c + 2)) : (repStosAfter 32 2 s).RIP = s.RIP := by
  have := h.dstLow
  rw [repStosAfter_rip 32 2 s h.ready.msr, h.counter]
  simp only [ofNat_succ_sub_one, ofNat_ne_zero (c := c + 1) (by omega) (by omega), ↓reduceIte]

theorem RepStosqLoop.rip_next {rex : UInt8} (h : RepStosqLoop rex s (c + 2)) :
    (repStosAfter 64 3 s).RIP = s.RIP := by
  have := h.dstLow
  rw [repStosAfter_rip 64 3 s h.ready.msr, h.counter]
  simp only [ofNat_succ_sub_one, ofNat_ne_zero (c := c + 1) (by omega) (by omega), ↓reduceIte]

end LoopsTail

/-! ### Guards on the store -/

section Guards

variable {code : CodeMap} {p : BitVec 64} {t : RamState} {mem : Ram} {pre : RamState → Prop}
  {e : RamState → Effect} {size codeLen : Nat}

/-- The guard of a `rep movs` of `size`-byte elements at `p` whose whole loop's precondition `pre`
is `RepMovsOk` with no code (`hpre`, as `RepMovsbPre.iff` states it), and whose memory component is
the destination: RCX zero, or `RepMovsOk` with the program's code. -/
theorem RepMovsOk.guard_iff
    (hpre : ∀ t, pre t ↔ t.RIP = p ∧ RepMovsOk [] t.external ((Operand.df : Operand 1).read t)
      (rsi.read t) (rdi.read t) (rcx.read t) size p codeLen)
    (hmem : (e t).components.filter Component.isMem =
      [.mem (rdi.read t) (size * (rcx.read t).toNat)])
    (hrip : t.RIP = p) (hext : t.external = mem) :
    Guard code (RepPre p pre) e t mem ↔
      rcx.read t = 0 ∨ RepMovsOk code mem ((Operand.df : Operand 1).read t) (rsi.read t)
        (rdi.read t) (rcx.read t) size p codeLen := by
  subst hext
  simp only [Guard, writesOk_ram, avoids_iff_of_mem hmem, writesPresent_iff_of_mem hmem, RepPre,
    hpre]
  constructor
  · rintro ⟨⟨-, hz⟩ | ⟨-, h⟩, hav, -⟩
    · exact .inl hz
    · exact .inr { h with notCode := hav }
  · rintro (hz | h)
    · refine ⟨.inl ⟨hrip, hz⟩, ?_, ?_⟩ <;> simp [hz]
    · exact ⟨.inr ⟨hrip, { h with notCode := nofun }⟩, h.notCode, h.dstMem⟩

/-- The guard of a `rep stos` as `RepMovsOk.guard_iff`'s, with `RepStosOk`. -/
theorem RepStosOk.guard_iff
    (hpre : ∀ t, pre t ↔ t.RIP = p ∧ RepStosOk [] t.external ((Operand.df : Operand 1).read t)
      (rdi.read t) (rcx.read t) size p codeLen)
    (hmem : (e t).components.filter Component.isMem =
      [.mem (rdi.read t) (size * (rcx.read t).toNat)])
    (hrip : t.RIP = p) (hext : t.external = mem) :
    Guard code (RepPre p pre) e t mem ↔
      rcx.read t = 0 ∨ RepStosOk code mem ((Operand.df : Operand 1).read t) (rdi.read t)
        (rcx.read t) size p codeLen := by
  subst hext
  simp only [Guard, writesOk_ram, avoids_iff_of_mem hmem, writesPresent_iff_of_mem hmem, RepPre,
    hpre]
  constructor
  · rintro ⟨⟨-, hz⟩ | ⟨-, h⟩, hav, -⟩
    · exact .inl hz
    · exact .inr { h with notCode := hav }
  · rintro (hz | h)
    · refine ⟨.inl ⟨hrip, hz⟩, ?_, ?_⟩ <;> simp [hz]
    · exact ⟨.inr ⟨hrip, { h with notCode := nofun }⟩, h.notCode, h.dstMem⟩

theorem repMovsbEffect_external (t : RamState) :
    (applyWrites t (repMovsbEffect p t).writes).external =
      memStore t.external (rdi.read t)
        (memLoad t.external (rsi.read t) (8 * (rcx.read t).toNat)) :=
  rfl

theorem repMovsdEffect_external (t : RamState) :
    (applyWrites t (repMovsdEffect p t).writes).external =
      memStore t.external (rdi.read t)
        (memLoad t.external (rsi.read t) (32 * (rcx.read t).toNat)) :=
  rfl

theorem repMovsqEffect_external (t : RamState) :
    (applyWrites t (repMovsqEffect p t).writes).external =
      memStore t.external (rdi.read t)
        (memLoad t.external (rsi.read t) (64 * (rcx.read t).toNat)) :=
  rfl

theorem repStosbEffect_external (t : RamState) :
    (applyWrites t (repStosbEffect p t).writes).external =
      memStore t.external (rdi.read t)
        (((Operand.reg 0 : Operand 8).read t).replicate (rcx.read t).toNat) :=
  rfl

theorem repStoswEffect_external (t : RamState) :
    (applyWrites t (repStoswEffect p t).writes).external =
      memStore t.external (rdi.read t)
        (((Operand.reg 0 : Operand 16).read t).replicate (rcx.read t).toNat) :=
  rfl

theorem repStosdEffect_external (t : RamState) :
    (applyWrites t (repStosdEffect p t).writes).external =
      memStore t.external (rdi.read t)
        (((Operand.reg 0 : Operand 32).read t).replicate (rcx.read t).toNat) :=
  rfl

theorem repStosqEffect_external (t : RamState) :
    (applyWrites t (repStosqEffect p t).writes).external =
      memStore t.external (rdi.read t)
        (((Operand.reg 0 : Operand 64).read t).replicate (rcx.read t).toNat) :=
  rfl

end Guards

end X86Proofs.Lift
