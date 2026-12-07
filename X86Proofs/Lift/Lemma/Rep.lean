import X86Proofs.Lift.Lemma.Eval
import X86Proofs.Instructions.Movs.RepTriple
import X86Proofs.Instructions.Movs.Generated.Rep.Triple
import X86Proofs.Instructions.Stos.Generated.Rep.Triple

/-!
# Lemmas for `rep` string instructions

What `Lift/Rep.lean` and the generated footprints use of the library's whole-loop effects of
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

theorem RepStosqLoop.rip_next {rex : UInt8} (h : RepStosqLoop rex s (c + 2)) :
    (repStosAfter 64 3 s).RIP = s.RIP := by
  have := h.dstLow
  rw [repStosAfter_rip 64 3 s h.ready.msr, h.counter]
  simp only [ofNat_succ_sub_one, ofNat_ne_zero (c := c + 1) (by omega) (by omega), ↓reduceIte]

end Loops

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

theorem repStosqEffect_external (t : RamState) :
    (applyWrites t (repStosqEffect p t).writes).external =
      memStore t.external (rdi.read t)
        (((Operand.reg 0 : Operand 64).read t).replicate (rcx.read t).toNat) :=
  rfl

end Guards

end X86Proofs.Lift
