import X86Proofs.Lift.Lemma.Reg
import X86Proofs.Lift.IR

/-!
# Lemmas about effects in the lifted IR

- `Reg.read_of_agreesExcept`: a register outside a change's components keeps its value.
- `writtenValue_of_holds`: after writes that hold, a register one of them writes reads the value
  `writtenValue` gives it.
- `external_eq_of_holds`: after an effect whose written bytes were present, memory is the memory
  of the writes applied to the start state (`applyWrites`).
- `EffectPart.value_congr`: an output of an effect that reads only the registers `reads` (and
  memory), taken at the instruction state of the registers the output depends on
  (`EffectPart.reads`), is the output at the machine state (`LocalWith` narrows the status flags);
  `EffectPart.value_fresh`: so is a flag the effect sets without reading the flags but its
  parameter's (`FlagFresh`), at the instruction state of `Reg.operands`.
-/

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs

variable {σ : Type} [PhysicalMemory σ]

/-- The lifted dialect's evaluation is `Op.eval`. -/
@[simp] theorem dialect_eval [WriteGuard σ] (code : CodeMap) {n : Nat} (op : OpOn σ n)
    (args : CFG.Values Value n)
    (mem : σ) : (dialect code).eval op args mem = op.eval code args mem := rfl

/-! ### Registers a change keeps -/

/-- A register outside the components of a change keeps its value. -/
theorem Reg.read_of_agreesExcept [MemoryLayout σ] {cs : List Component} {t t' : X86.State σ}
    (h : AgreesExcept cs t t')
    {r : Reg} (hr : r.component ∉ cs) : r.read t' = r.read t := by
  cases r with
  | gpr r => simp only [Reg.read, h.read hr]
  | flag f => simp only [Reg.read, h.statusFlags hr]
  | df => simp only [Reg.read, Operand.read_df, h.df hr]
  | xmm r => simp only [Reg.read, h.read_xmm hr]
  | mxcsr => simp only [Reg.read, Operand.read_mxcsr, h.mxcsr hr]
  | fpr r => simp only [Reg.read, Operand.read_fpr, h.fpr hr]
  | fsw => simp only [Reg.read, Operand.read_fsw, h.fsw hr]
  | fcc => simp only [Reg.read, Operand.read_fcc, h.fcc hr]
  | ftw => simp only [Reg.read, Operand.read_ftw, h.ftw hr]
  | fcw => simp only [Reg.read, Operand.read_fcw, h.fcw hr]
  | fpuPtr => simp only [Reg.read, Operand.read_fpuPtr, h.fpuPtr hr]
  | fsBase => simp only [Reg.read, h.fsBase]
  | gsBase => simp only [Reg.read, h.gsBase]

/-! ### The value an effect writes to a register -/

/-- A full-width write that holds sets the register `Reg.ofWrite?` names to the value it gives. -/
theorem Reg.ofWrite?_spec {t' : X86.State σ} {w : Write} (hf : w.Full) (hh : w.dst.read t' = w.val)
    {r : Reg} {v : Value} (h : Reg.ofWrite? w = some (r, v)) : r.read t' = v := by
  rcases w with @⟨n, dst, val⟩
  cases dst <;> simp only [Reg.ofWrite?, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> simp only [Write.Full, Operand.Full] at hf <;> subst hf <;>
    dsimp only at hh <;> simp only [Reg.read] <;> rw [← hh] <;> simp

/-- A full-width write to a register other than a status flag or the condition codes is one
`Reg.ofWrite?` names. -/
theorem Reg.ofWrite?_of_component {w : Write} (hf : w.Full) {r : Reg} (hr : r.isFlag = false)
    (hcc : r ≠ .fcc) (hc : w.component = r.component) : ∃ v, Reg.ofWrite? w = some (r, v) := by
  rcases w with @⟨n, dst, val⟩
  cases dst <;> cases r <;>
    simp_all [Write.component, Operand.component, Reg.component, Reg.ofWrite?, Write.Full,
      Operand.Full, Reg.isFlag]

/-- After writes that all hold, a register some full-width write targets reads the value
`writtenValue` gives it. (Not the status flags or the condition codes, which writes do not
target as registers.) -/
theorem writtenValue_of_holds {t' : X86.State σ} {r : Reg} (hr : r.isFlag = false)
    (hcc : r ≠ .fcc) :
    ∀ {ws : List Write}, (∀ w ∈ ws, w.dst.read t' = w.val) → (∀ w ∈ ws, w.Full) →
      (∃ w ∈ ws, w.component = r.component) → r.read t' = writtenValue r ws
  | [], _, _, ⟨_, hw, _⟩ => absurd hw List.not_mem_nil
  | w :: ws, hh, hf, hex => by
    unfold writtenValue
    rw [List.findSome?_cons]
    cases ht : Reg.ofWrite? w with
    | none =>
      have hex' : ∃ w' ∈ ws, w'.component = r.component := by
        obtain ⟨w', hw', hc⟩ := hex
        rcases List.mem_cons.mp hw' with rfl | hw'
        · obtain ⟨v, hv⟩ := Reg.ofWrite?_of_component (hf _ List.mem_cons_self) hr hcc hc
          rw [hv] at ht
          cases ht
        · exact ⟨w', hw', hc⟩
      exact writtenValue_of_holds hr hcc (fun w hw => hh w (List.mem_cons_of_mem _ hw))
        (fun w hw => hf w (List.mem_cons_of_mem _ hw)) hex'
    | some rv =>
      obtain ⟨r', v⟩ := rv
      by_cases hr' : r' = r
      · subst hr'
        simp only [↓reduceIte, Option.getD_some]
        exact Reg.ofWrite?_spec (hf _ List.mem_cons_self) (hh _ List.mem_cons_self) ht
      · simp only [hr', ↓reduceIte]
        have hex' : ∃ w' ∈ ws, w'.component = r.component := by
          obtain ⟨w', hw', hc⟩ := hex
          rcases List.mem_cons.mp hw' with rfl | hw'
          · obtain ⟨v', hv⟩ := Reg.ofWrite?_of_component (hf _ List.mem_cons_self) hr hcc hc
            rw [hv] at ht
            cases ht
            exact absurd rfl hr'
          · exact ⟨w', hw', hc⟩
        exact writtenValue_of_holds hr hcc (fun w hw => hh w (List.mem_cons_of_mem _ hw))
          (fun w hw => hf w (List.mem_cons_of_mem _ hw)) hex'

/-! ### Memory after an effect -/

/-- Writes keep every byte of memory present. -/
theorem applyWrites_external_isSome (s : RamState) (ws : List Write) (x : BitVec 64)
    (h : (s.external[x]?).isSome) : ((applyWrites s ws).external[x]?).isSome := by
  induction ws generalizing s with
  | nil => exact h
  | cons w ws ih =>
    rw [applyWrites_cons]
    apply ih
    rcases w with @⟨n, dst, val⟩
    cases dst <;> simp only [Write.apply, Operand.write] <;>
      first | exact h | exact memStore_isSome _ _ _ _ h

/-- A byte no write covers is unchanged. -/
theorem applyWrites_external_of_not_covers (s : RamState) (ws : List Write) (x : BitVec 64)
    (h : ∀ w ∈ ws, ¬ w.component.Covers x) : (applyWrites s ws).external[x]? = s.external[x]? := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    rw [applyWrites_cons, ih _ fun w' hw' => h w' (List.mem_cons_of_mem _ hw')]
    rcases w with @⟨n, dst, val⟩
    have hw := h _ List.mem_cons_self
    cases dst <;> simp only [Write.apply, Operand.write]
    apply memStore_getElem?_of_ne
    intro i hi he
    exact hw ⟨i, hi, he.symm⟩

/-- After an effect whose written bytes were present, memory is the start state's with the
effect's writes applied. -/
theorem external_eq_of_holds {E : Effect} {s t : RamState} (h : E.Holds s t)
    (hf : ∀ w ∈ E.writes, w.Full) (hp : WritesPresent E s.external) :
    t.external = (applyWrites s E.writes).external := by
  have ho : Obs (applyWrites s E.writes) t := h.obs (Obs.refl s) hf
  apply Std.ExtHashMap.ext_getElem?
  intro x
  by_cases hc : ∃ c ∈ E.components, c.Covers x
  · obtain ⟨c, hc, hcx⟩ := hc
    have hs := hp c hc x hcx
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (h.agrees.grow x hs)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (applyWrites_external_isSome s E.writes x hs)
    have hm := ho.mem x
    simp only [memByte, PhysicalMemory.read, ha, hb, Option.getD_some] at hm
    rw [ha, hb, hm]
  · have hnc : ∀ c ∈ E.components, ¬ c.Covers x := fun c hc' hcx => hc ⟨c, hc', hcx⟩
    rw [h.agrees.byte hnc, applyWrites_external_of_not_covers s E.writes x fun w hw hcx =>
      hnc _ (Effect.mem_components.mpr (.inl ⟨w, hw, rfl⟩)) hcx]

/-! ### Outputs at the instruction state of their operands -/

theorem Value.ofBool_inj {a b : Bool} (h : Value.ofBool a = Value.ofBool b) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [Value.ofBool] at h)

theorem nonFlags_operands (R : List Reg) (F : List StatusFlag) :
    Reg.nonFlags (Reg.operands R F) = Reg.nonFlags R := by
  induction F <;> simp_all [Reg.operands, Reg.nonFlags, List.filter_append, Reg.isFlag]

theorem nonFlags_reads (o : EffectPart) (R : List Reg) (F : List StatusFlag) :
    Reg.nonFlags (o.reads R F) = Reg.nonFlags R := by
  have h (f : StatusFlag) : Reg.nonFlags (Reg.operands R F ++ [.flag f]) = Reg.nonFlags R := by
    rw [← nonFlags_operands R F]
    simp [Reg.nonFlags, List.filter_append, Reg.isFlag]
  cases o <;> simp only [EffectPart.reads] <;> (try split) <;> simp only [h, nonFlags_operands]

theorem mem_operands {R : List Reg} {F : List StatusFlag} {f : StatusFlag} (hf : f ∈ F) :
    Reg.flag f ∈ Reg.operands R F :=
  List.mem_append_right _ (List.mem_map_of_mem hf)

theorem mem_reads_of_param (o : EffectPart) {R : List Reg} {F : List StatusFlag} {f : StatusFlag}
    (hf : f ∈ F) : Reg.flag f ∈ o.reads R F := by
  cases o <;> simp only [EffectPart.reads] <;> (try split) <;>
    first | exact mem_operands hf | exact List.mem_append_left _ (mem_operands hf)

/-- The instruction states of `R` and of registers `L` with the same registers but the status flags
are observationally equal. -/
theorem stateOf_obs_of_nonFlags (p : BitVec 64) {R L : List Reg}
    (h : Reg.nonFlags L = Reg.nonFlags R) (t : X86.State σ) :
    Obs (stateOf p (entriesOf R t) t.external) (stateOf p (entriesOf L t) t.external) := by
  have h₀ := stateOf_obs_filter p t.external (entriesOf R t)
  have h₁ := stateOf_obs_filter p t.external (entriesOf L t)
  rw [filter_entriesOf] at h₀ h₁
  rw [h] at h₁
  exact h₀.trans h₁.symm

/-- Instruction states with the flags `F` among their registers agree on `F`. -/
theorem flagsAgree_stateOf (p : BitVec 64) {R L : List Reg} {F : List StatusFlag}
    (hR : ∀ f ∈ F, Reg.flag f ∈ R) (hL : ∀ f ∈ F, Reg.flag f ∈ L) (t : X86.State σ) :
    FlagsAgree F (stateOf p (entriesOf R t) t.external) (stateOf p (entriesOf L t) t.external) :=
  fun f hf => Value.ofBool_inj
    ((read_stateOf_entriesOf (p := p) (mem := t.external) t (hR f hf)).trans
      (read_stateOf_entriesOf (p := p) (mem := t.external) t (hL f hf)).symm)

/-- An output of an effect that reads only `R` and of the status flags only `F` besides those it
keeps, at the instruction state of the registers the output depends on, is the output at the
machine state. A flag output of an effect that reads no flag asks that the effect set the
flags. -/
theorem EffectPart.value_congr {e : X86.State σ → Effect} {F : List StatusFlag} (hl : LocalWith F e)
    {p : BitVec 64} {R : List Reg} (heff : ReadsOnly p e R) (hclosed : Reg.FlagsClosed R)
    (hF : ∀ f ∈ F, Reg.flag f ∈ R) (o : EffectPart)
    (hsets : o.isFlag = true → R.any Reg.isFlag = false → ∀ s, (e s).flags.isSome = true)
    (t : X86.State σ) :
    o.value (e (stateOf p (entriesOf (o.reads R F) t) t.external))
        (stateOf p (entriesOf (o.reads R F) t) t.external) = o.value (e t) t := by
  have hobs := stateOf_obs_of_nonFlags p (nonFlags_reads o R F) t
  have hparams := flagsAgree_stateOf p hF (fun _ hf => mem_reads_of_param o (R := R) hf) t
  rw [heff t]
  cases o with
  | reg r => simp only [EffectPart.value, hl.writes _ _ hobs hparams]
  | target => simp only [EffectPart.value, hl.rip _ _ hobs hparams]
  | regLow8 r => simp only [EffectPart.value, hl.writes _ _ hobs hparams]
  | flag f =>
    simp only [EffectPart.value]
    have hmem : ∀ i : StatusFlag, R.any Reg.isFlag = true → Reg.flag i ∈ R := fun i hR =>
      hclosed hR _ (by cases i <;> simp [Reg.flags])
    -- the input flag `f` agrees between the two instruction states, and with the machine's when
    -- the effect reads flags
    have hagree : (StatusFlags.ofRFLAGS (stateOf p (entriesOf R t) t.external).RFLAGS).get f =
        (StatusFlags.ofRFLAGS (stateOf p (entriesOf ((EffectPart.flag f).reads R F) t)
          t.external).RFLAGS).get f := by
      cases hR : R.any Reg.isFlag with
      | true =>
        have h₀ := read_stateOf_entriesOf (p := p) (mem := t.external) t (hmem f hR)
        have h₁ := read_stateOf_entriesOf (p := p) (mem := t.external)
          (rs := (EffectPart.flag f).reads R F) (r := .flag f) t (by simp [EffectPart.reads, hR])
        exact Value.ofBool_inj (h₀.trans h₁.symm)
      | false =>
        -- no flag among `R`, so none of `F`
        have hF' : f ∉ F := fun hf => by
          have : R.any Reg.isFlag = true := List.any_eq_true.mpr ⟨_, hF f hf, rfl⟩
          rw [hR] at this
          cases this
        have hn₀ : Reg.flag f ∉ (entriesOf R t).map Prod.fst := by
          rw [map_fst_entriesOf]
          intro hf
          have : R.any Reg.isFlag = true := List.any_eq_true.mpr ⟨_, hf, rfl⟩
          rw [hR] at this
          cases this
        have hn₁ : Reg.flag f ∉ (entriesOf ((EffectPart.flag f).reads R F) t).map Prod.fst := by
          rw [map_fst_entriesOf]
          simp [EffectPart.reads, hR, Reg.operands, Reg.nonFlags, Reg.isFlag, hF']
        exact Value.ofBool_inj ((read_stateOf_not_mem hn₀).trans (read_stateOf_not_mem hn₁).symm)
    have hl' := hl.flag _ _ hobs hparams f hagree
    rw [← hl']
    congr 1
    unfold Effect.flag
    cases hfl : (e (stateOf p (entriesOf R t) t.external)).flags with
    | some fe => rfl
    | none =>
      cases hR : R.any Reg.isFlag with
      | true =>
        have h₀ := read_stateOf_entriesOf (p := p) (mem := t.external) t (hmem f hR)
        exact Value.ofBool_inj h₀
      | false =>
        have := hsets rfl hR (stateOf p (entriesOf R t) t.external)
        rw [hfl] at this
        cases this

/-- A flag output that an effect reading only `R`, the status flags among them, sets without
reading them but `F` (`FlagFresh`), taken at the instruction state of `R`'s other registers and
`F`, is the output at the machine state. -/
theorem EffectPart.value_fresh {e : X86.State σ → Effect} {p : BitVec 64} {R : List Reg}
    {F : List StatusFlag} (heff : ReadsOnly p e R) (hclosed : Reg.FlagsClosed R)
    (hF : ∀ f ∈ F, Reg.flag f ∈ R) (hR : R.any Reg.isFlag = true) {f : StatusFlag}
    (hf : FlagFresh F e f) (t : X86.State σ) :
    (EffectPart.flag f).value (e (stateOf p (entriesOf (Reg.operands R F) t) t.external))
        (stateOf p (entriesOf (Reg.operands R F) t) t.external) =
      (EffectPart.flag f).value (e t) t := by
  have hobs := stateOf_obs_of_nonFlags p (nonFlags_operands R F) t
  simp only [EffectPart.value]
  rw [← hf _ _ hobs (flagsAgree_stateOf p hF (fun _ h => mem_operands (R := R) h) t), heff t]
  unfold Effect.flag
  split
  · -- the effect keeps the flags: the instruction state of `R` has the machine's
    have h := read_stateOf_entriesOf (p := p) (mem := t.external) t
      (hclosed hR (.flag f) (by cases f <;> simp [Reg.flags]))
    simp only [Reg.read] at h
    rw [Value.ofBool_inj h]
  · rfl

end X86Proofs.Lift
