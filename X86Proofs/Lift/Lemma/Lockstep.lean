import X86Proofs.Lift.Lockstep
import X86Proofs.Lift.Lemma.Effect
import X86Proofs.Lift.Lemma.Runs

/-!
# Lemmas for lockstep lifting

What the lockstep rules (`Lift/InstrOn.lean`, `VM/Reach.lean`) are proved from:

- the decided side conditions mean what they say (`RegMap.has_iff`, `remapOk_spec`,
  `maskLe_spec`), with what they rest on (`EffectPart.eq_ofSlot_of_isAt`, `RegMap.testBit_mask`);
- the relation at a boundary survives a new value (`At.push`), operands that hold registers give
  the instruction state of those registers at the machine state (`operands_entries`,
  `state_operands`), and an edge's arguments pass the registers live at its target (`At.args`);
- `exec_run`: an instruction's `exec` operation that is not stuck, with its run (one machine step,
  or a `rep` string instruction's loop), the machine state after it and the register map after it;
- a parameter of the flags reads its flags alone (`carry_congr`, `condHolds_congr`, which the
  footprints give `LocalWith.atFlags`), and a `jcc`'s condition operation computes the
  machine's condition (`condOp_operands`).
-/

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

variable {σ : Type} [PhysicalMemory σ]

theorem RegMap.has_iff {ρ : RegMap} {i j : Nat} : ρ.has i j = true ↔ (i, j) ∈ ρ := by
  simp only [RegMap.has, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨a, b⟩, h, ha, hb⟩
    rwa [← Nat.eq_of_beq_eq_true ha, ← Nat.eq_of_beq_eq_true hb]
  · exact fun h => ⟨_, h, Nat.beq_refl i, Nat.beq_refl j⟩

theorem EffectPart.eq_ofSlot_of_isAt {o : EffectPart} {i : Nat} (h : o.isAt i = true) :
    o = EffectPart.ofSlot i := by
  cases o with
  | reg r =>
    simp only [EffectPart.isAt, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨htr, hnf⟩, hi⟩ := h
    have hi' := Nat.eq_of_beq_eq_true hi
    rw [← hi', EffectPart.ofSlot, ite_eq_left (Reg.index_lt_count htr), Reg.ofIndex_index htr]
    cases r <;> simp_all [Reg.isFlag, EffectPart.ofReg]
  | flag f =>
    have hi' := Nat.eq_of_beq_eq_true h
    rw [← hi', EffectPart.ofSlot, ite_eq_left (Reg.index_lt_count (r := .flag f) rfl),
      Reg.ofIndex_index (r := .flag f) rfl]
    rfl
  | target => cases h
  | regLow8 r =>
    simp only [EffectPart.isAt, Bool.and_eq_true] at h
    obtain ⟨hr, hi⟩ := h
    have hr' : r.toNat < 16 := Nat.le_of_ble_eq_true hr
    have hi' := Nat.eq_of_beq_eq_true hi
    rw [← hi', EffectPart.ofSlot, ite_eq_right (by omega), Nat.add_sub_cancel_left]
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem EffectPart.eq_ofReg_of_isAt {o : EffectPart} {i : Nat} (h : o.isAt i = true)
    (hi : i < Reg.count) : o = EffectPart.ofReg (Reg.ofIndex i) := by
  rw [EffectPart.eq_ofSlot_of_isAt h, EffectPart.ofSlot, ite_eq_left hi]

theorem remapOk_spec {ρ : RegMap} {outs : List (EffectPart × Nat)} {cs : List Component}
    {ρ' : RegMap} (h : remapOk ρ outs cs ρ' = true) : RemapOk ρ outs cs ρ' := by
  induction ρ' generalizing ρ with
  | nil => exact fun _ _ h => absurd h List.not_mem_nil
  | cons e ρ' ih =>
    obtain ⟨i, j⟩ := e
    intro i' j' hmem
    simp only [remapOk] at h
    cases hout : outs.any (fun o => o.1.isAt i && o.2.beq j)
    · simp only [hout, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨hi, hcs⟩, hρ⟩ := h
      split at hρ
      · rename_i i₁ j₁ ρ₁ hdrop
        simp only [Bool.and_eq_true] at hρ
        obtain ⟨⟨hi₁, hj₁⟩, hrest⟩ := hρ
        have hsub : ∀ x ∈ (i₁, j₁) :: ρ₁, x ∈ ρ := fun x hx =>
          (List.dropWhile_suffix _).subset (hdrop ▸ hx)
        rcases List.mem_cons.mp hmem with he | hmem
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          have hilt : i' < Reg.count + 16 := Nat.le_of_ble_eq_true hi
          refine .inr ⟨hilt, fun hc => ?_, ?_⟩
          · have hany : cs.any (fun c => (Reg.positions c).any (·.beq (Reg.slotIndex i'))) = true :=
              List.any_eq_true.mpr ⟨_, hc, List.any_eq_true.mpr
                ⟨Reg.slotIndex i', Reg.mem_positions (Reg.slotIndex i') (Reg.slotIndex_lt hilt),
                  Nat.beq_refl _⟩⟩
            rw [hany] at hcs
            cases hcs
          · rw [← Nat.eq_of_beq_eq_true hi₁, ← Nat.eq_of_beq_eq_true hj₁]
            exact hsub _ List.mem_cons_self
        · exact (ih hrest i' j' hmem).imp id fun ⟨hlt, hc, hm⟩ =>
            ⟨hlt, hc, hsub _ (List.mem_cons_of_mem _ hm)⟩
      · cases hρ
    · simp only [hout, Bool.cond_true] at h
      rcases List.mem_cons.mp hmem with he | hmem
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        obtain ⟨⟨o, k⟩, ho, hok⟩ := List.any_eq_true.mp hout
        simp only [Bool.and_eq_true] at hok
        left
        rw [← EffectPart.eq_ofSlot_of_isAt hok.1, ← Nat.eq_of_beq_eq_true hok.2]
        exact ho
      · exact ih h i' j' hmem

theorem maskLe_spec {m m' : Nat} (h : maskLe m m' = true) (i : Nat) :
    m.testBit i = true → m'.testBit i = true := by
  intro hm
  have := congrArg (·.testBit i) (Nat.eq_of_beq_eq_true h)
  simp only [Nat.testBit_and, hm, Bool.true_and] at this
  exact this

theorem RegMap.testBit_mask {ρ : RegMap} {i : Nat} (h : ρ.mask.testBit i = true) :
    (∃ j, (i, j) ∈ ρ) ∨ (Reg.count ≤ i ∧ i < Reg.count + 16 ∧ ∃ j, (i - Reg.count, j) ∈ ρ) := by
  induction ρ with
  | nil => simp [RegMap.mask] at h
  | cons e ρ ih =>
    simp only [RegMap.mask, List.foldr_cons, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h | rfl) | hlow
    · rcases ih (by simpa only [RegMap.mask, Nat.one_shiftLeft] using h) with ⟨j, hj⟩ | ⟨hge, hlt, j, hj⟩
      · exact .inl ⟨j, List.mem_cons_of_mem _ hj⟩
      · exact .inr ⟨hge, hlt, j, List.mem_cons_of_mem _ hj⟩
    · exact .inl ⟨e.2, List.mem_cons_self⟩
    · split at hlow
      · rename_i he16
        simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hlow
        subst hlow
        exact .inr ⟨by omega, by omega, e.2, by simpa only [Nat.add_sub_cancel_left] using List.mem_cons_self⟩
      · simp at hlow

theorem RegMap.getElem_args (ρ : RegMap) (n : Nat) [NeZero n] (i : Nat) (hi : i < Reg.count) :
    (ρ.args n)[i] = Fin.ofNat n (((ρ.lookup i).orElse fun _ =>
      if i < 16 then ρ.lookup (Reg.count + i) else none).getD i) := by
  simp [RegMap.args]

/-- An edge's arguments (`RegMap.args`) pass, at each register slot live in `m` that `ρ` knows,
a value matching the machine's register. -/
theorem At.args {ρ : RegMap} {n : Nat} [NeZero n] {regs : Values Value n} {t : X86.State σ}
    (hat : At ρ regs t) {m : Nat} (h : maskLe m ρ.mask = true) :
    ∀ i (hi : i < Reg.count + 16), Live m i →
      Reg.slotMatches i ((regs.select (ρ.args n))[Reg.slotIndex i]'(Reg.slotIndex_lt hi)) t := by
  intro i hi hlive
  have hbit := RegMap.testBit_mask (maskLe_spec h i hlive)
  rw [Values.getElem_select]
  have hget : ∀ (k : Nat) (hk : k < Reg.count),
      Reg.slotIndex i = k →
      (ρ.args n)[Reg.slotIndex i]'(Reg.slotIndex_lt hi) =
        Fin.ofNat n (((ρ.lookup k).orElse fun _ =>
          if k < 16 then ρ.lookup (Reg.count + k) else none).getD k) := by
    intro k hk hsi
    simp only [hsi]
    exact RegMap.getElem_args ρ n k hk
  by_cases hilt : i < Reg.count
  · have hsi : Reg.slotIndex i = i := by simp [Reg.slotIndex, hilt]
    rcases hbit with ⟨j, hj⟩ | ⟨hge, -, -⟩
    · obtain ⟨j', hl⟩ := Option.isSome_iff_exists.mp
        (List.lookup_isSome_iff.mpr ⟨_, hj, BEq.rfl⟩ : (ρ.lookup i).isSome)
      obtain ⟨l₁, l₂, hρ, -⟩ := List.lookup_eq_some_iff.mp hl
      obtain ⟨hjn, hval⟩ := hat i j' (by rw [hρ]; exact List.mem_append_right _ List.mem_cons_self)
      have hidx : (ρ.args n)[Reg.slotIndex i]'(Reg.slotIndex_lt hi) = ⟨j', hjn⟩ := by
        rw [hget i hilt hsi, hl]
        exact Fin.ext (Nat.mod_eq_of_lt hjn)
      rw [show regs[((ρ.args n)[Reg.slotIndex i]'(Reg.slotIndex_lt hi))] = regs[j'] from
        congrArg (regs[·]) hidx]
      exact hval
    · omega
  · have hg : i - Reg.count < 16 := by omega
    have hg_lt : i - Reg.count < Reg.count := Nat.lt_trans hg (by decide)
    have hsi : Reg.slotIndex i = i - Reg.count := by simp [Reg.slotIndex, hilt]
    have hadd : Reg.count + (i - Reg.count) = i := by omega
    cases hfull : ρ.lookup (i - Reg.count) with
    | some j' =>
      obtain ⟨l₁, l₂, hρ, -⟩ := List.lookup_eq_some_iff.mp hfull
      obtain ⟨hjn, hval⟩ := hat (i - Reg.count) j'
        (by rw [hρ]; exact List.mem_append_right _ List.mem_cons_self)
      have hidx : (ρ.args n)[Reg.slotIndex i]'(Reg.slotIndex_lt hi) = ⟨j', hjn⟩ := by
        rw [hget (i - Reg.count) hg_lt hsi, hfull]
        exact Fin.ext (Nat.mod_eq_of_lt hjn)
      rw [show regs[((ρ.args n)[Reg.slotIndex i]'(Reg.slotIndex_lt hi))] = regs[j'] from
        congrArg (regs[·]) hidx]
      have heq : regs[j'] = (Reg.ofIndex (i - Reg.count)).read t :=
        (Reg.slotMatches_of_lt hg_lt).mp hval
      simpa only [hadd] using Reg.slotMatches_low8_of_eq hg heq
    | none =>
      rcases hbit with ⟨j, hj⟩ | ⟨-, -, j, hj⟩
      · obtain ⟨j', hl⟩ := Option.isSome_iff_exists.mp
          (List.lookup_isSome_iff.mpr ⟨_, hj, BEq.rfl⟩ : (ρ.lookup i).isSome)
        obtain ⟨l₁, l₂, hρ, -⟩ := List.lookup_eq_some_iff.mp hl
        obtain ⟨hjn, hval⟩ := hat i j' (by rw [hρ]; exact List.mem_append_right _ List.mem_cons_self)
        have hidx : (ρ.args n)[Reg.slotIndex i]'(Reg.slotIndex_lt hi) = ⟨j', hjn⟩ := by
          rw [hget (i - Reg.count) hg_lt hsi, hfull]
          simp only [Option.orElse_none, hg, ↓reduceIte, hadd, hl, Option.getD_some]
          exact Fin.ext (Nat.mod_eq_of_lt hjn)
        rw [show regs[((ρ.args n)[Reg.slotIndex i]'(Reg.slotIndex_lt hi))] = regs[j'] from
          congrArg (regs[·]) hidx]
        exact hval
      · have hsome : (ρ.lookup (i - Reg.count)).isSome :=
          List.lookup_isSome_iff.mpr ⟨_, hj, BEq.rfl⟩
        rw [hfull] at hsome
        cases hsome

theorem mem_entryMap {m i j : Nat} (h : (i, j) ∈ entryMap m) :
    j = Reg.slotIndex i ∧ i < Reg.count + 16 ∧ Live m i := by
  simp only [entryMap, List.mem_append, List.mem_filterMap, List.mem_range] at h
  rcases h with ⟨k, hk, he⟩ | ⟨g, hg, he⟩
  · split at he
    · cases he
      exact ⟨by simp [Reg.slotIndex, hk], by omega, by assumption⟩
    · cases he
  · split at he
    · cases he
      exact ⟨by simp [Reg.slotIndex, show ¬ Reg.count + j < Reg.count by omega], by omega,
        by assumption⟩
    · cases he

/-! ### The relation at a boundary -/

theorem At.push {ρ : RegMap} {n : Nat} {regs : Values Value n} {t : X86.State σ} (h : At ρ regs t)
    (v : Value) : At ρ (regs.push v) t := by
  intro i j hj
  obtain ⟨hjn, he⟩ := h i j hj
  exact ⟨Nat.lt_succ_of_lt hjn, by rw [Vector.getElem_push_lt hjn]; exact he⟩

/-- Operands that hold the registers `L` select the entries of `L` at the machine state. -/
theorem operands_entries {ρ : RegMap} {L : List Reg} {n : Nat} {args : Vector (Fin n) L.length}
    (hargs : operandsOk ρ L args = true) {regs : Values Value n} {t : X86.State σ}
    (hat : At ρ regs t) : L.zip (regs.select args).toList = entriesOf L t := by
  simp only [operandsOk, List.all_eq_true, Bool.and_eq_true] at hargs
  apply List.ext_getElem
  · simp [entriesOf]
  · intro j h₁ h₂
    have hj : j < L.length := by simpa [entriesOf] using h₂
    have hmem : (L[j], args[j]) ∈ L.zip args.toList :=
      List.mem_iff_getElem.mpr ⟨j, by simpa using hj, by simp⟩
    obtain ⟨htr, hρ⟩ := hargs _ hmem
    obtain ⟨_, hv⟩ := hat _ _ (RegMap.has_iff.mp hρ)
    have hveq : regs[args[j]] = (Reg.ofIndex L[j].index).read t :=
      (Reg.slotMatches_of_lt (Reg.index_lt_count htr)).mp hv
    simp only [List.getElem_zip, Vector.getElem_toList, Values.getElem_select, entriesOf,
      List.getElem_map]
    rw [Reg.ofIndex_index htr] at hveq
    exact Prod.ext rfl hveq

/-- The instruction state of operands that hold the registers `L`, with the store the machine's
memory, is the instruction state of `L` at the machine state. -/
theorem state_operands {ρ : RegMap} {L : List Reg} {n : Nat} {args : Vector (Fin n) L.length}
    (hargs : operandsOk ρ L args = true) {regs : Values Value n} {t : X86.State σ}
    (hat : At ρ regs t) (p : BitVec 64) :
    Op.state p L (regs.select args) t.external = stateOf p (entriesOf L t) t.external := by
  simp only [Op.state, operands_entries hargs hat]

/-- A register's component is not RIP, and a register other than a status flag is not the status
flags; registers are not memory. -/
theorem Reg.component_ne_rip (r : Reg) : r.component ≠ .rip := by cases r <;> simp [Reg.component]

theorem Reg.component_isMem (r : Reg) : r.component.isMem = false := by
  cases r <;> rfl

theorem Reg.component_ne_flags {r : Reg} (h : r.isFlag = false) : r.component ≠ .flags := by
  cases r <;> simp_all [Reg.component, Reg.isFlag]

/-- The carry-in reads CF alone (ADC's and SBB's parameter, `LocalWith.atFlags`). -/
theorem carry_congr {a b : StatusFlags} (h : ∀ x ∈ [StatusFlag.CF], a.get x = b.get x) :
    a.CF = b.CF :=
  h .CF (List.mem_singleton_self _)

/-- A condition reads its flags `condFlags cc` alone (CMOVcc's and SETcc's parameter, a `jcc`'s
condition). -/
theorem condHolds_congr (cc : BitVec 4) {a b : StatusFlags}
    (h : ∀ f ∈ condFlags cc, a.get f = b.get f) : condHolds cc a = condHolds cc b := by
  have hlt : cc.toNat < 16 := cc.isLt
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := a
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := b
  rcases (show cc.toNat = 0 ∨ cc.toNat = 1 ∨ cc.toNat = 2 ∨ cc.toNat = 3 ∨ cc.toNat = 4 ∨
      cc.toNat = 5 ∨ cc.toNat = 6 ∨ cc.toNat = 7 ∨ cc.toNat = 8 ∨ cc.toNat = 9 ∨ cc.toNat = 10 ∨
      cc.toNat = 11 ∨ cc.toNat = 12 ∨ cc.toNat = 13 ∨ cc.toNat = 14 ∨ cc.toNat = 15 by omega) with
    hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc <;>
    simp_all [condHolds, condFlags, StatusFlags.get]

theorem flagsOf_get {fs : List StatusFlag} (hnd : fs.Nodup) (t : X86.State σ) {f : StatusFlag}
    (hf : f ∈ fs) :
    (flagsOf fs (fs.map fun f => (Reg.flag f).read t)).get f = (StatusFlags.ofRFLAGS t.RFLAGS).get f := by
  induction fs with
  | nil => cases hf
  | cons f₀ fs ih =>
    simp only [flagsOf, List.map_cons, List.zip_cons_cons, List.foldr_cons] at ih ⊢
    by_cases h : f = f₀
    · subst h
      rw [StatusFlags.get_set_self]
      simp [Reg.read]
    · rw [StatusFlags.get_set_ne _ h]
      exact ih (List.nodup_cons.mp hnd).2 ((List.mem_cons.mp hf).resolve_left h)

theorem condFlags_nodup (cc : BitVec 4) : (condFlags cc).Nodup := by
  unfold condFlags
  split <;> decide

/-- Condition `cc` of the flags held by operands that hold the flags it reads, at a machine state:
the machine's condition. -/
theorem condOp_operands {ρ : RegMap} {n : Nat} {cc : BitVec 4}
    {args : Vector (Fin n) (condReads cc).length} (hargs : operandsOk ρ (condReads cc) args = true)
    {regs : Values Value n} {t : X86.State σ} (hat : At ρ regs t) :
    (condOp cc (regs.select args)).truth = condHolds cc (StatusFlags.ofRFLAGS t.RFLAGS) := by
  have he := operands_entries hargs hat
  have hvals : (regs.select args).toList = (condFlags cc).map fun f => (Reg.flag f).read t := by
    have h1 := congrArg (List.map Prod.snd) he
    rw [List.map_snd_zip (by simp)] at h1
    rw [h1]
    simp [entriesOf, condReads]
  simp only [condOp, Value.truth_ofBool, hvals]
  exact condHolds_congr cc fun f hf => flagsOf_get (condFlags_nodup cc) t hf

/-- An instruction's `exec` operation at a machine state related to the values in scope, on any
memory: if it is not stuck, the instruction's precondition and write guard hold at the machine
state, the store after it is the machine's memory with the effect's writes applied, and any state
with the effect (`Effect.Holds`) is related by the register map after the instruction to the values
in scope with the operation's. Nothing here is the machine's run: on the bare machine `exec_run`
adds it, and a LinuxUser process its engine's step. -/
theorem exec_holds [MemoryLayout σ] [WriteGuard σ] {code : CodeMap} {n : Nat} {ρ ρ' : RegMap}
    {p : BitVec 64} {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {R : List Reg}
    {F : List StatusFlag} {cs : List Component} {outs : List (EffectPart × Nat)}
    (facts : InstrFacts p pre e R F cs) {args : Vector (Fin n) (Reg.operands R F).length}
    (hargs : operandsOk ρ (Reg.operands R F) args = true) (remap : RemapOk ρ outs cs ρ')
    {regs : Values Value n} {t : X86.State σ} (hrip : t.RIP = p) (hat : At ρ regs t)
    (houts : ∀ oj ∈ outs,
      EffectPart.Valid e cs oj.1 ∧ ∃ h : oj.2 < n, regs[oj.2] = oj.1.value (e t) t)
    {v : Value} {mem' : σ}
    (heval : (OpOn.exec p pre e (Reg.operands R F)).eval code (regs.select args) t.external =
      some (v, mem')) :
    pre t ∧ WriteGuard.WritesOk code (e t).components t.external ∧
      mem' = (applyWrites t (e t).writes).external ∧
      ∀ t', (e t).Holds t t' → At ρ' (regs.push v) t' := by
  have hstate := state_operands hargs hat p
  simp only [OpOn.eval] at heval
  split at heval
  · rename_i hguard
    obtain ⟨hpre₁, hok₁⟩ := hguard
    rw [hstate] at hpre₁ hok₁ heval
    cases heval
    have hpre := facts.pre t hrip hpre₁
    have hobs := stateOf_obs_of_nonFlags p (nonFlags_operands R F) t
    have hparams := flagsAgree_stateOf p facts.params (fun _ h => mem_operands (R := R) h) t
    have he : e t = e (stateOf p (entriesOf R t) t.external) := facts.reads t
    have hwrites : (e t).writes =
        (e (stateOf p (entriesOf (Reg.operands R F) t) t.external)).writes := by
      rw [he]; exact facts.isLocal.writes _ _ hobs hparams
    have hsome : (e t).flags.isSome =
        (e (stateOf p (entriesOf (Reg.operands R F) t) t.external)).flags.isSome := by
      rw [he]; exact facts.isLocal.flagsSome _ _ hobs hparams
    have hcomp := Effect.components_eq hwrites hsome
    have hfull : ∀ w ∈ (e t).writes, w.Full := facts.isLocal.full t
    refine ⟨hpre, by rw [hcomp]; exact hok₁, ?_, fun t' hholds => ?_⟩
    · rw [hwrites]
      exact applyWrites_external_congr (by simp) _
    · intro i j hj
      rcases remap i j hj with hout | ⟨hilt, hnc, hρ⟩
      · obtain ⟨hvalid, hjn, hval⟩ := houts _ hout
        refine ⟨Nat.lt_succ_of_lt hjn, ?_⟩
        rw [Vector.getElem_push_lt hjn, hval]
        by_cases hi : i < Reg.count
        · rw [Reg.slotMatches_of_lt hi]
          simp only [EffectPart.ofSlot, hi, ↓reduceIte] at hvalid ⊢
          cases hr : Reg.ofIndex i with
          | flag f =>
            simp only [hr, EffectPart.ofReg, EffectPart.Valid] at hvalid ⊢
            obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hvalid t)
            have hflag := hholds.flag f
            rw [hb] at hflag
            simp only [EffectPart.value, hb, Option.getD_some, Reg.read]
            rw [show (StatusFlags.ofRFLAGS t'.RFLAGS).get f = b from hflag]
          | _ =>
            simp only [hr, EffectPart.ofReg] at hvalid ⊢
            obtain ⟨hnf, hncc, hcs⟩ := hvalid
            simp only [EffectPart.value]
            refine (writtenValue_of_holds hnf hncc (Write.allHold_iff.mp hholds.writes) hfull ?_).symm
            have hmem := (facts.components t _ (Reg.component_isMem _)).mpr hcs
            rcases Effect.mem_components.mp hmem with h | ⟨-, h⟩ | h
            · exact h
            · exact absurd h (Reg.component_ne_flags hnf)
            · exact absurd h (Reg.component_ne_rip _)
        · simp only [EffectPart.ofSlot, hi, ↓reduceIte] at hvalid ⊢
          obtain ⟨-, hcs⟩ := hvalid
          simp only [Reg.slotMatches, hi, ↓reduceIte, EffectPart.get_regLow8]
          have hwritten : (Reg.gpr (BitVec.ofNat 5 (i - Reg.count))).read t' =
              writtenValue (.gpr (BitVec.ofNat 5 (i - Reg.count))) (e t).writes := by
            refine writtenValue_of_holds rfl (by rintro ⟨⟩) (Write.allHold_iff.mp hholds.writes) hfull ?_
            have hmem := (facts.components t (.reg (BitVec.ofNat 5 (i - Reg.count))) rfl).mpr hcs
            rcases Effect.mem_components.mp hmem with h | ⟨-, h⟩ | h
            · exact h
            · exact absurd h (Reg.component_ne_flags (r := .gpr _) rfl)
            · exact absurd h (Reg.component_ne_rip (.gpr _))
          have h8 := congrArg (Value.get 8) hwritten
          exact h8.symm
      · obtain ⟨hjn, hval⟩ := hat i j hρ
        refine ⟨Nat.lt_succ_of_lt hjn, ?_⟩
        rw [Vector.getElem_push_lt hjn]
        have hkeep : (Reg.ofIndex (Reg.slotIndex i)).read t' =
            (Reg.ofIndex (Reg.slotIndex i)).read t :=
          Reg.read_of_agreesExcept hholds.agrees fun hc => hnc
            ((facts.components t _ (Reg.component_isMem _)).mp hc)
        by_cases hi : i < Reg.count
        · have hsi : Reg.slotIndex i = i := by simp [Reg.slotIndex, hi]
          rw [hsi] at hkeep
          rw [Reg.slotMatches_of_lt hi] at hval ⊢
          exact hval.trans hkeep.symm
        · have hsi : Reg.slotIndex i = i - Reg.count := by simp [Reg.slotIndex, hi]
          have hg : i - Reg.count < 16 := by omega
          have hof : Reg.ofIndex (i - Reg.count) = .gpr (BitVec.ofNat 5 (i - Reg.count)) := by
            simp [Reg.ofIndex, hg]
          rw [hsi, hof] at hkeep
          simp only [Reg.slotMatches, hi, ↓reduceIte] at hval ⊢
          have h8 := congrArg (Value.get 8) hkeep
          exact hval.trans h8.symm
  · cases heval

section

variable [Bindings] {code : CodeMap} {n : Nat}

/-- An instruction's `exec` operation and its run on the bare machine (`exec_holds`, with the run
of the instruction's specification): the machine runs to a state ready to step, with the code in
memory, whose memory is the store after the operation, related by the register map after the
instruction. -/
theorem exec_run {ρ ρ' : RegMap} {p : BitVec 64} {ib : List UInt8} {pre : RamState → Prop}
    {e : RamState → Effect} {R : List Reg} {F : List StatusFlag} {cs : List Component}
    {outs : List (EffectPart × Nat)} (spec : InstrSpec p ib pre e R F cs)
    {args : Vector (Fin n) (Reg.operands R F).length}
    (hargs : operandsOk ρ (Reg.operands R F) args = true) (remap : RemapOk ρ outs cs ρ')
    {regs : Values Value n} {t : RamState} (hrip : t.RIP = p) (hat : At ρ regs t)
    (hready : ReadyToStep t) (hsse : Prelude.SupportedSSE Bindings.processor t)
    (hcode : CodeIn code t) (hib : ∀ x ∈ codeRange p ib, x ∈ code)
    (houts : ∀ oj ∈ outs,
      EffectPart.Valid e cs oj.1 ∧ ∃ h : oj.2 < n, regs[oj.2] = oj.1.value (e t) t)
    {v : Value} {mem' : Ram}
    (heval : (Op.exec p pre e (Reg.operands R F)).eval code (regs.select args) t.external =
      some (v, mem')) :
    pre t ∧ ∃ m t', Runs (onlyAt (codeRange p ib) t.RIP) (m + 1) t t' ∧ ReadyToStep t' ∧
      (e t).Holds t t' ∧
      mem' = t'.external ∧ Prelude.SupportedSSE Bindings.processor t' ∧ CodeIn code t' ∧
      At ρ' (regs.push v) t' := by
  obtain ⟨hpre, ⟨havoid, hpresent⟩, hmem, hat'⟩ :=
    exec_holds spec.facts hargs remap hrip hat houts heval
  obtain ⟨m, t', hrun, hready', hholds⟩ := spec.run t hready (hcode.mono hib) hpre
  exact ⟨hpre, m, t', hrun, hready', hholds,
    hmem.trans (external_eq_of_holds hholds (spec.isLocal.full t) hpresent).symm,
    SupportedSSE.of_agreesExcept hholds.agrees hsse, hholds.codeIn havoid hcode, hat' t' hholds⟩

end

end X86Proofs.Lift
