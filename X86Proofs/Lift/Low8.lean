import X86Proofs.Lift.InstrOn
import X86Proofs.Lift.Footprint

/-!
# Low-8-bit GPR tracking for narrow byte writes and reads

When compiled code writes the low byte of an otherwise unknown general-purpose register (for
example `setbe r10b` after a call whose signature does not return `r10`), the instruction's x86
effect merges the byte into the unknown upper 56 bits (`mergeGPR 8 b old`). If every downstream
read of `r10` before overwrite or death only inspects its low 8 bits (such as `test r10b, r10b`,
`cmp r10b, imm8`, `movzx eax, r10b`, `mov [am], r10b`, or 8-bit ALU ops), the lifted IR tracks
`r10` in low-8-bit register-map slot `Reg.count + 10` (`EffectPart.regLow8 10`) without needing
`r10`'s upper 56 bits at entry or at the write.

- `ModLow8 D L8 s₁ s₂`: equivalence relation between states that agree everywhere except that
  GPRs in `D` may hold arbitrary 64-bit values and GPRs in `L8` need only agree on their low 8
  bits.
- `state_operands_modLow8`: if `operandsOkLow8 ρ L8 (filterDrop D L) args = true` and `At ρ regs t`,
  then `ModLow8 D L8 (Op.state p (filterDrop D L) (regs.select args) t.external) (stateOf p (entriesOf L t) t.external)`.
- `ModLow8Invar D L8 f`: a function or proposition `f : X86.State σ → α` is invariant under
  `ModLow8 D L8` when it is invariant under overwriting each `g ∈ D` arbitrarily and overwriting
  each `g ∈ L8` with any 64-bit value having the same low 8 bits.
- `InstrInsideOn.outLow8`, `InstrInsideOn.execLow8`, `InstrLastInside.outLow8`,
  `InstrLastInside.execWithLow8`, `InstrLastInside.execLow8`: lockstep rules for instructions that
  drop unknown overwritten GPRs `D` and/or consume low-8-only GPRs `L8`.
- `lift_low8`: tactic discharging `ModLow8Invar` and `ModLow8Exec` goals for concrete x86 effects.
-/

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

variable {σ : Type} [PhysicalMemory σ]

/-! ## GPR write / read helper lemmas -/

theorem Operand.write_write_reg64_self (g : BitVec 5) (s : X86.State σ) (x y : BitVec 64) :
    (Operand.reg g : Operand 64).write ((Operand.reg g : Operand 64).write s x) y =
      (Operand.reg g : Operand 64).write s y := by
  simp [Operand.write, mergeGPR_64, Vector.set_set]

theorem Operand.read_reg64_write_reg64_self (g : BitVec 5) (s : X86.State σ) (x : BitVec 64) :
    (Operand.reg g : Operand 64).read ((Operand.reg g : Operand 64).write s x) = x := by
  simp [Operand.read, Operand.write, mergeGPR_64]

theorem Operand.read_reg_write_reg64_ne {n : Nat} {r g : BitVec 5} (hne : r ≠ g)
    (s : X86.State σ) (x : BitVec 64) :
    (Operand.reg r : Operand n).read ((Operand.reg g : Operand 64).write s x) =
      (Operand.reg r : Operand n).read s := by
  have h := Reg.read_write_ne (r := .gpr r) (r' := .gpr g) (fun h => hne (Reg.gpr.inj h)) ⟨64, x⟩ s
  have h' := congrArg (Value.get n) h
  simpa [Reg.read, Reg.write, Value.get, Operand.read] using h'

theorem Operand.read_reg8_write_reg64_self (g : BitVec 5) (s : X86.State σ) (x : BitVec 64) :
    (Operand.reg g : Operand 8).read ((Operand.reg g : Operand 64).write s x) = x.setWidth 8 := by
  simp [Operand.read, Operand.write, mergeGPR_64]

theorem Operand.read_reg8_eq_setWidth (g : BitVec 5) (s : X86.State σ) :
    (Operand.reg g : Operand 8).read s = ((Operand.reg g : Operand 64).read s).setWidth 8 := by
  simp [Operand.read]

theorem Operand.read_mem_write_reg64 {n : Nat} (a : BitVec 64) (g : BitVec 5)
    (s : X86.State σ) (x : BitVec 64) :
    (Operand.mem a : Operand n).read ((Operand.reg g : Operand 64).write s x) =
      (Operand.mem a : Operand n).read s := rfl

theorem Operand.read_byteReg_0 (s : X86.State σ) :
    (Operand.byteReg 0).read s = ((Operand.reg 0 : Operand 64).read s).setWidth 8 := by
  simp [Operand.read_byteReg_get, byteRegGpr, Reg.read, Value.get]

theorem Operand.read_byteReg_1 (s : X86.State σ) :
    (Operand.byteReg 1).read s = ((Operand.reg 1 : Operand 64).read s).setWidth 8 := by
  simp [Operand.read_byteReg_get, byteRegGpr, Reg.read, Value.get]

theorem Operand.read_byteReg_2 (s : X86.State σ) :
    (Operand.byteReg 2).read s = ((Operand.reg 2 : Operand 64).read s).setWidth 8 := by
  simp [Operand.read_byteReg_get, byteRegGpr, Reg.read, Value.get]

theorem Operand.read_byteReg_3 (s : X86.State σ) :
    (Operand.byteReg 3).read s = ((Operand.reg 3 : Operand 64).read s).setWidth 8 := by
  simp [Operand.read_byteReg_get, byteRegGpr, Reg.read, Value.get]

theorem Operand.read_byteReg_4 (s : X86.State σ) :
    (Operand.byteReg 4).read s = ((Operand.reg 0 : Operand 64).read s).extractLsb' 8 8 := by
  simp [Operand.read_byteReg_get, byteRegGpr, Reg.read, Value.get]

theorem Operand.read_byteReg_5 (s : X86.State σ) :
    (Operand.byteReg 5).read s = ((Operand.reg 1 : Operand 64).read s).extractLsb' 8 8 := by
  simp [Operand.read_byteReg_get, byteRegGpr, Reg.read, Value.get]

theorem Operand.read_byteReg_6 (s : X86.State σ) :
    (Operand.byteReg 6).read s = ((Operand.reg 2 : Operand 64).read s).extractLsb' 8 8 := by
  simp [Operand.read_byteReg_get, byteRegGpr, Reg.read, Value.get]

theorem Operand.read_byteReg_7 (s : X86.State σ) :
    (Operand.byteReg 7).read s = ((Operand.reg 3 : Operand 64).read s).extractLsb' 8 8 := by
  simp [Operand.read_byteReg_get, byteRegGpr, Reg.read, Value.get]

theorem mergeByteReg_0 (v : BitVec 8) (old : BitVec 64) : mergeByteReg 0 v old = mergeGPR 8 v old := rfl
theorem mergeByteReg_1 (v : BitVec 8) (old : BitVec 64) : mergeByteReg 1 v old = mergeGPR 8 v old := rfl
theorem mergeByteReg_2 (v : BitVec 8) (old : BitVec 64) : mergeByteReg 2 v old = mergeGPR 8 v old := rfl
theorem mergeByteReg_3 (v : BitVec 8) (old : BitVec 64) : mergeByteReg 3 v old = mergeGPR 8 v old := rfl

theorem byteRegGpr_0 : byteRegGpr 0 = 0 := rfl
theorem byteRegGpr_1 : byteRegGpr 1 = 1 := rfl
theorem byteRegGpr_2 : byteRegGpr 2 = 2 := rfl
theorem byteRegGpr_3 : byteRegGpr 3 = 3 := rfl
theorem byteRegGpr_4 : byteRegGpr 4 = 0 := rfl
theorem byteRegGpr_5 : byteRegGpr 5 = 1 := rfl
theorem byteRegGpr_6 : byteRegGpr 6 = 2 := rfl
theorem byteRegGpr_7 : byteRegGpr 7 = 3 := rfl

theorem Operand.write_reg64_comm {r g : BitVec 5} (hne : r ≠ g) (s : X86.State σ)
    (x y : BitVec 64) :
    (Operand.reg r : Operand 64).write ((Operand.reg g : Operand 64).write s y) x =
      (Operand.reg g : Operand 64).write ((Operand.reg r : Operand 64).write s x) y := by
  simp only [Operand.write, mergeGPR_64]
  congr 1
  exact Vector.set_comm y x (Fin.val_ne_of_ne (gprIndex_ne (Ne.symm hne)))

theorem Reg.write_comm_reg64 {r : Reg} {g : BitVec 5} (hne : r ≠ .gpr g) (v : Value)
    (x : BitVec 64) (s : X86.State σ) :
    r.write v ((Operand.reg g : Operand 64).write s x) =
      (Operand.reg g : Operand 64).write (r.write v s) x := by
  cases r with
  | gpr r' =>
    have hne' : r' ≠ g := fun h => hne (h ▸ rfl)
    exact Operand.write_reg64_comm hne' s (v.get 64) x
  | flag _ | df | xmm _ | mxcsr | fpr _ | fsw | fcc | ftw | fcw | fpuPtr | fsBase | gsBase =>
    simp [Reg.write, Operand.write]

theorem Reg.read_reg64_write_ne {r : Reg} {g : BitVec 5} (hne : r ≠ .gpr g) (v : Value)
    (s : X86.State σ) :
    (Operand.reg g : Operand 64).read (r.write v s) = (Operand.reg g : Operand 64).read s := by
  have h := Reg.read_write_ne (r := .gpr g) (r' := r) (Ne.symm hne) v s
  simp only [Reg.read, Value.mk.injEq, heq_eq_eq, true_and] at h
  exact h

theorem Value.get_get_of_le (v : Value) {m n : Nat} (h : m ≤ n) :
    (v.get n).setWidth m = v.get m :=
  BitVec.setWidth_setWidth_of_le _ h

theorem Value.get_mk_low8 (n m : Nat) (x : BitVec n) : (⟨n, x⟩ : Value).get m = x.setWidth m :=
  rfl

theorem Operand.write_reg64_RFLAGS (g : BitVec 5) (s : X86.State σ) (x : BitVec 64) :
    ((Operand.reg g : Operand 64).write s x).RFLAGS = s.RFLAGS := rfl

theorem applyWrites_external_of_noMem_any (t : X86.State σ) {ws : List Write}
    (h : ∀ w ∈ ws, w.component.isMem = false) :
    (applyWrites t ws).external = t.external := by
  induction ws generalizing t with
  | nil => rfl
  | cons w ws ih =>
    rw [applyWrites_cons, ih _ (fun w' hw' => h w' (List.mem_cons_of_mem _ hw'))]
    have hw := h w List.mem_cons_self
    rcases w with @⟨n, dst, val⟩
    cases dst <;> simp [Write.component, Operand.component, Component.isMem] at hw <;> rfl

/-! ## Equivalence up to dropped GPRs `D` and upper 56 bits of `L8` -/

/-- `ModLow8 D L8 s₁ s₂`: states `s₁` and `s₂` are identical except that GPRs in `D` may hold
arbitrary 64-bit values and GPRs in `L8` may differ in bits 8..63 (same low 8 bits). -/
inductive ModLow8 (D L8 : List (BitVec 5)) : X86.State σ → X86.State σ → Prop where
  | refl (s : X86.State σ) : ModLow8 D L8 s s
  | symm {s₁ s₂ : X86.State σ} : ModLow8 D L8 s₁ s₂ → ModLow8 D L8 s₂ s₁
  | trans {s₁ s₂ s₃ : X86.State σ} : ModLow8 D L8 s₁ s₂ → ModLow8 D L8 s₂ s₃ → ModLow8 D L8 s₁ s₃
  | writeDrop (s : X86.State σ) (g : BitVec 5) (hg : g ∈ D) (x : BitVec 64) :
      ModLow8 D L8 ((Operand.reg g : Operand 64).write s x) s
  | writeHigh (s : X86.State σ) (g : BitVec 5) (hg : g ∈ L8) (x : BitVec 64)
      (hx : x.setWidth 8 = ((Operand.reg g : Operand 64).read s).setWidth 8) :
      ModLow8 D L8 ((Operand.reg g : Operand 64).write s x) s

theorem ModLow8.rip {D L8 : List (BitVec 5)} {s₁ s₂ : X86.State σ} (h : ModLow8 D L8 s₁ s₂) :
    s₁.RIP = s₂.RIP := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | writeDrop => rfl
  | writeHigh => rfl

theorem ModLow8.external {D L8 : List (BitVec 5)} {s₁ s₂ : X86.State σ} (h : ModLow8 D L8 s₁ s₂) :
    s₁.external = s₂.external := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | writeDrop => rfl
  | writeHigh => rfl

theorem ModLow8.rflags {D L8 : List (BitVec 5)} {s₁ s₂ : X86.State σ} (h : ModLow8 D L8 s₁ s₂) :
    s₁.RFLAGS = s₂.RFLAGS := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | writeDrop => rfl
  | writeHigh => rfl

theorem ModLow8.write_reg {D L8 : List (BitVec 5)} {s₁ s₂ : X86.State σ} (h : ModLow8 D L8 s₁ s₂)
    (r : Reg) (v : Value) : ModLow8 D L8 (r.write v s₁) (r.write v s₂) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | writeDrop s g hg x =>
    by_cases hrg : r = .gpr g
    · subst hrg
      simp only [Reg.write, Operand.write_write_reg64_self]
      exact .refl _
    · rw [Reg.write_comm_reg64 hrg v x s]
      exact .writeDrop (r.write v s) g hg x
  | writeHigh s g hg x hx =>
    by_cases hrg : r = .gpr g
    · subst hrg
      simp only [Reg.write, Operand.write_write_reg64_self]
      exact .refl _
    · rw [Reg.write_comm_reg64 hrg v x s]
      exact .writeHigh (r.write v s) g hg x (by rw [Reg.read_reg64_write_ne hrg v s]; exact hx)

private theorem state_operands_modLow8_aux {ρ : RegMap} {D L8 : List (BitVec 5)} {n : Nat}
    {regs : Values Value n} {t : X86.State σ} (hat : At ρ regs t) (p : BitVec 64) :
    ∀ (L : List Reg) (args : List (Fin n)),
      args.length = (filterDrop D L).length →
      ((filterDrop D L).zip args).all (fun e =>
        e.1.isTracked &&
          (ρ.has e.1.index e.2.val ||
            match e.1 with
            | .gpr g => L8.any (· == g) && ρ.has (Reg.count + g.toNat) e.2.val
            | _ => false)) = true →
      ModLow8 D L8 (stateOf p ((filterDrop D L).zip (args.map fun i => regs[i])) t.external)
                   (stateOf p (entriesOf L t) t.external)
  | [], [], _, _ => .refl _
  | [], _ :: _, hlen, _ => by simp [filterDrop] at hlen
  | r :: rs, args, hlen, hargs => by
    cases hkeep : (match r with | .gpr g => !D.any (· == g) | _ => true) with
    | false =>
      cases r with
      | gpr g =>
        have hfd : filterDrop D (Reg.gpr g :: rs) = filterDrop D rs := by
          simp [filterDrop, hkeep]
        rw [hfd] at hlen hargs ⊢
        have ih := state_operands_modLow8_aux hat p rs args hlen hargs
        simp only [Bool.not_eq_false', List.any_eq_true, beq_iff_eq] at hkeep
        obtain ⟨g', hg', hgg'⟩ := hkeep
        subst hgg'
        have hcons : stateOf p (entriesOf (Reg.gpr g' :: rs) t) t.external =
            (Operand.reg g' : Operand 64).write (stateOf p (entriesOf rs t) t.external)
              (((Reg.gpr g').read t).get 64) := rfl
        rw [hcons]
        exact ih.trans (.symm (.writeDrop _ g' hg' _))
      | _ => cases hkeep
    | true =>
      have hfd : filterDrop D (r :: rs) = r :: filterDrop D rs := by
        cases r with
        | gpr g => simp [filterDrop, hkeep]
        | _ => simp [filterDrop]
      rw [hfd] at hlen hargs ⊢
      cases args with
      | nil => simp at hlen
      | cons a rest =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, Bool.or_eq_true] at hargs
        obtain ⟨⟨htr, hor⟩, hrest⟩ := hargs
        have ih := state_operands_modLow8_aux hat p rs rest hlen hrest
        have hstep := ih.write_reg r (r.read t)
        have hlhs : stateOf p ((r :: filterDrop D rs).zip ((a :: rest).map fun i => regs[i]))
              t.external =
            r.write regs[a] (stateOf p ((filterDrop D rs).zip (rest.map fun i => regs[i]))
              t.external) := rfl
        have hrhs : stateOf p (entriesOf (r :: rs) t) t.external =
            r.write (r.read t) (stateOf p (entriesOf rs t) t.external) := rfl
        rw [hlhs, hrhs]
        rcases hor with hfull | hlow
        · obtain ⟨_, hv⟩ := hat _ _ (RegMap.has_iff.mp hfull)
          have hveq : regs[a] = r.read t := by
            have := (Reg.slotMatches_of_lt (Reg.index_lt_count htr)).mp hv
            rwa [Reg.ofIndex_index htr] at this
          rw [hveq]
          exact hstep
        · cases r with
          | gpr g =>
            simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hlow
            obtain ⟨⟨g', hg', hgg'⟩, hρ⟩ := hlow
            subst hgg'
            obtain ⟨_, hv⟩ := hat _ _ (RegMap.has_iff.mp hρ)
            have hnot : ¬ Reg.count + g'.toNat < Reg.count := by omega
            simp only [Reg.slotMatches, hnot, ↓reduceIte, Nat.add_sub_cancel_left] at hv
            have hbv : BitVec.ofNat 5 g'.toNat = g' := by simp
            rw [hbv] at hv
            have hw2 : (Reg.gpr g').write regs[a] (stateOf p ((filterDrop D rs).zip
                  (rest.map fun i => regs[i])) t.external) =
                (Operand.reg g' : Operand 64).write
                  ((Reg.gpr g').write ((Reg.gpr g').read t) (stateOf p ((filterDrop D rs).zip
                    (rest.map fun i => regs[i])) t.external))
                  (regs[a].get 64) := by
              simp only [Reg.write, Operand.write_write_reg64_self]
            rw [hw2]
            refine ModLow8.trans (.writeHigh _ g' hg' (regs[a].get 64) ?_) hstep
            rw [Value.get_get_of_le _ (by decide)]
            have hv' : regs[a].get 8 = ((Operand.reg g' : Operand 64).read t).setWidth 8 := hv
            rw [hv']
            simp [Reg.write, Reg.read]
          | _ => cases hlow

/-- Operands checked by `operandsOkLow8` on `filterDrop D L` build an instruction state equivalent
to `stateOf p (entriesOf L t) t.external` up to `ModLow8 D L8`. -/
theorem state_operands_modLow8 {ρ : RegMap} {D L8 : List (BitVec 5)} {L : List Reg} {n : Nat}
    {args : Vector (Fin n) (filterDrop D L).length}
    (hargs : operandsOkLow8 ρ L8 (filterDrop D L) args = true)
    {regs : Values Value n} {t : X86.State σ} (hat : At ρ regs t) (p : BitVec 64) :
    ModLow8 D L8 (Op.state p (filterDrop D L) (regs.select args) t.external)
                 (stateOf p (entriesOf L t) t.external) := by
  unfold Op.state
  have hsel : (regs.select args).toList = args.toList.map fun i => regs[i] := by
    apply List.ext_getElem
    · simp
    · intro j h₁ h₂
      simp [Values.select]
  rw [hsel]
  exact state_operands_modLow8_aux hat p L args.toList (by simp) hargs

/-! ## Invariance under `ModLow8` -/

/-- A function or proposition `f : X86.State σ → α` is invariant under changing GPRs in `D`
arbitrarily and changing bits 8..63 of GPRs in `L8`. -/
def ModLow8Invar {α : Sort u} (D L8 : List (BitVec 5)) (f : X86.State σ → α) : Prop :=
  (∀ g ∈ D, ∀ (s : X86.State σ) (x : BitVec 64),
    f ((Operand.reg g : Operand 64).write s x) = f s) ∧
  (∀ g ∈ L8, ∀ (s : X86.State σ) (x : BitVec 64),
    x.setWidth 8 = ((Operand.reg g : Operand 64).read s).setWidth 8 →
    f ((Operand.reg g : Operand 64).write s x) = f s)

theorem ModLow8Invar.eq {α : Sort u} {D L8 : List (BitVec 5)} {f : X86.State σ → α}
    (hf : ModLow8Invar D L8 f) {s₁ s₂ : X86.State σ} (h : ModLow8 D L8 s₁ s₂) :
    f s₁ = f s₂ := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | writeDrop s g hg x => exact hf.1 g hg s x
  | writeHigh s g hg x hx => exact hf.2 g hg s x hx

/-- What `execLow8` needs of `pre` and `e` under `ModLow8 D L8`: precondition, components, and
resulting external memory are invariant. -/
structure ModLow8Exec (D L8 : List (BitVec 5)) (pre : X86.State σ → Prop)
    (e : X86.State σ → Effect) : Prop where
  pre : ModLow8Invar D L8 pre
  components : ModLow8Invar D L8 (fun s => (e s).components)
  external : ModLow8Invar D L8 (fun s => (applyWrites s (e s).writes).external)

/-- Any instruction whose entire effect `e` and precondition `pre` are invariant under
`ModLow8 D L8` (such as `test r8, r8`, `cmp r8, ...`, `movzx`, `movsx`, `mov [am], r8`). -/
theorem ModLow8Exec.of_effect {D L8 : List (BitVec 5)} {pre : X86.State σ → Prop}
    {e : X86.State σ → Effect}
    (hpre : ModLow8Invar D L8 pre) (he : ModLow8Invar D L8 e) :
    ModLow8Exec D L8 pre e where
  pre := hpre
  components :=
    ⟨fun g hg s x => congrArg Effect.components (he.1 g hg s x),
     fun g hg s x hx => congrArg Effect.components (he.2 g hg s x hx)⟩
  external :=
    ⟨fun g hg s x => by
       dsimp only
       rw [he.1 g hg s x]
       exact applyWrites_external_congr (t := (Operand.reg g : Operand 64).write s x) (t' := s) rfl _,
     fun g hg s x hx => by
       dsimp only
       rw [he.2 g hg s x hx]
       exact applyWrites_external_congr (t := (Operand.reg g : Operand 64).write s x) (t' := s) rfl _⟩

/-- Any instruction that writes no memory, whose components and precondition are invariant under
`ModLow8 D L8` (such as `setcc r8`, `mov r8, imm8`, `mov r8, r8`, `mov r8, [am]`, 8-bit ALU). -/
theorem ModLow8Exec.of_noMem {D L8 : List (BitVec 5)} {pre : X86.State σ → Prop}
    {e : X86.State σ → Effect}
    (hpre : ModLow8Invar D L8 pre)
    (hcomp : ModLow8Invar D L8 (fun s => (e s).components))
    (hnoMem : ∀ s, ∀ w ∈ (e s).writes, w.component.isMem = false) :
    ModLow8Exec D L8 pre e where
  pre := hpre
  components := hcomp
  external :=
    ⟨fun g _ s x => by
       dsimp only
       rw [applyWrites_external_of_noMem_any _ (hnoMem _),
           applyWrites_external_of_noMem_any _ (hnoMem _)]
       rfl,
     fun g _ s x _ => by
       dsimp only
       rw [applyWrites_external_of_noMem_any _ (hnoMem _),
           applyWrites_external_of_noMem_any _ (hnoMem _)]
       rfl⟩

/-- Any instruction whose components contain no memory (proved via `lift_low8_nomem`) and whose
components and precondition are `ModLow8Invar`. -/
theorem ModLow8Exec.of_noMem_comp {D L8 : List (BitVec 5)} {pre : X86.State σ → Prop}
    {e : X86.State σ → Effect}
    (hpre : ModLow8Invar D L8 pre)
    (hcomp : ModLow8Invar D L8 (fun s => (e s).components))
    (hnoMem : ∀ s, ∀ c ∈ (e s).components, c.isMem = false) :
    ModLow8Exec D L8 pre e :=
  ModLow8Exec.of_noMem hpre hcomp
    (fun s w hw => hnoMem s w.component (Effect.mem_components.mpr (.inl ⟨w, hw, rfl⟩)))

/-- Any instruction whose components are a constant non-memory list (decided by `kernel_decide`)
and whose precondition is `ModLow8Invar` (e.g. `setcc r8`, `mov r8, ...`, `test r8`, `cmp r8`,
`movzx`, `movsx`, 8-bit ALU on registers). -/
theorem ModLow8Exec.of_const_components {D L8 : List (BitVec 5)} {pre : X86.State σ → Prop}
    {e : X86.State σ → Effect} {cs : List Component}
    (hpre : ModLow8Invar D L8 pre)
    (hcomp : ∀ s, (e s).components = cs)
    (hnoMem : cs.all (fun c => !c.isMem) = true) :
    ModLow8Exec D L8 pre e :=
  ModLow8Exec.of_noMem hpre
    ⟨fun _ _ _ _ => by dsimp only; rw [hcomp, hcomp],
     fun _ _ _ _ _ => by dsimp only; rw [hcomp, hcomp]⟩
    (fun s w hw => by
      have hmem : w.component ∈ cs := hcomp s ▸ Effect.mem_components.mpr (.inl ⟨w, hw, rfl⟩)
      have hall := List.all_eq_true.mp hnoMem w.component hmem
      simpa using hall)

/-- `ModLow8Invar` for an output of an effect whose entire effect is `ModLow8Invar` (for any
output `o`: `.reg`, `.regLow8`, `.flag`, `.target`). -/
theorem ModLow8Invar.out_of_effect {D L8 : List (BitVec 5)} {e : X86.State σ → Effect}
    (he : ModLow8Invar D L8 e) (o : EffectPart) :
    ModLow8Invar D L8 (fun s => o.value (e s) s) := by
  refine ⟨fun g hg s x => ?_, fun g hg s x hx => ?_⟩
  · dsimp only; rw [he.1 g hg s x]; cases o <;> rfl
  · dsimp only; rw [he.2 g hg s x hx]; cases o <;> rfl

/-! ## Precondition invariance helpers -/

/-- Whether a memory operand's address registers are disjoint from `D` and `L8`. -/
def addrDisjoint (am : AddrMode) (D L8 : List (BitVec 5)) : Bool :=
  (addrRegs am).all fun r => match r with
    | .gpr g => !D.any (· == g) && !L8.any (· == g)
    | _ => true

private theorem addr_write_reg64_of_not_mem (am : AddrMode) (q : BitVec 64) {g : BitVec 5}
    (h : .gpr g ∉ addrRegs am) (s : X86.State σ) (x : BitVec 64) :
    am.addr ((Operand.reg g : Operand 64).write s x) q = am.addr s q := by
  cases am with
  | base b d =>
    simp only [addrRegs, List.mem_singleton, Reg.gpr.injEq] at h
    simp only [AddrMode.addr, AddrMode.reg64, Operand.read_reg_write_reg64_ne (Ne.symm h)]
  | sib b idx sc d =>
    cases idx with
    | none =>
      simp only [addrRegs, List.mem_singleton, Reg.gpr.injEq] at h
      simp only [AddrMode.addr, AddrMode.reg64, Operand.read_reg_write_reg64_ne (Ne.symm h)]
    | some i =>
      simp only [addrRegs, List.mem_cons, List.not_mem_nil, Reg.gpr.injEq, not_or] at h
      simp only [AddrMode.addr, AddrMode.reg64, Operand.read_reg_write_reg64_ne (Ne.symm h.1),
        Operand.read_reg_write_reg64_ne (Ne.symm h.2.1)]
  | rip d => rfl
  | abs idx sc d =>
    cases idx with
    | none => rfl
    | some i =>
      simp only [addrRegs, List.mem_singleton, Reg.gpr.injEq] at h
      simp only [AddrMode.addr, AddrMode.reg64, Operand.read_reg_write_reg64_ne (Ne.symm h)]

theorem ModLow8Invar.addr {D L8 : List (BitVec 5)} {am : AddrMode} {q : BitVec 64}
    (h : addrDisjoint am D L8 = true) : ModLow8Invar D L8 (fun s : X86.State σ => am.addr s q) := by
  simp only [addrDisjoint, List.all_eq_true] at h
  refine ⟨fun g hg s x => addr_write_reg64_of_not_mem am q (fun hmem => ?_) s x,
    fun g hg s x _ => addr_write_reg64_of_not_mem am q (fun hmem => ?_) s x⟩
  · have := h _ hmem
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at this
    exact this.1 g hg rfl
  · have := h _ hmem
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at this
    exact this.2 g hg rfl

theorem ModLow8Invar.segAddr {D L8 : List (BitVec 5)} {seg : SegReg} {am : AddrMode}
    {q : BitVec 64} (h : addrDisjoint am D L8 = true) :
    ModLow8Invar D L8 (fun s : X86.State σ => segBase (SegReg.read seg s) + am.addr s q) := by
  have ha := ModLow8Invar.addr (σ := σ) (q := q) h
  refine ⟨fun g hg s x => ?_, fun g hg s x hx => ?_⟩
  · dsimp only; rw [show am.addr ((Operand.reg g : Operand 64).write s x) q = am.addr s q from ha.1 g hg s x]; cases seg <;> rfl
  · dsimp only; rw [show am.addr ((Operand.reg g : Operand 64).write s x) q = am.addr s q from ha.2 g hg s x hx]; cases seg <;> rfl

theorem ModLow8Invar.pre_rip {D L8 : List (BitVec 5)} {p : BitVec 64} :
    ModLow8Invar D L8 (fun s : X86.State σ => s.RIP = p) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem ModLow8Invar.pre_load {D L8 : List (BitVec 5)} {p : BitVec 64} {addr : RamState → BitVec 64}
    {len : Nat} (haddr : ModLow8Invar D L8 addr) :
    ModLow8Invar D L8 (LoadPre p addr len) := by
  refine ⟨fun g hg s x => propext ?_, fun g hg s x hx => propext ?_⟩
  · have ha := haddr.1 g hg s x
    exact ⟨fun ⟨hrip, hr⟩ => ⟨hrip, by rw [ha] at hr; exact hr.of_external_eq rfl⟩,
      fun ⟨hrip, hr⟩ => ⟨hrip, by rw [ha]; exact hr.of_external_eq rfl⟩⟩
  · have ha := haddr.2 g hg s x hx
    exact ⟨fun ⟨hrip, hr⟩ => ⟨hrip, by rw [ha] at hr; exact hr.of_external_eq rfl⟩,
      fun ⟨hrip, hr⟩ => ⟨hrip, by rw [ha]; exact hr.of_external_eq rfl⟩⟩

theorem ModLow8Invar.pre_store {D L8 : List (BitVec 5)} {p : BitVec 64} {codeLen : Nat}
    {addr : RamState → BitVec 64} {len : Nat} (haddr : ModLow8Invar D L8 addr) :
    ModLow8Invar D L8 (StorePre p codeLen addr len) := by
  refine ⟨fun g hg s x => propext ?_, fun g hg s x hx => propext ?_⟩
  · have ha := haddr.1 g hg s x
    exact ⟨fun ⟨hrip, hw, hap⟩ => ⟨hrip, by rw [ha] at hw; exact hw.of_external_eq rfl, by rwa [ha] at hap⟩,
      fun ⟨hrip, hw, hap⟩ => ⟨hrip, by rw [ha]; exact hw.of_external_eq rfl, by rwa [ha]⟩⟩
  · have ha := haddr.2 g hg s x hx
    exact ⟨fun ⟨hrip, hw, hap⟩ => ⟨hrip, by rw [ha] at hw; exact hw.of_external_eq rfl, by rwa [ha] at hap⟩,
      fun ⟨hrip, hw, hap⟩ => ⟨hrip, by rw [ha]; exact hw.of_external_eq rfl, by rwa [ha]⟩⟩

section DataPre

variable [Bindings] [X86.Helpers.Translate_Linear_To_Physical.Semantics σ]
  [X86.Helpers.Handle_Vectored_Event.Semantics σ]
  [MemoryModel σ] [DataModel σ]

theorem ModLow8Invar.pre_dataLoad {D L8 : List (BitVec 5)} {p : BitVec 64}
    {addr : X86.State σ → BitVec 64} {len : Nat} (haddr : ModLow8Invar D L8 addr) :
    ModLow8Invar D L8 (DataLoadPre p addr len) := by
  refine ⟨fun g hg s x => propext ?_, fun g hg s x hx => propext ?_⟩
  · have ha := haddr.1 g hg s x
    exact ⟨fun ⟨hrip, hr⟩ => ⟨hrip, by rw [ha] at hr; exact hr.of_external_eq rfl⟩,
      fun ⟨hrip, hr⟩ => ⟨hrip, by rw [ha]; exact hr.of_external_eq rfl⟩⟩
  · have ha := haddr.2 g hg s x hx
    exact ⟨fun ⟨hrip, hr⟩ => ⟨hrip, by rw [ha] at hr; exact hr.of_external_eq rfl⟩,
      fun ⟨hrip, hr⟩ => ⟨hrip, by rw [ha]; exact hr.of_external_eq rfl⟩⟩

theorem ModLow8Invar.pre_dataStore {D L8 : List (BitVec 5)} {p : BitVec 64}
    {addr : X86.State σ → BitVec 64} {len : Nat} (haddr : ModLow8Invar D L8 addr) :
    ModLow8Invar D L8 (DataStorePre p addr len) := by
  refine ⟨fun g hg s x => propext ?_, fun g hg s x hx => propext ?_⟩
  · have ha := haddr.1 g hg s x
    exact ⟨fun ⟨hrip, hw⟩ => ⟨hrip, by rw [ha] at hw; exact hw.of_external_eq rfl⟩,
      fun ⟨hrip, hw⟩ => ⟨hrip, by rw [ha]; exact hw.of_external_eq rfl⟩⟩
  · have ha := haddr.2 g hg s x hx
    exact ⟨fun ⟨hrip, hw⟩ => ⟨hrip, by rw [ha] at hw; exact hw.of_external_eq rfl⟩,
      fun ⟨hrip, hw⟩ => ⟨hrip, by rw [ha]; exact hw.of_external_eq rfl⟩⟩

theorem ModLow8Invar.pre_dataRmw {D L8 : List (BitVec 5)} {p : BitVec 64}
    {addr : X86.State σ → BitVec 64} {len : Nat} (haddr : ModLow8Invar D L8 addr) :
    ModLow8Invar D L8 (DataRmwPre p addr len) := by
  refine ⟨fun g hg s x => propext ?_, fun g hg s x hx => propext ?_⟩
  · have ha := haddr.1 g hg s x
    exact ⟨fun ⟨hrip, hw, hrmw⟩ => ⟨hrip, by rw [ha] at hw; exact hw.of_external_eq rfl, by rwa [ha] at hrmw⟩,
      fun ⟨hrip, hw, hrmw⟩ => ⟨hrip, by rw [ha]; exact hw.of_external_eq rfl, by rwa [ha]⟩⟩
  · have ha := haddr.2 g hg s x hx
    exact ⟨fun ⟨hrip, hw, hrmw⟩ => ⟨hrip, by rw [ha] at hw; exact hw.of_external_eq rfl, by rwa [ha] at hrmw⟩,
      fun ⟨hrip, hw, hrmw⟩ => ⟨hrip, by rw [ha]; exact hw.of_external_eq rfl, by rwa [ha]⟩⟩

end DataPre

/-! ## Lockstep rules for low-8-bit instructions -/

section Rules

variable [MemoryLayout σ] [WriteGuard σ] {M : InstrMachine σ} {code blockCode : CodeMap} {n m : Nat}

/-- `exec_holds` when the `exec` operation drops unknown overwritten GPRs `D` and accepts low-8
slots for GPRs in `L8`. -/
theorem exec_holds_low8 {ρ ρ' : RegMap} {D L8 : List (BitVec 5)} {p : BitVec 64}
    {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {R : List Reg}
    {F : List StatusFlag} {cs : List Component} {outs : List (EffectPart × Nat)}
    (facts : InstrFacts p pre e R F cs) (hmod : ModLow8Exec D L8 pre e)
    {args : Vector (Fin n) (filterDrop D (Reg.operands R F)).length}
    (hargs : operandsOkLow8 ρ L8 (filterDrop D (Reg.operands R F)) args = true)
    (remap : RemapOk ρ outs cs ρ')
    {regs : Values Value n} {t : X86.State σ} (hrip : t.RIP = p) (hat : At ρ regs t)
    (houts : ∀ oj ∈ outs,
      EffectPart.Valid e cs oj.1 ∧ ∃ h : oj.2 < n, regs[oj.2] = oj.1.value (e t) t)
    {v : Value} {mem' : σ}
    (heval : (OpOn.exec p pre e (filterDrop D (Reg.operands R F))).eval code (regs.select args)
      t.external = some (v, mem')) :
    pre (stateOf p (entriesOf (Reg.operands R F) t) t.external) ∧
      pre t ∧ WriteGuard.WritesOk code (e t).components t.external ∧
      mem' = (applyWrites t (e t).writes).external ∧
      ∀ t', (e t).Holds t t' → At ρ' (regs.push v) t' := by
  have hm := state_operands_modLow8 hargs hat p
  simp only [OpOn.eval] at heval
  split at heval
  · rename_i hguard
    obtain ⟨hpre₁, hok₁⟩ := hguard
    cases heval
    have hpre_full : pre (stateOf p (entriesOf (Reg.operands R F) t) t.external) :=
      (hmod.pre.eq hm) ▸ hpre₁
    have hpre := facts.pre t hrip hpre_full
    have hcomp_op : (e (Op.state p (filterDrop D (Reg.operands R F)) (regs.select args)
        t.external)).components =
        (e (stateOf p (entriesOf (Reg.operands R F) t) t.external)).components :=
      hmod.components.eq hm
    have hext_op : (applyWrites (Op.state p (filterDrop D (Reg.operands R F)) (regs.select args)
        t.external) (e (Op.state p (filterDrop D (Reg.operands R F)) (regs.select args)
        t.external)).writes).external =
        (applyWrites (stateOf p (entriesOf (Reg.operands R F) t) t.external)
          (e (stateOf p (entriesOf (Reg.operands R F) t) t.external)).writes).external :=
      hmod.external.eq hm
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
    refine ⟨hpre_full, hpre, by rw [hcomp, ← hcomp_op]; exact hok₁, ?_, fun t' hholds => ?_⟩
    · rw [hext_op, hwrites]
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
          exact (congrArg (Value.get 8) hwritten).symm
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
          exact hval.trans (congrArg (Value.get 8) hkeep).symm
  · cases heval

theorem exec_step_low8 {ρ ρ' : RegMap} {D L8 : List (BitVec 5)} {p : BitVec 64} {ib : List UInt8}
    {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {R : List Reg} {F : List StatusFlag}
    {cs : List Component} {outs : List (EffectPart × Nat)}
    (facts : InstrFacts p pre e R F cs) (hmod : ModLow8Exec D L8 pre e)
    (run : M.RunsEffect code blockCode p ib (Reg.operands R F) pre e)
    {args : Vector (Fin n) (filterDrop D (Reg.operands R F)).length}
    (hargs : operandsOkLow8 ρ L8 (filterDrop D (Reg.operands R F)) args = true)
    (remap : remapOk ρ outs cs ρ' = true)
    {regs : Values Value n} {t : X86.State σ} (hrip : t.RIP = p) (hat : At ρ regs t)
    (hready : M.Ready code t) (hcode : CodeIn code t) (hib : ∀ x ∈ codeRange p ib, x ∈ blockCode)
    (hblock : ∀ x ∈ blockCode, x ∈ code)
    (houts : ∀ oj ∈ outs,
      EffectPart.Valid e cs oj.1 ∧ ∃ h : oj.2 < n, regs[oj.2] = oj.1.value (e t) t)
    {v : Value} {mem' : σ}
    (heval : (OpOn.exec p pre e (filterDrop D (Reg.operands R F))).eval code (regs.select args)
      t.external = some (v, mem')) :
    pre t ∧ M.Step blockCode t fun u => M.Ready code u ∧ CodeIn code u ∧ u.external = mem' ∧
      u.RIP = (e t).rip ∧ At ρ' (regs.push v) u := by
  have he := facts.effect_clearRep t
  obtain ⟨hpre', hpre_cr, hok, hmem, hrel⟩ := exec_holds_low8 facts hmod hargs (remapOk_spec remap)
    (t := clearRep t) hrip hat.to_clearRep (fun oj hoj => by
      rw [he, EffectPart.value_clearRep]
      exact houts oj hoj) heval
  rw [he] at hok hmem hrel
  have hent_cr : entriesOf (Reg.operands R F) (clearRep t) = entriesOf (Reg.operands R F) t := by
    simp [entriesOf, Reg.read_clearRep]
  rw [hent_cr] at hpre'
  have hpre := facts.pre t hrip hpre'
  refine ⟨hpre, M.mono (run t hrip hready hcode hib hblock hpre hpre' hok) ?_⟩
  rintro u ⟨hready', hcode', hholds, hext⟩
  refine ⟨hready', hcode', ?_, hholds.rip, At.of_clearRep (hrel _ hholds)⟩
  rw [hext, hmem]
  exact applyWrites_external_congr (show t.external = (clearRep t).external from rfl) _

/-- `InstrInsideOn.out` when dropping unknown overwritten GPRs `D` and/or reading low-8 GPRs `L8`. -/
theorem InstrInsideOn.outLow8 {ρ ρ' : RegMap} {D L8 : List (BitVec 5)} {p p' : BitVec 64}
    {ib : List UInt8} {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {R : List Reg}
    {F : List StatusFlag} {cs : List Component} {outs : List (EffectPart × Nat)}
    (facts : InstrFacts p pre e R F cs) (o : EffectPart) (valid : EffectPart.Valid e cs o)
    (hsets : o.isFlag = true → R.any Reg.isFlag = false → ∀ s, (e s).flags.isSome = true)
    (hmod : ModLow8Invar D L8 (fun s => o.value (e s) s))
    {args : Vector (Fin n) (filterDrop D (o.reads R F)).length}
    (hargs : operandsOkLow8 ρ L8 (filterDrop D (o.reads R F)) args = true)
    {ops : Ops (OpOn σ) (n + 1) m}
    (rest : InstrInsideOn M code blockCode ρ e cs (outs ++ [(o, n)]) p ib ops ρ' p') :
    InstrInsideOn M code blockCode ρ e cs outs p ib
      (.letOp (.out p e (filterDrop D (o.reads R F)) o) args ops) ρ' p' :=
  InstrInsideOn.push valid (fun bytes regs mem t start => by
    rw [dialect_eval, start.store]
    simp only [OpOn.eval]
    have hm := state_operands_modLow8 hargs start.related p
    rw [hmod.eq hm, EffectPart.value_congr facts.isLocal facts.reads facts.closed facts.params o hsets t]) rest

/-- `InstrInsideOn.fresh` when dropping unknown overwritten GPRs `D` and/or reading low-8 GPRs `L8`. -/
theorem InstrInsideOn.freshLow8 {ρ ρ' : RegMap} {D L8 : List (BitVec 5)} {p p' : BitVec 64}
    {ib : List UInt8} {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {R : List Reg}
    {F : List StatusFlag} {cs : List Component} {outs : List (EffectPart × Nat)}
    (facts : InstrFacts p pre e R F cs) (f : StatusFlag)
    (valid : EffectPart.Valid e cs (.flag f)) (fresh : FlagFresh F e f)
    (hR : R.any Reg.isFlag = true)
    (hmod : ModLow8Invar D L8 (fun s => (EffectPart.flag f).value (e s) s))
    {args : Vector (Fin n) (filterDrop D (Reg.operands R F)).length}
    (hargs : operandsOkLow8 ρ L8 (filterDrop D (Reg.operands R F)) args = true)
    {ops : Ops (OpOn σ) (n + 1) m}
    (rest : InstrInsideOn M code blockCode ρ e cs (outs ++ [(.flag f, n)]) p ib ops ρ' p') :
    InstrInsideOn M code blockCode ρ e cs outs p ib
      (.letOp (.out p e (filterDrop D (Reg.operands R F)) (.flag f)) args ops) ρ' p' :=
  InstrInsideOn.push valid (fun bytes regs mem t start => by
    rw [dialect_eval, start.store]
    simp only [OpOn.eval]
    have hm := state_operands_modLow8 hargs start.related p
    rw [hmod.eq hm, EffectPart.value_fresh facts.reads facts.closed facts.params hR fresh t]) rest

/-- `InstrInsideOn.exec` when dropping unknown overwritten GPRs `D` and/or reading low-8 GPRs `L8`. -/
theorem InstrInsideOn.execLow8 {ρ ρ' : RegMap} {D L8 : List (BitVec 5)} {p p' : BitVec 64}
    {ib : List UInt8} {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {R : List Reg}
    {F : List StatusFlag} {cs : List Component} {outs : List (EffectPart × Nat)}
    (facts : InstrFacts p pre e R F cs) (hmod : ModLow8Exec D L8 pre e)
    (run : M.RunsEffect code blockCode p ib (Reg.operands R F) pre e)
    (hrip : ∀ s, pre s → (e s).rip = p') (next : p + BitVec.ofNat 64 ib.length = p')
    {args : Vector (Fin n) (filterDrop D (Reg.operands R F)).length}
    (hargs : operandsOkLow8 ρ L8 (filterDrop D (Reg.operands R F)) args = true)
    (remap : remapOk ρ outs cs ρ' = true) :
    InstrInsideOn M code blockCode ρ e cs outs p ib
      (.letOp (.exec p pre e (filterDrop D (Reg.operands R F))) args .nil :
        Ops (OpOn σ) n (n + 1)) ρ' p' where
  run bytes regs mem t start houts regs' mem' heval := by
    have hcodes := start.bytesIn
    rw [codeRange_append, next] at hcodes
    have hib : ∀ x ∈ codeRange p ib, x ∈ blockCode :=
      fun x hx => hcodes x (List.mem_append_left _ hx)
    have hbytes : ∀ x ∈ codeRange p' bytes, x ∈ blockCode :=
      fun x hx => hcodes x (List.mem_append_right _ hx)
    cases hex : (OpOn.exec p pre e (filterDrop D (Reg.operands R F))).eval code
        (regs.select args) mem with
    | none => simp [Ops.eval, hex] at heval
    | some vm =>
      obtain ⟨v, mem₁⟩ := vm
      simp only [Ops.eval, dialect_eval, hex, Option.some.injEq, Prod.mk.injEq] at heval
      obtain ⟨rfl, rfl⟩ := heval
      rw [start.store] at hex
      obtain ⟨hpre, hstep⟩ := exec_step_low8 facts hmod run hargs remap start.rip start.related
        start.ready start.codeIn hib start.blockIn houts hex
      refine M.mono hstep ?_
      rintro u ⟨hready', hcode', hext, hrip', hat'⟩
      exact ⟨hrip'.trans (hrip t hpre), hat', hext.symm, hready', hcode', hbytes, start.blockIn⟩

variable {Label : Type} {signature : Label → Nat}
  {Reach : X86.State σ → Transfer Value σ Label signature Reg.count → Prop}

/-- `InstrLastInside.out` when dropping unknown overwritten GPRs `D` and/or reading low-8 GPRs `L8`. -/
theorem InstrLastInside.outLow8 {ρ : RegMap} {D L8 : List (BitVec 5)} {p : BitVec 64}
    {bytes : List UInt8} {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {R : List Reg}
    {F : List StatusFlag} {cs : List Component} {outs : List (EffectPart × Nat)}
    (facts : InstrFacts p pre e R F cs) (o : EffectPart) (valid : EffectPart.Valid e cs o)
    (hsets : o.isFlag = true → R.any Reg.isFlag = false → ∀ s, (e s).flags.isSome = true)
    (hmod : ModLow8Invar D L8 (fun s => o.value (e s) s))
    {args : Vector (Fin n) (filterDrop D (o.reads R F)).length}
    (hargs : operandsOkLow8 ρ L8 (filterDrop D (o.reads R F)) args = true)
    {tail : Block (OpOn σ) Label signature Reg.count (n + 1)}
    (rest : InstrLastInside M code blockCode Reach ρ e cs (outs ++ [(o, n)]) p bytes tail) :
    InstrLastInside M code blockCode Reach ρ e cs outs p bytes
      (.letOp (.out p e (filterDrop D (o.reads R F)) o) args tail) :=
  InstrLastInside.push valid (fun regs mem t start => by
    rw [dialect_eval, start.store]
    simp only [OpOn.eval]
    have hm := state_operands_modLow8 hargs start.related p
    rw [hmod.eq hm, EffectPart.value_congr facts.isLocal facts.reads facts.closed facts.params o hsets t]) rest

/-- `InstrLastInside.fresh` when dropping unknown overwritten GPRs `D` and/or reading low-8 GPRs `L8`. -/
theorem InstrLastInside.freshLow8 {ρ : RegMap} {D L8 : List (BitVec 5)} {p : BitVec 64}
    {bytes : List UInt8} {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {R : List Reg}
    {F : List StatusFlag} {cs : List Component} {outs : List (EffectPart × Nat)}
    (facts : InstrFacts p pre e R F cs) (f : StatusFlag)
    (valid : EffectPart.Valid e cs (.flag f)) (fresh : FlagFresh F e f)
    (hR : R.any Reg.isFlag = true)
    (hmod : ModLow8Invar D L8 (fun s => (EffectPart.flag f).value (e s) s))
    {args : Vector (Fin n) (filterDrop D (Reg.operands R F)).length}
    (hargs : operandsOkLow8 ρ L8 (filterDrop D (Reg.operands R F)) args = true)
    {tail : Block (OpOn σ) Label signature Reg.count (n + 1)}
    (rest : InstrLastInside M code blockCode Reach ρ e cs (outs ++ [(.flag f, n)]) p bytes tail) :
    InstrLastInside M code blockCode Reach ρ e cs outs p bytes
      (.letOp (.out p e (filterDrop D (Reg.operands R F)) (.flag f)) args tail) :=
  InstrLastInside.push valid (fun regs mem t start => by
    rw [dialect_eval, start.store]
    simp only [OpOn.eval]
    have hm := state_operands_modLow8 hargs start.related p
    rw [hmod.eq hm, EffectPart.value_fresh facts.reads facts.closed facts.params hR fresh t]) rest

/-- `InstrLastInside.execWith` when dropping unknown overwritten GPRs `D` and/or reading low-8
GPRs `L8`. -/
theorem InstrLastInside.execWithLow8 {ρ ρ' : RegMap} {D L8 : List (BitVec 5)} {p : BitVec 64}
    {ib : List UInt8} {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {R : List Reg}
    {F : List StatusFlag} {cs : List Component} {outs : List (EffectPart × Nat)}
    (facts : InstrFacts p pre e R F cs) (hmod : ModLow8Exec D L8 pre e)
    (run : M.RunsEffect code blockCode p ib (Reg.operands R F) pre e)
    {args : Vector (Fin n) (filterDrop D (Reg.operands R F)).length}
    (hargs : operandsOkLow8 ρ L8 (filterDrop D (Reg.operands R F)) args = true)
    (remap : remapOk ρ outs cs ρ' = true)
    {tail : Block (OpOn σ) Label signature Reg.count (n + 1)}
    (rest : ∀ (regs : Values Value n) (v : Value) (t u : X86.State σ), pre t →
      (∀ oj ∈ outs, EffectPart.Valid e cs oj.1 ∧ ∃ h : oj.2 < n, regs[oj.2] = oj.1.value (e t) t) →
      u.RIP = (e t).rip → At ρ' (regs.push v) u → M.Ready code u → CodeIn code u →
      tail.eval (dialect code) (regs.push v) u.external ≠ .stuck →
        Reach u (tail.eval (dialect code) (regs.push v) u.external)) :
    InstrLastInside M code blockCode Reach ρ e cs outs p ib
      (.letOp (.exec p pre e (filterDrop D (Reg.operands R F))) args tail) where
  run regs mem t start houts hns := by
    cases hex : (OpOn.exec p pre e (filterDrop D (Reg.operands R F))).eval code
        (regs.select args) mem with
    | none => exact absurd (by simp only [Block.eval, dialect_eval, hex]) hns
    | some vm =>
      obtain ⟨v, mem'⟩ := vm
      have heval : (Block.letOp (.exec p pre e (filterDrop D (Reg.operands R F))) args tail :
          Block (OpOn σ) Label signature Reg.count n).eval (dialect code) regs mem =
          tail.eval (dialect code) (regs.push v) mem' := by
        simp only [Block.eval, dialect_eval, hex]
      rw [heval] at hns ⊢
      rw [start.store] at hex
      obtain ⟨hpre, hstep⟩ := exec_step_low8 facts hmod run hargs remap start.rip start.related
        start.ready start.codeIn start.bytesIn start.blockIn houts hex
      refine M.mono hstep ?_
      rintro u ⟨hready', hcode', hext, hrip', hat'⟩
      rw [← hext] at hns ⊢
      exact rest regs v t u hpre houts hrip' hat' hready' hcode' hns

/-- `InstrLastInside.exec` when dropping unknown overwritten GPRs `D` and/or reading low-8 GPRs `L8`. -/
theorem InstrLastInside.execLow8 {ρ ρ' : RegMap} {D L8 : List (BitVec 5)} {p p' : BitVec 64}
    {ib : List UInt8} {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {R : List Reg}
    {F : List StatusFlag} {cs : List Component} {outs : List (EffectPart × Nat)}
    (facts : InstrFacts p pre e R F cs) (hmod : ModLow8Exec D L8 pre e)
    (run : M.RunsEffect code blockCode p ib (Reg.operands R F) pre e)
    (hrip : ∀ s, pre s → (e s).rip = p')
    {args : Vector (Fin n) (filterDrop D (Reg.operands R F)).length}
    (hargs : operandsOkLow8 ρ L8 (filterDrop D (Reg.operands R F)) args = true)
    (remap : remapOk ρ outs cs ρ' = true)
    {tail : Block (OpOn σ) Label signature Reg.count (n + 1)}
    (rest : InstrTail M code Reach ρ' p' tail) :
    InstrLastInside M code blockCode Reach ρ e cs outs p ib
      (.letOp (.exec p pre e (filterDrop D (Reg.operands R F))) args tail) :=
  InstrLastInside.execWithLow8 facts hmod run hargs remap
    fun _ _ t u hpre _ hrip' hat hready hcode hns =>
      rest _ u (hrip'.trans (hrip t hpre)) hat hready hcode hns

end Rules

/-! ## Tactic for `ModLow8Invar` goals -/

/-- `lift_low8 [defs]`: closes `ModLow8Invar D L8 f` for concrete register lists `D` and `L8` by
splitting membership in `D`/`L8` and simplifying reads/writes of GPRs and `mergeGPR 8`. -/
syntax "lift_low8" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| lift_low8 $[[$ls,*]]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    `(tactic| (
      constructor
      · intro g hg s x
        simp only [List.mem_cons, List.not_mem_nil] at hg
        repeat (first
          | exact False.elim hg
          | (rcases hg with heq | hg
             · subst heq
               simp only [EffectPart.value, writtenValue, Reg.ofWrite?, List.findSome?_cons,
                 List.findSome?_nil, Option.getD_some, Option.getD_none, Effect.flag,
                 Effect.components, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags,
                 StatusFlags.get, Value.get_mk, Value.get_mk_low8, BitVec.setWidth_eq,
                 setWidth_mergeGPR8, Operand.write_reg64_RFLAGS,
                 Operand.read_reg64_write_reg64_self, Operand.read_reg8_write_reg64_self,
                 Operand.read_reg8_eq_setWidth, Operand.read_mem_write_reg64,
                 Operand.read_byteReg_0, Operand.read_byteReg_1, Operand.read_byteReg_2,
                 Operand.read_byteReg_3, Operand.read_byteReg_4, Operand.read_byteReg_5,
                 Operand.read_byteReg_6, Operand.read_byteReg_7,
                 mergeByteReg_0, mergeByteReg_1, mergeByteReg_2, mergeByteReg_3,
                 byteRegGpr_0, byteRegGpr_1, byteRegGpr_2, byteRegGpr_3,
                 byteRegGpr_4, byteRegGpr_5, byteRegGpr_6, byteRegGpr_7,
                 AddrMode.addr, AddrMode.reg64, Reg.gpr.injEq, ↓reduceIte,
                 $ls,*]
               try (simp (disch := decide) only [Operand.read_reg_write_reg64_ne])
               try rfl
               done))
      · intro g hg s x hx
        simp only [List.mem_cons, List.not_mem_nil] at hg
        repeat (first
          | exact False.elim hg
          | (rcases hg with heq | hg
             · subst heq
               simp only [EffectPart.value, writtenValue, Reg.ofWrite?, List.findSome?_cons,
                 List.findSome?_nil, Option.getD_some, Option.getD_none, Effect.flag,
                 Effect.components, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags,
                 StatusFlags.get, Value.get_mk, Value.get_mk_low8, BitVec.setWidth_eq,
                 setWidth_mergeGPR8, Operand.write_reg64_RFLAGS,
                 Operand.read_reg64_write_reg64_self, Operand.read_reg8_write_reg64_self,
                 Operand.read_reg8_eq_setWidth, Operand.read_mem_write_reg64,
                 Operand.read_byteReg_0, Operand.read_byteReg_1, Operand.read_byteReg_2,
                 Operand.read_byteReg_3, Operand.read_byteReg_4, Operand.read_byteReg_5,
                 Operand.read_byteReg_6, Operand.read_byteReg_7,
                 mergeByteReg_0, mergeByteReg_1, mergeByteReg_2, mergeByteReg_3,
                 byteRegGpr_0, byteRegGpr_1, byteRegGpr_2, byteRegGpr_3,
                 byteRegGpr_4, byteRegGpr_5, byteRegGpr_6, byteRegGpr_7,
                 AddrMode.addr, AddrMode.reg64, Reg.gpr.injEq, ↓reduceIte,
                 hx, $ls,*]
               try (simp (disch := decide) only [Operand.read_reg_write_reg64_ne])
               try rfl
               done))))

/-- `lift_low8_nomem [comps]`: closes `∀ s, ∀ c ∈ (e s).components, c.isMem = false` from
`e`'s `_components` lemmas. -/
syntax "lift_low8_nomem" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| lift_low8_nomem [$ls,*]) =>
    `(tactic| (
      intro s c hc
      simp only [$ls,*, List.mem_cons, List.not_mem_nil] at hc
      repeat (first
        | exact False.elim hc
        | (rcases hc with heq | hc
           · subst heq
             rfl))))

end X86Proofs.Lift
