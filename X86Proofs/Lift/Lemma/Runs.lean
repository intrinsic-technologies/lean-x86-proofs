import X86Proofs.Lift.Lockstep

/-!
# Lemmas about machine runs inside code

A lifted block runs its instructions inside its code (`Runs`, `Lift/Lockstep.lean`). At a return
boundary outside the code such a run is the runner's advance (`Runs.advances`,
`Runs.advances_to_label`) or, ending at the boundary, its return (`Runs.returns`); runs compose
(`Runs.trans`) and split (`Runs.split`). An instruction's run (`RunsEffect`) is one step of its step
theorem (`StepEffect.runs`), or a loop that steps at its own address while an invariant counts down
(`Runs.of_loop`): a `rep` string instruction's, or with RCX zero one step (`RunsEffect.of_rep`);
between its steps it stays at its address (`onlyAt`, `mem_onlyAt`).
-/

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem CodeAt.mono {code code' : CodeMap} {a : BitVec 64} (h : CodeAt code a)
    (hsub : ∀ x ∈ code, x ∈ code') : CodeAt code' a :=
  let ⟨b, hb⟩ := h
  ⟨b, hsub _ hb⟩

/-- An address where code is placed is not the return address of a boundary outside it. -/
theorem ReturnOutside.ne {boundary : ReturnBoundary} {code : CodeMap} (h : ReturnOutside boundary code)
    {a : BitVec 64} (ha : CodeAt code a) : a ≠ boundary.rip :=
  let ⟨_, hb⟩ := ha
  h _ hb

theorem ReturnOutside.mono {boundary : ReturnBoundary} {code code' : CodeMap}
    (h : ReturnOutside boundary code') (hsub : ∀ x ∈ code, x ∈ code') : ReturnOutside boundary code :=
  fun x hx => h x (hsub x hx)

/-- The code at an address alone: the bytes of the code at that address. -/
theorem mem_onlyAt {code : CodeMap} {a : BitVec 64} {x : BitVec 64 × UInt8} :
    x ∈ onlyAt code a ↔ x ∈ code ∧ x.1 = a := by
  simp [onlyAt]

/-- An address of the code at `a` alone is `a`, an address of the code. -/
theorem CodeAt.of_onlyAt {code : CodeMap} {a b : BitVec 64} (h : CodeAt (onlyAt code a) b) :
    b = a ∧ CodeAt code b :=
  let ⟨byte, hb⟩ := h
  have hm := mem_onlyAt.mp hb
  ⟨hm.2, byte, hm.1⟩

/-- The code at `a` alone, of a larger code, at `a` alone. -/
theorem onlyAt_mono {code code' : CodeMap} {a : BitVec 64} (hsub : ∀ x ∈ code, x ∈ code') :
    ∀ x ∈ onlyAt code a, x ∈ onlyAt code' a := fun _ hx =>
  let hm := mem_onlyAt.mp hx
  mem_onlyAt.mpr ⟨hsub _ hm.1, hm.2⟩

/-- The code at `a` alone lies in the code. -/
theorem onlyAt_sub {code : CodeMap} {a : BitVec 64} : ∀ x ∈ onlyAt code a, x ∈ code :=
  fun _ hx => (mem_onlyAt.mp hx).1

/-- The first byte of code placed at `p` is at `p`. -/
theorem codeAt_codeRange {p : BitVec 64} {bytes : List UInt8} (h : 0 < bytes.length) :
    CodeAt (codeRange p bytes) p := by
  have := mem_codeRange p bytes 0 h
  simp only [BitVec.add_zero] at this
  exact ⟨_, this⟩

namespace Runs

variable [Bindings] {code code' : CodeMap} {k m n : Nat} {s t u : RamState}

theorem eq_of_zero (h : Runs code 0 s u) : s = u := by
  cases h
  rfl

theorem mono (h : Runs code k s u) (hsub : ∀ x ∈ code, x ∈ code') : Runs code' k s u := by
  induction h with
  | refl => exact .refl _
  | step hs hin _ ih => exact .step hs (fun hk => (hin hk).mono hsub) ih

/-- One step. -/
theorem single (h : X86.Machine.step s = some (.next t)) : Runs code 1 s t :=
  .step h (fun h0 => absurd rfl h0) (.refl t)

/-- Two runs, the state between them at an address of the code if both are nonempty. -/
theorem trans (h₁ : Runs code m s t) (hmid : m ≠ 0 → n ≠ 0 → CodeAt code t.RIP)
    (h₂ : Runs code n t u) : Runs code (m + n) s u := by
  induction h₁ with
  | refl => simpa using h₂
  | @step k s t' t hs hin hr ih =>
    rw [Nat.add_right_comm]
    refine .step hs (fun hkn => ?_) (ih (fun hk hn => hmid (Nat.succ_ne_zero _) hn) h₂)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [hr.eq_of_zero]
      exact hmid (Nat.succ_ne_zero _) (by omega)
    · exact hin (by omega)

/-- A run split after its first `m` steps; the state there is at an address of the code when both
parts are nonempty. -/
theorem split (h : Runs code (m + n) s u) :
    ∃ v, Runs code m s v ∧ Runs code n v u ∧ (m ≠ 0 → n ≠ 0 → CodeAt code v.RIP) := by
  induction m generalizing s with
  | zero => exact ⟨s, .refl s, by simpa using h, fun h0 => absurd rfl h0⟩
  | succ m ih =>
    rw [Nat.add_right_comm] at h
    cases h with
    | step hs hin hr =>
      obtain ⟨v, h₁, h₂, hmid⟩ := ih hr
      refine ⟨v, .step hs (fun hm => hin (by omega)) h₁, h₂, fun _ hn => ?_⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [← h₁.eq_of_zero]
        exact hin (by omega)
      · exact hmid (by omega) hn

/-- `c + 1` steps of a loop at `p`: from a state with `inv (c + 1)`, each step goes to `f` of the
state and, with more to come, keeps RIP and the invariant one lower. -/
theorem of_loop {inv : Nat → RamState → Prop} {f : RamState → RamState} {p : BitVec 64}
    (hstep : ∀ c s, inv (c + 1) s → X86.Machine.step s = some (.next (f s)))
    (hnext : ∀ c s, inv (c + 2) s → inv (c + 1) (f s))
    (hrip : ∀ c s, inv (c + 2) s → (f s).RIP = s.RIP) (hat : CodeAt code p) :
    ∀ c s, inv (c + 1) s → s.RIP = p → Runs code (c + 1) s (nextStates (c + 1) s) := by
  intro c
  induction c with
  | zero =>
    intro s h _
    rw [nextStates_one, nextState_of_step (hstep 0 s h)]
    exact single (hstep 0 s h)
  | succ c ih =>
    intro s h hp
    rw [nextStates_add (c + 1) 1, nextStates_one, nextState_of_step (hstep _ s h)]
    have hp' : (f s).RIP = p := (hrip c s h).trans hp
    exact .step (hstep _ s h) (fun _ => by rw [hp']; exact hat) (ih (f s) (hnext c s h) hp')

/-- A run at a boundary outside the code that does not end at the boundary is an advance. -/
theorem advances {boundary : ReturnBoundary} (h : Runs code k s u)
    (hout : ReturnOutside boundary code)
    (hu : k ≠ 0 → u.RIP ≠ boundary.rip ∨ u.GPR[4] ≠ boundary.rsp) :
    Advances boundary k s u := by
  induction h with
  | refl => exact (advances_zero _ _ _).mpr rfl
  | @step k s t u hs hin hr ih =>
    have hne : t.RIP ≠ boundary.rip ∨ t.GPR[4] ≠ boundary.rsp := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [hr.eq_of_zero]
        exact hu (Nat.succ_ne_zero _)
      · exact .inl (ReturnOutside.ne hout (hin (by omega)))
    rw [Nat.add_comm]
    exact (Advances.of_step hs hne).trans (ih fun hk => hu (Nat.succ_ne_zero _))

/-- A nonempty run at a boundary outside the code that ends at the boundary is a return. -/
theorem returns {boundary : ReturnBoundary} (h : Runs code k s u)
    (hout : ReturnOutside boundary code) (hk : k ≠ 0) (hu : AtBoundary boundary u) :
    Returns boundary k s u := by
  induction h with
  | refl => exact absurd rfl hk
  | @step k s t u hs hin hr ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · obtain rfl := hr.eq_of_zero
      exact Returns.of_step hs hu.1 hu.2
    · have ht : t.RIP ≠ boundary.rip ∨ t.GPR[4] ≠ boundary.rsp :=
        .inl (ReturnOutside.ne hout (hin (by omega)))
      rw [Nat.add_comm]
      exact (Advances.of_step hs ht).returns (ih (by omega) hu)

/-- A run of a block's instructions from a state at its label to a state at a label's address
is an advance at a boundary outside the code whose return address is off the labels'. -/
theorem advances_to_label {blockCode : CodeMap} {boundary : ReturnBoundary} {k : Nat}
    {s u : RamState} (h : Runs blockCode k s u) (hout : ReturnOutside boundary blockCode)
    (hoff : u.RIP ≠ boundary.rip) : Advances boundary k s u :=
  h.advances hout fun _ => .inl hoff

end Runs

/-- A step with an effect is a run of one step. -/
theorem StepEffect.runs [Bindings] {pre : RamState → Prop} {code : CodeMap} {e : RamState → Effect}
    (h : StepEffect pre code e) : RunsEffect pre code e := fun s hready hcode hpre =>
  let ⟨s', hstep, hready', hholds⟩ := h s hready hcode hpre
  ⟨0, s', .single hstep, hready', hholds⟩

/-- A `rep` string instruction's run, from its step with RCX zero (`zero`) and its whole loop
under its precondition (`loop`: the library's `rep_movsb_steps`, …): with RCX `c + 1`, the loop's
invariant `inv` holds at RCX (`start`), each step goes to `f` and keeps RIP while more is to come,
so the loop's `c + 1` steps stay at the instruction (`Runs.of_loop`). -/
theorem RunsEffect.of_rep [Bindings] {p : BitVec 64} {ib : List UInt8} {pre : RamState → Prop}
    {e : RamState → Effect} {inv : Nat → RamState → Prop} {f : RamState → RamState}
    (zero : StepEffect (σ := Ram) (fun s => s.RIP = p ∧ rcx.read s = 0) (codeRange p ib) e)
    (loop : ∀ s, ReadyToStep s → CodeIn (codeRange p ib) s → pre s →
      ReadyToStep (nextStates (max (rcx.read s).toNat 1) s) ∧
        CodeIn (codeRange p ib) (nextStates (max (rcx.read s).toNat 1) s) ∧
        (e s).Holds s (nextStates (max (rcx.read s).toNat 1) s))
    (hrip : ∀ s, pre s → s.RIP = p)
    (start : ∀ s, ReadyToStep s → CodeIn (codeRange p ib) s → pre s →
      rcx.read s = BitVec.ofNat 64 (rcx.read s).toNat → inv (rcx.read s).toNat s)
    (hstep : ∀ c s, inv (c + 1) s → X86.Machine.step s = some (.next (f s)))
    (hnext : ∀ c s, inv (c + 2) s → inv (c + 1) (f s))
    (hnextRip : ∀ c s, inv (c + 2) s → (f s).RIP = s.RIP) (hib : 0 < ib.length) :
    RunsEffect (RepPre p pre) (codeRange p ib) e := by
  intro s h hcode hpre
  by_cases hz : rcx.read s = 0
  · exact StepEffect.runs zero s h hcode ⟨hpre.elim (·.1) (hrip s), hz⟩
  have hpre : pre s := hpre.resolve_left fun h0 => hz h0.2
  obtain ⟨hready, -, hholds⟩ := loop s h hcode hpre
  have hinv := start s h hcode hpre (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hn0 : (rcx.read s).toNat ≠ 0 := fun h0 => hz (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
  obtain ⟨c, hn⟩ : ∃ c, (rcx.read s).toNat = c + 1 := ⟨(rcx.read s).toNat - 1, by omega⟩
  rw [hn, show max (c + 1) 1 = c + 1 by omega] at hready hholds
  rw [hn] at hinv
  have hat : CodeAt (onlyAt (codeRange p ib) s.RIP) p := by
    obtain ⟨b, hb⟩ := codeAt_codeRange (p := p) hib
    exact ⟨b, mem_onlyAt.mpr ⟨hb, (hrip s hpre).symm⟩⟩
  exact ⟨c, _, Runs.of_loop hstep hnext hnextRip hat c s hinv (hrip s hpre), hready, hholds⟩

end X86Proofs.Lift
