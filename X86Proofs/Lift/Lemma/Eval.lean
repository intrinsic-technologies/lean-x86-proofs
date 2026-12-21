import X86Proofs.Lift.Lemma.Lockstep
import X86Proofs.Lift.Lemma.Read
import X86Proofs.Instructions.Call.Triple

/-!
# Lemmas for the lifted IR's step equations

What the evaluation lemmas of `Lift/Eval.lean` are proved from, and the lemmas it adds to
`cfg_eval`:

- an instruction state's RIP and memory (`Op.state_RIP`, `Op.state_external`);
- a register read off an instruction state's entries, the first that names it
  (`read_stateOf_cons`), reads what was written to it, at its width (`Reg.read_write_gpr`,
  `Reg.read_write_flag`), and a value read at another width is its `setWidth`
  (`Value.get_mk_setWidth`);
- an edge out of a label's entry passes each register as itself (`RegMap.args_entryMap`);
- a memory operand's address (`AddrMode.addr` of a literal shape) as its base register's value
  plus the displacement (`addr_base_d8`, …), the index's shifted by the scale, a
  RIP-relative one the address after the instruction plus the displacement (the length of an
  instruction's address bytes is `Step/Address.lean`'s `AddrMode.tail_length_base`, …), and `x + c`
  for a literal `c` (a
  negative displacement or immediate) as `x - (-c)` and back (`add_eq_sub_of_neg_eq`,
  `sub_eq_add_of_neg_eq`), and `(x ± a) ± b` for literals `a` and `b` as `x + c`
  (`add_add_lit`, …; `sub_sub_ofNat` for `BitVec.ofNat` offsets that are not literals), a zero
  literal added or subtracted (`add_zero_lit`, …), and a value cleared by itself (`xor_self_lit`,
  `sub_self_lit`);
- memory after writes none of which is to memory (`applyWrites_external_of_noMem`), after a store
  (`applyWrites_mem_external`) and after a push (`applyWrites_pushEffect_external`);
- an instruction's guard (`Guard`) at an instruction state, on the store: true for an effect
  that writes no memory and asks only for RIP (`guard_rip`), `LoadOk` of the bytes a load (a pop,
  a memory operand) reads (`guard_load_iff`), `StoreOk` of the bytes a store (a push, a memory
  operand) writes (`guard_store_iff`), and the address below 4 GiB for a `ret`
  (`guard_ret_iff`);
- an indirect call's or jump's guards as one: its target's, then its precondition's
  (`ite_ite_none`), the target for itself in the second (`and_eq_subst`).
-/

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

/-! ### Instruction states and registers -/

section States

variable {p : BitVec 64} {mem : Ram}

theorem Op.state_RIP (reads : List Reg) {n : Nat} (args : Values Value n) :
    (Op.state p reads args mem).RIP = p :=
  stateOf_RIP _ _ _

theorem Op.state_external (reads : List Reg) {n : Nat} (args : Values Value n) :
    (Op.state p reads args mem).external = mem :=
  stateOf_external _ _ _

end States

/-- A register read off an instruction state's first entry, or the entries after it. -/
theorem read_stateOf_cons (r r' : Reg) (v : Value) (es : List (Reg × Value)) (p : BitVec 64)
    (mem : Ram) :
    r.read (stateOf p ((r', v) :: es) mem) =
      if r = r' then r'.read (r'.write v (stateOf p es mem)) else r.read (stateOf p es mem) := by
  simp only [stateOf, List.foldr_cons]
  split
  · subst r'
    rfl
  · exact Reg.read_write_ne ‹_› v _

theorem Reg.read_write_gpr (r : BitVec 5) (v : Value) (t : RamState) :
    (Reg.gpr r).read ((Reg.gpr r).write v t) = ⟨64, v.get 64⟩ := by
  simp [Reg.read, Reg.write]

theorem Reg.read_write_flag (f : StatusFlag) (v : Value) (t : RamState) :
    (Reg.flag f).read ((Reg.flag f).write v t) = .ofBool v.truth := by
  simp [Reg.read, Reg.write, StatusFlags.ofRFLAGS_store]

theorem Reg.read_write_df (v : Value) (t : RamState) :
    Reg.df.read (Reg.df.write v t) = ⟨1, v.get 1⟩ := by
  simp [Reg.read, Reg.write]

theorem Value.get_mk_setWidth (n m : Nat) (x : BitVec n) : (⟨n, x⟩ : Value).get m = x.setWidth m :=
  rfl

/-- An edge out of a label's entry passes each register as itself, whatever is live there: the
positions `entryMap` names hold themselves (or their GPR slot for low-8 entries), and `RegMap.args`
passes the others as themselves. -/
theorem RegMap.args_entryMap (m n : Nat) [NeZero n] : (entryMap m).args n = RegMap.args [] n := by
  apply Vector.ext
  intro i hi
  rw [RegMap.getElem_args _ _ _ hi, RegMap.getElem_args _ _ _ hi]
  cases h : (entryMap m).lookup i with
  | none =>
    simp only [Option.orElse_none]
    split
    · rename_i h16
      cases h2 : (entryMap m).lookup (Reg.count + i) with
      | none => rfl
      | some j =>
        obtain ⟨l₁, l₂, hρ, -⟩ := List.lookup_eq_some_iff.mp h2
        obtain ⟨rfl, -⟩ := mem_entryMap (m := m) (i := Reg.count + i) (j := j)
          (by rw [hρ]; exact List.mem_append_right _ List.mem_cons_self)
        simp [Reg.slotIndex, show ¬ Reg.count + i < Reg.count by omega]
    · rfl
  | some j =>
    obtain ⟨l₁, l₂, hρ, -⟩ := List.lookup_eq_some_iff.mp h
    obtain ⟨rfl, -⟩ := mem_entryMap (m := m) (i := i) (j := j)
      (by rw [hρ]; exact List.mem_append_right _ List.mem_cons_self)
    simp [Reg.slotIndex, hi]

/-! ### Memory operands' addresses -/

section Addr

/-! None of these is proved by `rfl`, so that none is a `dsimp` lemma: a definitional rewrite
leaves an `if`'s `Decidable` instance as it was (with the instruction state in it), and proves the
hypothesis `3 + am.tail.length = L` of a store's exec lemma, which `cfg_eval` discharges, at a type
`simp` does not accept for it. -/

variable (b i : BitVec 4) (sc : BitVec 2) (v8 : BitVec 8) (v : BitVec 32) (t : RamState)
  (q : BitVec 64)

theorem addr_base_none :
    (AddrMode.base b .none).addr t q = ((Reg.gpr (b.setWidth 5)).read t).get 64 := by
  simp only [AddrMode.addr, AddrMode.reg64, Operand.read_reg_get, Disp.value]
  exact BitVec.add_zero _

theorem addr_base_d8 :
    (AddrMode.base b (.d8 v8)).addr t q =
      ((Reg.gpr (b.setWidth 5)).read t).get 64 + v8.signExtend 64 := by
  simp only [AddrMode.addr, AddrMode.reg64, Operand.read_reg_get, Disp.value]

theorem addr_base_d32 :
    (AddrMode.base b (.d32 v)).addr t q =
      ((Reg.gpr (b.setWidth 5)).read t).get 64 + v.signExtend 64 := by
  simp only [AddrMode.addr, AddrMode.reg64, Operand.read_reg_get, Disp.value]

theorem addr_sib_none :
    (AddrMode.sib b none sc .none).addr t q = ((Reg.gpr (b.setWidth 5)).read t).get 64 := by
  simp only [AddrMode.addr, AddrMode.reg64, Operand.read_reg_get, Disp.value]
  exact BitVec.add_zero _

theorem addr_sib_d8 :
    (AddrMode.sib b none sc (.d8 v8)).addr t q =
      ((Reg.gpr (b.setWidth 5)).read t).get 64 + v8.signExtend 64 := by
  simp only [AddrMode.addr, AddrMode.reg64, Operand.read_reg_get, Disp.value]

theorem addr_sib_d32 :
    (AddrMode.sib b none sc (.d32 v)).addr t q =
      ((Reg.gpr (b.setWidth 5)).read t).get 64 + v.signExtend 64 := by
  simp only [AddrMode.addr, AddrMode.reg64, Operand.read_reg_get, Disp.value]

theorem addr_index_none :
    (AddrMode.sib b (some i) sc .none).addr t q =
      ((Reg.gpr (b.setWidth 5)).read t).get 64 +
        (((Reg.gpr (i.setWidth 5)).read t).get 64 <<< sc.toNat) := by
  simp only [AddrMode.addr, AddrMode.reg64, Operand.read_reg_get, Disp.value]
  exact BitVec.add_zero _

theorem addr_index_d8 :
    (AddrMode.sib b (some i) sc (.d8 v8)).addr t q =
      ((Reg.gpr (b.setWidth 5)).read t).get 64 +
        (((Reg.gpr (i.setWidth 5)).read t).get 64 <<< sc.toNat) + v8.signExtend 64 := by
  simp only [AddrMode.addr, AddrMode.reg64, Operand.read_reg_get, Disp.value]

theorem addr_index_d32 :
    (AddrMode.sib b (some i) sc (.d32 v)).addr t q =
      ((Reg.gpr (b.setWidth 5)).read t).get 64 +
        (((Reg.gpr (i.setWidth 5)).read t).get 64 <<< sc.toNat) + v.signExtend 64 := by
  simp only [AddrMode.addr, AddrMode.reg64, Operand.read_reg_get, Disp.value]

theorem addr_rip : (AddrMode.rip v).addr t q = q + v.signExtend 64 := by
  rw [AddrMode.addr]

theorem addr_abs_none :
    (AddrMode.abs none sc v).addr t q = v.signExtend 64 := by
  rw [AddrMode.addr]

theorem addr_abs_some :
    (AddrMode.abs (some i) sc v).addr t q =
      (((Reg.gpr (i.setWidth 5)).read t).get 64 <<< sc.toNat) + v.signExtend 64 := by
  simp only [AddrMode.addr, AddrMode.reg64, Operand.read_reg_get]

end Addr

/-! A zero literal added or subtracted (`0`, as the literal folding simprocs write it; core's
`BitVec.add_zero` is about `0#n`). -/

theorem add_zero_lit {w : Nat} (x : BitVec w) : x + 0 = x := BitVec.add_zero x

theorem zero_add_lit {w : Nat} (x : BitVec w) : 0 + x = x := BitVec.zero_add x

theorem sub_zero_lit {w : Nat} (x : BitVec w) : x - 0 = x := BitVec.sub_zero x

/-! A register cleared by itself (`xor ecx, ecx`, `sub eax, eax`): the zero literal. -/

theorem xor_self_lit {w : Nat} (x : BitVec w) : x ^^^ x = 0 := BitVec.xor_self

theorem sub_self_lit {w : Nat} (x : BitVec w) : x - x = 0 := BitVec.sub_self x

/-! Literal offsets: `(x ± a) ± b` as `x + c`, `c` computed from the literals `a` and `b`. -/

theorem add_add_lit {w : Nat} (x a b c : BitVec w) (h : a + b = c) : x + a + b = x + c := by
  rw [BitVec.add_assoc, h]

theorem sub_add_lit {w : Nat} (x a b c : BitVec w) (h : b - a = c) : x - a + b = x + c := by
  rw [← h, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-a) b]

theorem add_sub_lit {w : Nat} (x a b c : BitVec w) (h : a - b = c) : x + a - b = x + c := by
  rw [← h, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem sub_sub_lit {w : Nat} (x a b c : BitVec w) (h : -a - b = c) : x - a - b = x + c := by
  rw [← h, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

/-- Two offsets `BitVec.ofNat w a` and `BitVec.ofNat w b` subtracted, as one: `x - ofNat (a + b)`.
Unlike `sub_sub_lit`, the offsets need not be literals (`rsp - ofNat (8 * k) - ofNat 8`), and it is
`@[simp]`: each rewrite removes a subtraction, so it terminates. -/
@[simp] theorem sub_sub_ofNat {w : Nat} (x : BitVec w) (a b : Nat) :
    x - BitVec.ofNat w a - BitVec.ofNat w b = x - BitVec.ofNat w (a + b) := by
  rw [BitVec.sub_sub, ← BitVec.ofNat_add]

/-- `x + c` as `x - c'` where `-c' = c`. -/
theorem add_eq_sub_of_neg_eq {w : Nat} (x c c' : BitVec w) (h : -c' = c) :
    x + c = x - c' := by
  rw [BitVec.sub_eq_add_neg, h]

/-- `x - c` as `x + c'` where `-c' = c`. -/
theorem sub_eq_add_of_neg_eq {w : Nat} (x c c' : BitVec w) (h : -c' = c) :
    x - c = x + c' := by
  rw [BitVec.sub_eq_add_neg, ← h, BitVec.neg_neg]

/-- Two guards in turn as one (an indirect call's or jump's target, then its precondition's
guard). -/
theorem ite_ite_none {α : Type} {a b : Prop} [Decidable a] [Decidable b] (x : Option α) :
    (if a then (if b then x else none) else none) = if a ∧ b then x else none := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]

/-- Under an equality, the rest of a conjunction with its right side for its left. -/
theorem and_eq_subst {α : Sort _} {a t : α} (q : α → Prop) : (a = t ∧ q a) = (a = t ∧ q t) :=
  propext ⟨fun ⟨h, hq⟩ => ⟨h, h ▸ hq⟩, fun ⟨h, hq⟩ => ⟨h, h ▸ hq⟩⟩

/-! ### Memory after writes -/

theorem not_covers_of_isMem {c : Component} (h : c.isMem = false) (x : BitVec 64) :
    ¬ c.Covers x := by
  cases c <;> simp_all [Component.isMem, Component.Covers]

/-- Writes none of which is to memory keep it. -/
theorem applyWrites_external_of_noMem (t : RamState) {ws : List Write}
    (h : ∀ w ∈ ws, w.component.isMem = false) : (applyWrites t ws).external = t.external :=
  Std.ExtHashMap.ext_getElem? fun x => applyWrites_external_of_not_covers t ws x
    fun w hw => not_covers_of_isMem (h w hw) x

/-- A store's write applied: the memory with the value stored, on any memory (a process's lift
states the memory after a store with it, `<effect>_external`). -/
theorem applyWrites_mem_external {σ : Type} [PhysicalMemory σ] (t : X86.State σ) (a : BitVec 64)
    {n : Nat} (v : BitVec n) :
    (applyWrites t [⟨(Operand.mem a : Operand n), v⟩]).external = memStore t.external a v := rfl

/-- A store's write then a register's (CMPXCHG's, XADD's) applied: the memory with the value
stored. -/
theorem applyWrites_mem_reg_external {σ : Type} [PhysicalMemory σ] (t : X86.State σ)
    (a : BitVec 64) {n m : Nat} (v : BitVec n) (r : BitVec 5) (w : BitVec m) :
    (applyWrites t [⟨(Operand.mem a : Operand n), v⟩, ⟨(Operand.reg r : Operand m), w⟩]).external =
      memStore t.external a v := rfl

theorem applyWrites_pushEffect_external (rip v : RamState → BitVec 64) (t : RamState) :
    (applyWrites t (pushEffect rip v t).writes).external = memStore t.external (pushAddr t) (v t) := by
  simp [pushEffect, applyWrites_cons, applyWrites_nil, Write.apply_mk, Operand.write]

/-! ### Guards on the store -/

section Guards

variable {code : CodeMap} {p : BitVec 64} {e : RamState → Effect} {t : RamState} {mem : Ram}

theorem avoids_of_noMem (hmem : ∀ c ∈ (e t).components, c.isMem = false) :
    (e t).Avoids code :=
  Effect.Avoids.of_noMem (fun c hc => not_covers_of_isMem (hmem c hc)) code

theorem writesPresent_of_noMem (hmem : ∀ c ∈ (e t).components, c.isMem = false) :
    WritesPresent (e t) mem :=
  fun c hc x hx => absurd hx (not_covers_of_isMem (hmem c hc) x)

theorem guard_rip (hrip : t.RIP = p) (hmem : ∀ c ∈ (e t).components, c.isMem = false) :
    Guard code (fun s => s.RIP = p) e t mem :=
  ⟨hrip, avoids_of_noMem hmem, writesPresent_of_noMem hmem⟩

theorem loadOk_iff {a : BitVec 64} {len : Nat} (hext : t.external = mem) :
    MemReadable t a len ↔ LoadOk mem a len := by
  subst hext
  exact ⟨fun h => ⟨h.low, h.mem⟩, fun h => ⟨h.low, h.present⟩⟩

theorem guard_load_iff {addr : RamState → BitVec 64} {len : Nat} (hrip : t.RIP = p)
    (hext : t.external = mem) (hmem : ∀ c ∈ (e t).components, c.isMem = false) :
    Guard code (LoadPre p addr len) e t mem ↔ LoadOk mem (addr t) len :=
  ⟨fun h => (loadOk_iff hext).mp h.1.read, fun h => ⟨⟨hrip, (loadOk_iff hext).mpr h⟩,
    avoids_of_noMem hmem, writesPresent_of_noMem hmem⟩⟩

theorem guard_ret_iff (hrip : t.RIP = p) (hext : t.external = mem)
    (hmem : ∀ c ∈ (e t).components, c.isMem = false) :
    Guard code (RetPre p) e t mem ↔
      LoadOk mem (stackPtr t) 8 ∧ (memLoad mem (stackPtr t) 64).toNat < 2^32 := by
  have htop : stackTop t = memLoad mem (stackPtr t) 64 := by
    rw [← hext]
    rfl
  rw [htop.symm]
  refine ⟨fun h => ⟨(loadOk_iff hext).mp h.1.1.read, h.1.2⟩, fun h => ⟨⟨⟨hrip,
    (loadOk_iff hext).mpr h.1⟩, h.2⟩, avoids_of_noMem hmem, writesPresent_of_noMem hmem⟩⟩

/-- A guard whose precondition is a conjunction: the guard of its first part, and its second. -/
theorem guard_and {pre q : RamState → Prop} :
    Guard code (fun s => pre s ∧ q s) e t mem ↔ Guard code pre e t mem ∧ q t :=
  ⟨fun ⟨⟨h, hq⟩, ha, hw⟩ => ⟨⟨h, ha, hw⟩, hq⟩, fun ⟨⟨h, ha, hw⟩, hq⟩ => ⟨⟨h, hq⟩, ha, hw⟩⟩

/-- An effect whose only memory component is the `len` bytes at `a` avoids the code if none of them
is a byte of it. -/
theorem avoids_iff_of_mem {a : BitVec 64} {len : Nat}
    (hmem : (e t).components.filter Component.isMem = [.mem a len]) :
    (e t).Avoids code ↔ ∀ x ∈ code, ∀ i < len, x.1 ≠ a + BitVec.ofNat 64 i := by
  have hin : Component.mem a len ∈ (e t).components :=
    (List.mem_filter.mp (hmem ▸ List.mem_singleton_self _)).1
  have hc : ∀ c ∈ (e t).components, ∀ x, c.Covers x → c = .mem a len := by
    intro c hc x hx
    cases hm : c.isMem
    · exact absurd hx (not_covers_of_isMem hm x)
    · have h := List.mem_filter.mpr ⟨hc, hm⟩
      rw [hmem] at h
      exact List.mem_singleton.mp h
  refine ⟨fun hav x hx i hi he => hav x hx _ hin ⟨i, hi, he⟩, fun h x hx c hcm hcov => ?_⟩
  obtain rfl := hc c hcm _ hcov
  obtain ⟨i, hi, he⟩ := hcov
  exact h x hx i hi he

/-- An effect whose only memory component is the `len` bytes at `a` writes present bytes if they
are present. -/
theorem writesPresent_iff_of_mem {a : BitVec 64} {len : Nat}
    (hmem : (e t).components.filter Component.isMem = [.mem a len]) :
    WritesPresent (e t) mem ↔ ∀ i < len, (mem[a + BitVec.ofNat 64 i]?).isSome := by
  have hin : Component.mem a len ∈ (e t).components :=
    (List.mem_filter.mp (hmem ▸ List.mem_singleton_self _)).1
  refine ⟨fun h i hi => h _ hin _ ⟨i, hi, rfl⟩, fun h c hcm x hcov => ?_⟩
  cases hm : c.isMem
  · exact absurd hcov (not_covers_of_isMem hm x)
  · have hc := List.mem_filter.mpr ⟨hcm, hm⟩
    rw [hmem, List.mem_singleton] at hc
    subst hc
    obtain ⟨i, hi, rfl⟩ := hcov
    exact h i hi

/-- The guard of a store of the `len` bytes at `addr t`, the effect's only memory component. -/
theorem guard_store_iff {codeLen len : Nat} {addr : RamState → BitVec 64} (hrip : t.RIP = p)
    (hext : t.external = mem)
    (hmem : (e t).components.filter Component.isMem = [.mem (addr t) len]) :
    Guard code (StorePre p codeLen addr len) e t mem ↔ StoreOk code mem (addr t) len p codeLen := by
  subst hext
  have hin : Component.mem (addr t) len ∈ (e t).components :=
    (List.mem_filter.mp (hmem ▸ List.mem_singleton_self _)).1
  have hc : ∀ c ∈ (e t).components, ∀ x, c.Covers x → c = .mem (addr t) len := by
    intro c hc x hx
    cases hm : c.isMem
    · exact absurd hx (not_covers_of_isMem hm x)
    · have h := List.mem_filter.mpr ⟨hc, hm⟩
      rw [hmem] at h
      exact List.mem_singleton.mp h
  constructor
  · rintro ⟨⟨-, hw, hap⟩, hav, -⟩
    exact ⟨hw.low, hw.mem, hw.tables, hap, fun x hx i hi he => hav x hx _ hin ⟨i, hi, he⟩⟩
  · intro h
    refine ⟨⟨hrip, ⟨h.low, h.present, h.tables⟩, h.apart⟩, ?_, ?_⟩
    · intro x hx c hcm hcov
      obtain rfl := hc c hcm _ hcov
      obtain ⟨i, hi, he⟩ := hcov
      exact h.notCode x hx i hi he
    · intro c hcm x hcov
      obtain rfl := hc c hcm x hcov
      obtain ⟨i, hi, rfl⟩ := hcov
      exact h.present i hi

end Guards

end X86Proofs.Lift
