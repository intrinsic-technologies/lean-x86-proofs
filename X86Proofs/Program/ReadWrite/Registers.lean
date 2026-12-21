import X86Proofs.Program.Effect

/-!
# The register file after an effect

An effect lists the registers it writes; these lemmas turn that into the whole general-purpose
register file after it (`t.GPR`), as `Vector.set` of the one written register
(`Effect.Holds.gprWrite`) or unchanged (`Effect.Holds.gprUnchanged`), so a run proof can track the
register file as a single value.
-/

namespace X86Proofs
open X86 X86.Machine X86.UserProcess

/-- A single full-register write determines the complete resulting register file. -/
theorem Effect.Holds.gprWrite {σ : Type} [PhysicalMemory σ] [MemoryLayout σ]
    {s t : X86.State σ} {e : Effect} (h : e.Holds s t)
    (dst : BitVec 5) (value : BitVec 64) (hw : e.writes = [⟨.reg dst, value⟩]) :
    t.GPR = Vector.set s.GPR dst.toNat value (by exact dst.isLt) := by
  have hv : (Operand.reg dst : Operand 64).read t = value := by
    simpa only [hw, Write.AllHold] using h.writes
  apply Vector.ext
  intro i hi
  have hmod : i % 2^5 = i := Nat.mod_eq_of_lt hi
  by_cases he : i = dst.toNat
  · subst i
    simpa only [Operand.read_reg64, gprIndex, Fin.getElem_fin, Vector.getElem_set_self] using hv
  · have hr : (BitVec.ofNat 5 i) ≠ dst := by
      intro h; have heq := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, hmod] at heq
      exact he heq
    have hn : Component.reg (BitVec.ofNat 5 i) ∉ e.components := by
      simp only [Effect.components, hw, List.map_cons, List.map_nil, Write.component_reg,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      cases e.flags <;> simp [hr]
    have hv := h.agrees.read (n := 64) hn
    simpa only [Operand.read_reg64, gprIndex, Fin.getElem_fin, BitVec.toNat_ofNat,
      hmod, Vector.getElem_set, he, Ne.symm he, ite_false] using hv

theorem Effect.Holds.gprWritePair {σ : Type} [PhysicalMemory σ] [MemoryLayout σ]
    {s t : X86.State σ} {e : Effect} (post : e.Holds s t) (r1 r2 : BitVec 5)
    (v1 v2 : BitVec 64) (writes : e.writes = [⟨(Operand.reg r1 : Operand 64), v1⟩, ⟨(Operand.reg r2 : Operand 64), v2⟩]) :
    t.GPR = Vector.set (Vector.set s.GPR r1.toNat v1 r1.isLt) r2.toNat v2 r2.isLt := by
  have values : (Operand.reg r1 : Operand 64).read t = v1 ∧ (Operand.reg r2 : Operand 64).read t = v2 := by
    simpa only [writes, Write.AllHold, and_true] using post.writes
  apply Vector.ext
  intro i hi
  have hmod : i % 2^5 = i := Nat.mod_eq_of_lt hi
  by_cases second : i = r2.toNat
  · subst i
    simpa only [Operand.read_reg64, gprIndex, Fin.getElem_fin, Vector.getElem_set_self] using values.2
  by_cases first : i = r1.toNat
  · subst i
    simpa only [Operand.read_reg64, gprIndex, Fin.getElem_fin, Vector.getElem_set,
      Ne.symm second, ite_false, ite_true] using values.1
  have distinct (r : BitVec 5) (hne : i ≠ r.toNat) : BitVec.ofNat 5 i ≠ r := by
    intro eq
    have same := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat, hmod] at same
    exact hne same
  have unchanged : Component.reg (BitVec.ofNat 5 i) ∉ e.components := by
    simp only [Effect.components, writes, List.map_cons, List.map_nil, Write.component_reg,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    cases e.flags <;> simp [distinct _ first, distinct _ second]
  have original := post.agrees.read (n := 64) unchanged
  simpa only [Operand.read_reg64, gprIndex, Fin.getElem_fin, BitVec.toNat_ofNat, hmod,
    Vector.getElem_set, Ne.symm first, Ne.symm second, ite_false] using original

/-- A frame with no general-purpose-register writes preserves that register file. -/
theorem AgreesExcept.gprUnchanged {σ : Type} [PhysicalMemory σ] [MemoryLayout σ]
    {s t : X86.State σ} {cs : List Component} (h : AgreesExcept cs s t)
    (hw : ∀ r, Component.reg r ∉ cs) : t.GPR = s.GPR := by
  apply Vector.ext
  intro i hi
  have hmod : i % 2^5 = i := Nat.mod_eq_of_lt hi
  have hv := h.read (n := 64) (hw (BitVec.ofNat 5 i))
  simpa only [Operand.read_reg64, gprIndex, Fin.getElem_fin, BitVec.toNat_ofNat, hmod] using hv

/-- Effects without general-purpose-register writes preserve that register file. -/
theorem Effect.Holds.gprUnchanged {σ : Type} [PhysicalMemory σ] [MemoryLayout σ]
    {s t : X86.State σ} {e : Effect} (h : e.Holds s t)
    (hw : ∀ r, Component.reg r ∉ e.components) : t.GPR = s.GPR := h.agrees.gprUnchanged hw

end X86Proofs
