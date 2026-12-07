
import X86Proofs.Instructions.Fldln2.Generated.Fldln2.Step
import X86Proofs.Program.Effect
import X86Proofs.Program.Compose

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

def fldln2Effect (p : BitVec 64) (len : Nat) (top : BitVec 3) (s : RamState) : Effect :=
  x87Effect p len [(top - 1, x87Const 5 (fcwRC ((Operand.fcw : Operand 16).read s)))]
    (ftwSet ((Operand.ftw : Operand 16).read s) (top - 1)
        (x87Tag (x87Const 5 (fcwRC ((Operand.fcw : Operand 16).read s)))))
    (fswSetTop ((Operand.fsw : Operand 16).read s) (top - 1)) (2) (0) s

@[simp] theorem fldln2Effect_components (p : BitVec 64) (len : Nat) (top : BitVec 3) (s : RamState)
    :
    (fldln2Effect p len top s).components = [.fpr (top - 1), .ftw, .fsw, .fcc, .fpuPtr, .rip] := rfl

theorem fldln2_effect_step [Bindings] (p : BitVec 64) (top : BitVec 3) :
    StepEffect (fun s => X87Pre p top s ∧ ftwTag s.FP87_Tag_Word (top + 7) = 3)
      (codeRange p [0xD9, 0xED]) (fldln2Effect p 2 top) := by
  rintro s h hcode ⟨⟨hp, hcr0, hes, hm, hfdp, htop⟩, hpush⟩
  subst hp htop
  have hlow : s.RIP.toNat + 2 ≤ 2^32 := by
    have := hcode.low (by simp) (by simp)
    simp only [List.length_cons, List.length_nil] at this
    omega
  have hstep := fldln2_step s h hcr0 hes hm hfdp [] (by simp) (by simp) rfl rfl 0xED (by decide)
    (by decide) (by decide) hpush hcode.bytesAt hlow
  have hh : (fldln2Effect s.RIP 2 (fswTop s.FP87_Status) s).Holds s _ :=
    x87Effect_holds h 2 s.RIP rfl (fun t => 3) _
      (fun t => fprSet t.FP87 (fswTop t.FP87_Status - 1) (x87Const 5 (fcwRC t.FP87_Control)))
      (fun t => ftwSet t.FP87_Tag_Word (fswTop t.FP87_Status - 1)
          (x87Tag (x87Const 5 (fcwRC t.FP87_Control))))
      (fun t => fswSetTop (fldStatus t.FP87_Status t.oracle) (fswTop t.FP87_Status - 1)) _ _ _ _
      (by
        intro rv hrv
        simp only [List.mem_singleton] at hrv
        subst hrv
        exact fprSet_get_self _ _ _)
      (by
        intro r hr
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hr
        exact fprSet_get_of_ne _ (Ne.symm hr) _)
      (by
        x87_simp)
      (by
        simp only [Operand.read_fsw, fswRest_fswSetTop, fswRest_fldStatus]
        rfl)
      (by
        simp only [fswCC_fswSetTop]
        exact fswCC_fldStatus_c1 _ _)
  exact ⟨_, hstep, h.of_agreesExcept hh.agrees h.ram.memory.tables, hh⟩

theorem fldln2_triple [Bindings] (p : BitVec 64) (top : BitVec 3) :
    Triple (fun s => X87Pre p top s ∧ ftwTag s.FP87_Tag_Word (top + 7) = 3)
      (codeRange p [0xD9, 0xED]) (Effect.post (fldln2Effect p 2 top)) :=
  Triple.of_effect (fun s _ => Effect.Avoids.of_noMem
    (by rw [fldln2Effect_components]; simp [Component.Covers]) _)
    (fldln2_effect_step p top)

attribute [x86_compose] fldln2Effect

@[x86_local] theorem fldln2Effect_local {p : BitVec 64} {len : Nat} {top : BitVec 3} :
    Effect.Local (fldln2Effect p len top) := by
  effect_local [fldln2Effect, x87Effect]

end X86Proofs
