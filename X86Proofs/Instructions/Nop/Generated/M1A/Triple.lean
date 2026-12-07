import X86Proofs.Instructions.Nop.Generated.M1A.Step
import X86Proofs.Instructions.Nop.Generated.M1A.Encode
import X86Proofs.Instructions.Nop.Triple

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem nop_1a_m_effect_step [Bindings] [MemoryModel σ] (p : BitVec 64) (pre : List UInt8)
    (hpre : ∀ q ∈ pre, NopPrefix q) (hlen : pre.length ≤ 7) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hb : am.rexB = 0) (hx : am.rexX = 0) :
    StepEffect (σ := σ) (fun s => s.RIP = p) (codeRange p (encodeNop1AM pre reg am))
      (fun _ => nopEffect p (nopMemLen pre am)) := by
  rintro s h hcode rfl
  have hl := hcode.below (by simp [encodeNop1AM]; omega) (by
    have := am.tail_length_le
    simp [encodeNop1AM]; omega)
  simp only [encodeNop1AM, List.length_append, List.length_cons] at hl
  exact ⟨_, nop_1a_m_step s h pre hpre hlen am hv hb hx reg hcode.bytesAt
      (by simp only [nopMemLen]; omega),
    ReadyToStep.afterStep_withNextIP h _ _, nopEffect_holds h _⟩

theorem nop_1a_m_effect_exact [Bindings] [MemoryModel σ] (p : BitVec 64) (pre : List UInt8)
    (hpre : ∀ q ∈ pre, NopPrefix q) (hlen : pre.length ≤ 7) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hb : am.rexB = 0) (hx : am.rexX = 0) :
    StepExact (σ := σ) (fun s => s.RIP = p) (codeRange p (encodeNop1AM pre reg am))
      (fun _ => nopEffect p (nopMemLen pre am)) :=
  StepExact.of_keeps (fun s h hcode hpre' => by
      obtain rfl := hpre'
      have hl := hcode.below (by simp [encodeNop1AM]; omega) (by
        have := am.tail_length_le
        simp [encodeNop1AM]; omega)
      simp only [encodeNop1AM, List.length_append, List.length_cons] at hl
      exact ⟨_, nop_1a_m_step s h pre hpre hlen am hv hb hx reg hcode.bytesAt
        (by simp only [nopMemLen]; omega), rfl⟩)
    (fun _ _ => by simp [Component.isMem])

theorem nop_1a_m_triple_of_bytes [Bindings] (p : BitVec 64) (pre : List UInt8)
    (hpre : ∀ q ∈ pre, NopPrefix q) (hlen : pre.length ≤ 7) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hb : am.rexB = 0) (hx : am.rexX = 0) :
    Triple (fun s => s.RIP = p) (codeRange p (encodeNop1AM pre reg am))
      (Effect.post fun _ => nopEffect p (nopMemLen pre am)) :=
  Triple.of_effect (fun _ _ => nopEffect_avoids p _ _)
    (nop_1a_m_effect_step p pre hpre hlen reg am hv hb hx)

theorem nop_1a_m_triple [Bindings] (p : BitVec 64) (pre : List UInt8) (reg : BitVec 3) (am : AddrMode)
    (bytes : List UInt8) (len : Nat) (hpre : ∀ q ∈ pre, NopPrefix q) (hlen : pre.length ≤ 7)
    (hv : am.Valid) (hb : am.rexB = 0) (hx : am.rexX = 0)
    (hbytes : encodeNop1AM pre reg am = bytes) (hl : nopMemLen pre am = len) :
    Triple (fun s => s.RIP = p) (codeRange p bytes) (Effect.post fun _ => nopEffect p len) := by
  subst hbytes hl
  exact nop_1a_m_triple_of_bytes p pre hpre hlen reg am hv hb hx

end X86Proofs
