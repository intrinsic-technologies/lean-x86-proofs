import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Shufps.Generated.XXI.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem shufpsXmmXmmImm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (shufpsXmmXmmImm8Effect p len dst src imm) ([.xmm dst, .xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal shufpsXmmXmmImm8Effect_local, by lift_reads [shufpsXmmXmmImm8Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [shufpsXmmXmmImm8Effect_components]⟩

end X86Proofs.Lift
