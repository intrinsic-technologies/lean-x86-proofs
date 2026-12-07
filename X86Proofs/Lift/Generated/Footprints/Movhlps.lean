import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Movhlps.Generated.XX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem movhlpsXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movhlpsXmmXmmEffect p len dst src) ([.xmm dst, .xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movhlpsXmmXmmEffect_local, by lift_reads [movhlpsXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movhlpsXmmXmmEffect_components]⟩

end X86Proofs.Lift
