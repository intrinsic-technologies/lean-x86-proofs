import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Punpckhqdq.Generated.XX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem punpckhqdqXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (punpckhqdqXmmXmmEffect p len dst src) ([.xmm dst, .xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal punpckhqdqXmmXmmEffect_local, by lift_reads [punpckhqdqXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [punpckhqdqXmmXmmEffect_components]⟩

end X86Proofs.Lift
