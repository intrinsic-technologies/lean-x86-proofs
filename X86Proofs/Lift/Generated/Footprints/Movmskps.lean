import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Movmskps.Generated.RX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem movmskpsR32XmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movmskpsR32XmmEffect p len dst src) ([.xmm src]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movmskpsR32XmmEffect_local, by lift_reads [movmskpsR32XmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movmskpsR32XmmEffect_components]⟩

end X86Proofs.Lift
