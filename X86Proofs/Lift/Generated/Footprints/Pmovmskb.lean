import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Pmovmskb.Generated.RX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem pmovmskbR32XmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (pmovmskbR32XmmEffect p len dst src) ([.xmm src]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal pmovmskbR32XmmEffect_local, by lift_reads [pmovmskbR32XmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [pmovmskbR32XmmEffect_components]⟩

end X86Proofs.Lift
