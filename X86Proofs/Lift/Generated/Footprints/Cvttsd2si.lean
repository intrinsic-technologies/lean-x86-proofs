import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Cvttsd2si.Generated.R32X.Triple
import X86Proofs.Lift.Float
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem cvttsd2siR32XmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (cvttsd2siR32XmmEffect p len dst src) ([.xmm src, .mxcsr]) []
      [.mxcsr, .reg dst, .rip] :=
  ⟨.ofLocal cvttsd2siR32XmmEffect_local, by lift_reads [cvttsd2siR32XmmEffect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get], by lift_closed, by lift_params,
    by lift_components [cvttsd2siR32XmmEffect_components]⟩

end X86Proofs.Lift
