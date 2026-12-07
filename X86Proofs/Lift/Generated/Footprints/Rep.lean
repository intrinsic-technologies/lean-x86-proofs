import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Movs.RepTriple
import X86Proofs.Lift.Lemma.Rep
import X86Proofs.Lift.Rep

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem repMovsqEffect_footprint (p : BitVec 64) :
    EffectFootprint (σ := Ram) p (repMovsqEffect p) ([.gpr 6, .gpr 7, .gpr 1, .df]) []
      [.reg 6, .reg 7, .reg 1, .rip] :=
  ⟨.ofLocal repMovsqEffect_local, repMovsqEffect_reads p, by lift_closed, by lift_params,
    by lift_components [repMovsqEffect_components]⟩

end X86Proofs.Lift
