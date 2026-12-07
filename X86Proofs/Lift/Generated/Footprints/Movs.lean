import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Movs.Generated.Rep.Triple
import X86Proofs.Instructions.Movs.Triple
import X86Proofs.Lift.Lemma.Rep
import X86Proofs.Lift.Rep

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem repMovsbEffect_footprint (p : BitVec 64) :
    EffectFootprint (σ := Ram) p (repMovsbEffect p) ([.gpr 6, .gpr 7, .gpr 1, .df]) []
      [.reg 6, .reg 7, .reg 1, .rip] :=
  ⟨.ofLocal repMovsbEffect_local, repMovsbEffect_reads p, by lift_closed, by lift_params,
    by lift_components [repMovsbEffect_components]⟩

theorem repMovsdEffect_footprint (p : BitVec 64) :
    EffectFootprint (σ := Ram) p (repMovsdEffect p) ([.gpr 6, .gpr 7, .gpr 1, .df]) []
      [.reg 6, .reg 7, .reg 1, .rip] :=
  ⟨.ofLocal repMovsdEffect_local, repMovsdEffect_reads p, by lift_closed, by lift_params,
    by lift_components [repMovsdEffect_components]⟩

theorem movsbEffect_footprint (p : BitVec 64) :
    EffectFootprint (σ := Ram) p (movsbEffect p) ([.gpr 6, .gpr 7, .df]) []
      [.reg 6, .reg 7, .rip] :=
  ⟨.ofLocal movsbEffect_local, by lift_reads [movsbEffect], by lift_closed, by lift_params,
    by lift_components [movsbEffect_components]⟩

end X86Proofs.Lift
