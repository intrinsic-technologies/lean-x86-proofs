import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Stos.Generated.Rep.Triple
import X86Proofs.Lift.Lemma.Rep
import X86Proofs.Lift.Rep

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem repStosbEffect_footprint (p : BitVec 64) :
    EffectFootprint (σ := Ram) p (repStosbEffect p) ([.gpr 0, .gpr 7, .gpr 1, .df]) []
      [.reg 7, .reg 1, .rip] :=
  ⟨.ofLocal repStosbEffect_local, repStosbEffect_reads p, by lift_closed, by lift_params,
    by lift_components [repStosbEffect_components]⟩

theorem repStoswEffect_footprint (p : BitVec 64) :
    EffectFootprint (σ := Ram) p (repStoswEffect p) ([.gpr 0, .gpr 7, .gpr 1, .df]) []
      [.reg 7, .reg 1, .rip] :=
  ⟨.ofLocal repStoswEffect_local, repStoswEffect_reads p, by lift_closed, by lift_params,
    by lift_components [repStoswEffect_components]⟩

theorem repStosdEffect_footprint (p : BitVec 64) :
    EffectFootprint (σ := Ram) p (repStosdEffect p) ([.gpr 0, .gpr 7, .gpr 1, .df]) []
      [.reg 7, .reg 1, .rip] :=
  ⟨.ofLocal repStosdEffect_local, repStosdEffect_reads p, by lift_closed, by lift_params,
    by lift_components [repStosdEffect_components]⟩

theorem repStosqEffect_footprint (p : BitVec 64) :
    EffectFootprint (σ := Ram) p (repStosqEffect p) ([.gpr 0, .gpr 7, .gpr 1, .df]) []
      [.reg 7, .reg 1, .rip] :=
  ⟨.ofLocal repStosqEffect_local, repStosqEffect_reads p, by lift_closed, by lift_params,
    by lift_components [repStosqEffect_components]⟩

end X86Proofs.Lift
