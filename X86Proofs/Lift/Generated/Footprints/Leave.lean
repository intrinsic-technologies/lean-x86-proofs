import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Leave.Generated.Frame.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem leaveEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) :
    EffectFootprint (σ := σ) p (leaveEffect p len) ([.gpr 5]) []
      [.reg 4, .reg 5, .rip] :=
  ⟨.ofLocal leaveEffect_local, by lift_reads [leaveEffect], by lift_closed, by lift_params,
    by lift_components [leaveEffect_components]⟩

end X86Proofs.Lift
