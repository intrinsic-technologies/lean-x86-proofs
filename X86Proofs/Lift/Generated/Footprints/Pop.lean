import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Pop.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem popR64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (popR64Effect p len dst) ([.gpr 4]) []
      [.reg dst, .reg 4, .rip] :=
  ⟨.ofLocal popR64Effect_local, by lift_reads [popR64Effect], by lift_closed, by lift_params,
    by lift_components [popR64Effect_components]⟩

end X86Proofs.Lift
