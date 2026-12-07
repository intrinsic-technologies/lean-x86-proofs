import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Cbw.Generated.Acc.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem cdqeEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) :
    EffectFootprint (σ := σ) p (cdqeEffect p len) ([.gpr 0]) []
      [.reg 0, .rip] :=
  ⟨.ofLocal cdqeEffect_local, by lift_reads [cdqeEffect], by lift_closed, by lift_params,
    by lift_components [cdqeEffect_components]⟩

theorem cwdeEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) :
    EffectFootprint (σ := σ) p (cwdeEffect p len) ([.gpr 0]) []
      [.reg 0, .rip] :=
  ⟨.ofLocal cwdeEffect_local, by lift_reads [cwdeEffect], by lift_closed, by lift_params,
    by lift_components [cwdeEffect_components]⟩

theorem cbwEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) :
    EffectFootprint (σ := σ) p (cbwEffect p len) ([.gpr 0]) []
      [.reg 0, .rip] :=
  ⟨.ofLocal cbwEffect_local, by lift_reads [cbwEffect], by lift_closed, by lift_params,
    by lift_components [cbwEffect_components]⟩

end X86Proofs.Lift
