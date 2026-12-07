import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Cwd.Generated.Acc.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem cqoEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) :
    EffectFootprint (σ := σ) p (cqoEffect p len) ([.gpr 0]) []
      [.reg 2, .rip] :=
  ⟨.ofLocal cqoEffect_local, by lift_reads [cqoEffect], by lift_closed, by lift_params,
    by lift_components [cqoEffect_components]⟩

theorem cdqEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) :
    EffectFootprint (σ := σ) p (cdqEffect p len) ([.gpr 0]) []
      [.reg 2, .rip] :=
  ⟨.ofLocal cdqEffect_local, by lift_reads [cdqEffect], by lift_closed, by lift_params,
    by lift_components [cdqEffect_components]⟩

theorem cwdEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) :
    EffectFootprint (σ := σ) p (cwdEffect p len) ([.gpr 0, .gpr 2]) []
      [.reg 2, .rip] :=
  ⟨.ofLocal cwdEffect_local, by lift_reads [cwdEffect], by lift_closed, by lift_params,
    by lift_components [cwdEffect_components]⟩

end X86Proofs.Lift
