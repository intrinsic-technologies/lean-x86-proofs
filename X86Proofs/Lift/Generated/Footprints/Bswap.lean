import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Bswap.Generated.R.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem bswapR32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (r : BitVec 5) :
    EffectFootprint (σ := σ) p (bswapR32Effect p len r) ([.gpr r]) []
      [.reg r, .rip] :=
  ⟨.ofLocal bswapR32Effect_local, by lift_reads [bswapR32Effect], by lift_closed, by lift_params,
    by lift_components [bswapR32Effect_components]⟩

theorem bswapR64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (r : BitVec 5) :
    EffectFootprint (σ := σ) p (bswapR64Effect p len r) ([.gpr r]) []
      [.reg r, .rip] :=
  ⟨.ofLocal bswapR64Effect_local, by lift_reads [bswapR64Effect], by lift_closed, by lift_params,
    by lift_components [bswapR64Effect_components]⟩

end X86Proofs.Lift
