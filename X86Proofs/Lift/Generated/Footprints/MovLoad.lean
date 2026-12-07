import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.MovLoad.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem movR32M32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movR32M32Effect p dst am) (addrRegs am) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movR32M32Effect_local, by lift_reads [movR32M32Effect, movLoadLen], by lift_closed, by lift_params,
    by lift_components [movR32M32Effect_components]⟩

theorem movR64M64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movR64M64Effect p dst am) (addrRegs am) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movR64M64Effect_local, by lift_reads [movR64M64Effect, movLoadLen], by lift_closed, by lift_params,
    by lift_components [movR64M64Effect_components]⟩

end X86Proofs.Lift
