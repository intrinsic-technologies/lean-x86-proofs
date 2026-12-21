import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Lea.Generated.RM.Triple
import X86Proofs.Instructions.Lea.Operation
import X86Proofs.Instructions.Lea.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem leaR64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (leaR64Effect p dst am) (addrRegs am) []
      [.reg dst, .rip] :=
  ⟨.ofLocal leaR64Effect_local, by lift_reads [leaR64Effect, leaLen], by lift_closed, by lift_params,
    by lift_components [leaR64Effect_components]⟩

theorem leaR16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (leaR16Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .rip] :=
  ⟨.ofLocal leaR16Effect_local, by lift_reads [leaR16Effect, leaSpec], by lift_closed, by lift_params,
    by lift_components [leaR16Effect_components]⟩

theorem leaR32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (leaR32Effect p len dst am) (addrRegs am) []
      [.reg dst, .rip] :=
  ⟨.ofLocal leaR32Effect_local, by lift_reads [leaR32Effect, leaSpec], by lift_closed, by lift_params,
    by lift_components [leaR32Effect_components]⟩

end X86Proofs.Lift
