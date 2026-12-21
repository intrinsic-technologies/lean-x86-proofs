import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Movsxd.Generated.RM32.Triple
import X86Proofs.Instructions.Movsxd.Generated.RR32.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem movsxdR16R16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movsxdR16R16Effect p len dst src) ([.gpr src, .gpr dst]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movsxdR16R16Effect_local, by lift_reads [movsxdR16R16Effect], by lift_closed, by lift_params,
    by lift_components [movsxdR16R16Effect_components]⟩

theorem movsxdR32R32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movsxdR32R32Effect p len dst src) ([.gpr src]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movsxdR32R32Effect_local, by lift_reads [movsxdR32R32Effect], by lift_closed, by lift_params,
    by lift_components [movsxdR32R32Effect_components]⟩

theorem movsxdR64R32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movsxdR64R32Effect p len dst src) ([.gpr src]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movsxdR64R32Effect_local, by lift_reads [movsxdR64R32Effect], by lift_closed, by lift_params,
    by lift_components [movsxdR64R32Effect_components]⟩

theorem movsxdR16M16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movsxdR16M16Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movsxdR16M16Effect_local, by lift_reads [movsxdR16M16Effect], by lift_closed, by lift_params,
    by lift_components [movsxdR16M16Effect_components]⟩

theorem movsxdR32M32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movsxdR32M32Effect p len dst am) (addrRegs am) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movsxdR32M32Effect_local, by lift_reads [movsxdR32M32Effect], by lift_closed, by lift_params,
    by lift_components [movsxdR32M32Effect_components]⟩

theorem movsxdR64M32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movsxdR64M32Effect p len dst am) (addrRegs am) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movsxdR64M32Effect_local, by lift_reads [movsxdR64M32Effect], by lift_closed, by lift_params,
    by lift_components [movsxdR64M32Effect_components]⟩

end X86Proofs.Lift
