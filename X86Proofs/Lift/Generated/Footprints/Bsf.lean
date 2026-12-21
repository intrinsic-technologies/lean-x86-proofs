import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Bsf.Generated.RM.Triple
import X86Proofs.Instructions.Bsf.Generated.RR.Triple
import X86Proofs.Lift.Div

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem bsfR16R16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (bsfR16R16Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal bsfR16R16Effect_local, by lift_reads [bsfR16R16Effect], by lift_closed, by lift_params,
    by lift_components [bsfR16R16Effect_components]⟩

theorem bsfR32R32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (bsfR32R32Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal bsfR32R32Effect_local, by lift_reads [bsfR32R32Effect], by lift_closed, by lift_params,
    by lift_components [bsfR32R32Effect_components]⟩

theorem bsfR64R64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (bsfR64R64Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal bsfR64R64Effect_local, by lift_reads [bsfR64R64Effect], by lift_closed, by lift_params,
    by lift_components [bsfR64R64Effect_components]⟩

theorem bsfR16M16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (bsfR16M16Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal bsfR16M16Effect_local, by lift_reads [bsfR16M16Effect], by lift_closed, by lift_params,
    by lift_components [bsfR16M16Effect_components]⟩

theorem bsfR32M32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (bsfR32M32Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal bsfR32M32Effect_local, by lift_reads [bsfR32M32Effect], by lift_closed, by lift_params,
    by lift_components [bsfR32M32Effect_components]⟩

theorem bsfR64M64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (bsfR64M64Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal bsfR64M64Effect_local, by lift_reads [bsfR64M64Effect], by lift_closed, by lift_params,
    by lift_components [bsfR64M64Effect_components]⟩

end X86Proofs.Lift
