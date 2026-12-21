import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Bsr.Generated.RM.Triple
import X86Proofs.Instructions.Bsr.Generated.RR.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem bsrR16R16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (bsrR16R16Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal bsrR16R16Effect_local, by lift_reads [bsrR16R16Effect], by lift_closed, by lift_params,
    by lift_components [bsrR16R16Effect_components]⟩

theorem bsrR32R32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (bsrR32R32Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal bsrR32R32Effect_local, by lift_reads [bsrR32R32Effect], by lift_closed, by lift_params,
    by lift_components [bsrR32R32Effect_components]⟩

theorem bsrR64R64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (bsrR64R64Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal bsrR64R64Effect_local, by lift_reads [bsrR64R64Effect], by lift_closed, by lift_params,
    by lift_components [bsrR64R64Effect_components]⟩

theorem bsrR16M16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (bsrR16M16Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal bsrR16M16Effect_local, by lift_reads [bsrR16M16Effect], by lift_closed, by lift_params,
    by lift_components [bsrR16M16Effect_components]⟩

theorem bsrR32M32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (bsrR32M32Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal bsrR32M32Effect_local, by lift_reads [bsrR32M32Effect], by lift_closed, by lift_params,
    by lift_components [bsrR32M32Effect_components]⟩

theorem bsrR64M64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (bsrR64M64Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal bsrR64M64Effect_local, by lift_reads [bsrR64M64Effect], by lift_closed, by lift_params,
    by lift_components [bsrR64M64Effect_components]⟩

end X86Proofs.Lift
