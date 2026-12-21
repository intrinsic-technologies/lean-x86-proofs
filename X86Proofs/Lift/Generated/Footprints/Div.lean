import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Div.Generated.M.Triple
import X86Proofs.Instructions.Div.Generated.M8.Triple
import X86Proofs.Instructions.Div.Generated.R.Triple
import X86Proofs.Instructions.Div.Generated.R8.Triple
import X86Proofs.Lift.Div

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem divR16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (divR16Effect p len src) ([.gpr src, .gpr 2, .gpr 0]) []
      [.reg 2, .reg 0, .flags, .rip] :=
  ⟨.ofLocal divR16Effect_local, by lift_reads [divR16Effect], by lift_closed, by lift_params,
    by lift_components [divR16Effect_components]⟩

theorem divR32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (divR32Effect p len src) ([.gpr src, .gpr 2, .gpr 0]) []
      [.reg 2, .reg 0, .flags, .rip] :=
  ⟨.ofLocal divR32Effect_local, by lift_reads [divR32Effect], by lift_closed, by lift_params,
    by lift_components [divR32Effect_components]⟩

theorem divR64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (divR64Effect p src) ([.gpr src, .gpr 2, .gpr 0]) []
      [.reg 2, .reg 0, .flags, .rip] :=
  ⟨.ofLocal divR64Effect_local, by lift_reads [divR64Effect], by lift_closed, by lift_params,
    by lift_components [divR64Effect_components]⟩

theorem divR8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (divR8Effect p len src) ([.gpr src, .gpr 0]) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal divR8Effect_local, by lift_reads [divR8Effect], by lift_closed, by lift_params,
    by lift_components [divR8Effect_components]⟩

theorem divR8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) :
    EffectFootprint (σ := σ) p (divR8NoRexEffect p len src) ([.gpr (byteRegGpr src), .gpr 0]) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal divR8NoRexEffect_local, by lift_reads [divR8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [divR8NoRexEffect_components]⟩

theorem divM16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (divM16Effect p len am) (([.gpr 2, .gpr 0] : List Reg) ++ addrRegs am) []
      [.reg 2, .reg 0, .flags, .rip] :=
  ⟨.ofLocal divM16Effect_local, by lift_reads [divM16Effect], by lift_closed, by lift_params,
    by lift_components [divM16Effect_components]⟩

theorem divM32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (divM32Effect p len am) (([.gpr 2, .gpr 0] : List Reg) ++ addrRegs am) []
      [.reg 2, .reg 0, .flags, .rip] :=
  ⟨.ofLocal divM32Effect_local, by lift_reads [divM32Effect], by lift_closed, by lift_params,
    by lift_components [divM32Effect_components]⟩

theorem divM64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (divM64Effect p len am) (([.gpr 2, .gpr 0] : List Reg) ++ addrRegs am) []
      [.reg 2, .reg 0, .flags, .rip] :=
  ⟨.ofLocal divM64Effect_local, by lift_reads [divM64Effect], by lift_closed, by lift_params,
    by lift_components [divM64Effect_components]⟩

theorem divM8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (divM8Effect p len am) (([.gpr 0] : List Reg) ++ addrRegs am) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal divM8Effect_local, by lift_reads [divM8Effect], by lift_closed, by lift_params,
    by lift_components [divM8Effect_components]⟩

end X86Proofs.Lift
