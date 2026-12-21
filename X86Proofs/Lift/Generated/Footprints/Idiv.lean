import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Idiv.Generated.M.Triple
import X86Proofs.Instructions.Idiv.Generated.M8.Triple
import X86Proofs.Instructions.Idiv.Generated.R.Triple
import X86Proofs.Instructions.Idiv.Generated.R8.Triple
import X86Proofs.Lift.Div

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem idivR16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (idivR16Effect p len src) ([.gpr src, .gpr 2, .gpr 0]) []
      [.reg 2, .reg 0, .flags, .rip] :=
  ⟨.ofLocal idivR16Effect_local, by lift_reads [idivR16Effect], by lift_closed, by lift_params,
    by lift_components [idivR16Effect_components]⟩

theorem idivR32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (idivR32Effect p len src) ([.gpr src, .gpr 2, .gpr 0]) []
      [.reg 2, .reg 0, .flags, .rip] :=
  ⟨.ofLocal idivR32Effect_local, by lift_reads [idivR32Effect], by lift_closed, by lift_params,
    by lift_components [idivR32Effect_components]⟩

theorem idivR64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (idivR64Effect p src) ([.gpr src, .gpr 2, .gpr 0]) []
      [.reg 2, .reg 0, .flags, .rip] :=
  ⟨.ofLocal idivR64Effect_local, by lift_reads [idivR64Effect], by lift_closed, by lift_params,
    by lift_components [idivR64Effect_components]⟩

theorem idivR8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (idivR8Effect p len src) ([.gpr src, .gpr 0]) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal idivR8Effect_local, by lift_reads [idivR8Effect], by lift_closed, by lift_params,
    by lift_components [idivR8Effect_components]⟩

theorem idivR8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) :
    EffectFootprint (σ := σ) p (idivR8NoRexEffect p len src) ([.gpr (byteRegGpr src), .gpr 0]) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal idivR8NoRexEffect_local, by lift_reads [idivR8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [idivR8NoRexEffect_components]⟩

theorem idivM16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (idivM16Effect p len am) (([.gpr 2, .gpr 0] : List Reg) ++ addrRegs am) []
      [.reg 2, .reg 0, .flags, .rip] :=
  ⟨.ofLocal idivM16Effect_local, by lift_reads [idivM16Effect], by lift_closed, by lift_params,
    by lift_components [idivM16Effect_components]⟩

theorem idivM32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (idivM32Effect p len am) (([.gpr 2, .gpr 0] : List Reg) ++ addrRegs am) []
      [.reg 2, .reg 0, .flags, .rip] :=
  ⟨.ofLocal idivM32Effect_local, by lift_reads [idivM32Effect], by lift_closed, by lift_params,
    by lift_components [idivM32Effect_components]⟩

theorem idivM64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (idivM64Effect p len am) (([.gpr 2, .gpr 0] : List Reg) ++ addrRegs am) []
      [.reg 2, .reg 0, .flags, .rip] :=
  ⟨.ofLocal idivM64Effect_local, by lift_reads [idivM64Effect], by lift_closed, by lift_params,
    by lift_components [idivM64Effect_components]⟩

theorem idivM8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (idivM8Effect p len am) (([.gpr 0] : List Reg) ++ addrRegs am) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal idivM8Effect_local, by lift_reads [idivM8Effect], by lift_closed, by lift_params,
    by lift_components [idivM8Effect_components]⟩

end X86Proofs.Lift
