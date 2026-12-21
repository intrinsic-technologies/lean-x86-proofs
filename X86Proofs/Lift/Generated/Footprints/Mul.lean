import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Mul.Generated.M.Triple
import X86Proofs.Instructions.Mul.Generated.M8.Triple
import X86Proofs.Instructions.Mul.Generated.R.Triple
import X86Proofs.Instructions.Mul.Generated.R8.Triple
import X86Proofs.Instructions.Mul.Operation

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem mulR16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (mulR16Effect p len src) ([.gpr src, .gpr 0, .gpr 2]) []
      [.reg 0, .reg 2, .flags, .rip] :=
  ⟨.ofLocal mulR16Effect_local, by lift_reads [mulR16Effect, mulFlags], by lift_closed, by lift_params,
    by lift_components [mulR16Effect_components]⟩

theorem mulR32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (mulR32Effect p len src) ([.gpr src, .gpr 0]) []
      [.reg 0, .reg 2, .flags, .rip] :=
  ⟨.ofLocal mulR32Effect_local, by lift_reads [mulR32Effect, mulFlags], by lift_closed, by lift_params,
    by lift_components [mulR32Effect_components]⟩

theorem mulR64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (mulR64Effect p src) ([.gpr src, .gpr 0]) []
      [.reg 0, .reg 2, .flags, .rip] :=
  ⟨.ofLocal mulR64Effect_local, by lift_reads [mulR64Effect, mulFlags], by lift_closed, by lift_params,
    by lift_components [mulR64Effect_components]⟩

theorem mulR8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (mulR8Effect p len src) ([.gpr src, .gpr 0]) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal mulR8Effect_local, by lift_reads [mulR8Effect, mulFlags], by lift_closed, by lift_params,
    by lift_components [mulR8Effect_components]⟩

theorem mulR8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) :
    EffectFootprint (σ := σ) p (mulR8NoRexEffect p len src) ([.gpr (byteRegGpr src), .gpr 0]) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal mulR8NoRexEffect_local, by lift_reads [mulR8NoRexEffect, mulFlags], by lift_closed, by lift_params,
    by lift_components [mulR8NoRexEffect_components]⟩

theorem mulM16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (mulM16Effect p len am) (([.gpr 0, .gpr 2] : List Reg) ++ addrRegs am) []
      [.reg 0, .reg 2, .flags, .rip] :=
  ⟨.ofLocal mulM16Effect_local, by lift_reads [mulM16Effect, mulFlags], by lift_closed, by lift_params,
    by lift_components [mulM16Effect_components]⟩

theorem mulM32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (mulM32Effect p len am) (([.gpr 0] : List Reg) ++ addrRegs am) []
      [.reg 0, .reg 2, .flags, .rip] :=
  ⟨.ofLocal mulM32Effect_local, by lift_reads [mulM32Effect, mulFlags], by lift_closed, by lift_params,
    by lift_components [mulM32Effect_components]⟩

theorem mulM64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (mulM64Effect p len am) (([.gpr 0] : List Reg) ++ addrRegs am) []
      [.reg 0, .reg 2, .flags, .rip] :=
  ⟨.ofLocal mulM64Effect_local, by lift_reads [mulM64Effect, mulFlags], by lift_closed, by lift_params,
    by lift_components [mulM64Effect_components]⟩

theorem mulM8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (mulM8Effect p len am) (([.gpr 0] : List Reg) ++ addrRegs am) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal mulM8Effect_local, by lift_reads [mulM8Effect, mulFlags], by lift_closed, by lift_params,
    by lift_components [mulM8Effect_components]⟩

end X86Proofs.Lift
