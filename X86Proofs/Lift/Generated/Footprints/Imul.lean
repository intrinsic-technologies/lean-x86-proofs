import X86Proofs.Lift.Footprint
import X86Proofs.Core.Bits
import X86Proofs.Instructions.Imul.Generated.M.Triple
import X86Proofs.Instructions.Imul.Generated.M8.Triple
import X86Proofs.Instructions.Imul.Generated.R.Triple
import X86Proofs.Instructions.Imul.Generated.R8.Triple
import X86Proofs.Instructions.Imul.Generated.RM.Triple
import X86Proofs.Instructions.Imul.Generated.RMImm32.Triple
import X86Proofs.Instructions.Imul.Generated.RMImm8.Triple
import X86Proofs.Instructions.Imul.Generated.RR.Triple
import X86Proofs.Instructions.Imul.Generated.RRImm32.Triple
import X86Proofs.Instructions.Imul.Generated.RRImm8.Triple
import X86Proofs.Instructions.Imul.Operation
import X86Proofs.Instructions.Mul.Operation

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem imulR16R16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (imulR16R16Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal imulR16R16Effect_local, by lift_reads [imulR16R16Effect, imulFlags], by lift_closed, by lift_params,
    by lift_components [imulR16R16Effect_components]⟩

theorem imulR32R32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (imulR32R32Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal imulR32R32Effect_local, by lift_reads [imulR32R32Effect, imulFlags], by lift_closed, by lift_params,
    by lift_components [imulR32R32Effect_components]⟩

theorem imulR64R64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (imulR64R64Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal imulR64R64Effect_local, by lift_reads [imulR64R64Effect, imulFlags], by lift_closed, by lift_params,
    by lift_components [imulR64R64Effect_components]⟩

theorem imulR16M16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (imulR16M16Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal imulR16M16Effect_local, by lift_reads [imulR16M16Effect, imulFlags], by lift_closed, by lift_params,
    by lift_components [imulR16M16Effect_components]⟩

theorem imulR32M32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (imulR32M32Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal imulR32M32Effect_local, by lift_reads [imulR32M32Effect, imulFlags], by lift_closed, by lift_params,
    by lift_components [imulR32M32Effect_components]⟩

theorem imulR64M64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (imulR64M64Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal imulR64M64Effect_local, by lift_reads [imulR64M64Effect, imulFlags], by lift_closed, by lift_params,
    by lift_components [imulR64M64Effect_components]⟩

theorem imulR16R16Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (imulR16R16Imm8Effect p len dst src imm) ([.gpr src, .gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal imulR16R16Imm8Effect_local, by lift_reads [imulR16R16Imm8Effect, imulFlags], by lift_closed, by lift_params,
    by lift_components [imulR16R16Imm8Effect_components]⟩

theorem imulR32R32Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (imulR32R32Imm8Effect p len dst src imm) ([.gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal imulR32R32Imm8Effect_local, by lift_reads [imulR32R32Imm8Effect, imulFlags], by lift_closed, by lift_params,
    by lift_components [imulR32R32Imm8Effect_components]⟩

theorem imulR64R64Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (imulR64R64Imm8Effect p len dst src imm) ([.gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal imulR64R64Imm8Effect_local, by lift_reads [imulR64R64Imm8Effect, imulFlags], by lift_closed, by lift_params,
    by lift_components [imulR64R64Imm8Effect_components]⟩

theorem imulR16M16Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (imulR16M16Imm8Effect p len dst am imm) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal imulR16M16Imm8Effect_local, by lift_reads [imulR16M16Imm8Effect, imulFlags], by lift_closed, by lift_params,
    by lift_components [imulR16M16Imm8Effect_components]⟩

theorem imulR32M32Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (imulR32M32Imm8Effect p len dst am imm) (addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal imulR32M32Imm8Effect_local, by lift_reads [imulR32M32Imm8Effect, imulFlags], by lift_closed, by lift_params,
    by lift_components [imulR32M32Imm8Effect_components]⟩

theorem imulR64M64Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (imulR64M64Imm8Effect p len dst am imm) (addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal imulR64M64Imm8Effect_local, by lift_reads [imulR64M64Imm8Effect, imulFlags], by lift_closed, by lift_params,
    by lift_components [imulR64M64Imm8Effect_components]⟩

theorem imulR16R16Imm16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 16) :
    EffectFootprint (σ := σ) p (imulR16R16Imm16Effect p len dst src imm) ([.gpr src, .gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal imulR16R16Imm16Effect_local, by lift_reads [imulR16R16Imm16Effect, imulFlags], by lift_closed, by lift_params,
    by lift_components [imulR16R16Imm16Effect_components]⟩

theorem imulR32R32Imm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (imulR32R32Imm32Effect p len dst src imm) ([.gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal imulR32R32Imm32Effect_local, by lift_reads [imulR32R32Imm32Effect, imulFlags], by lift_closed, by lift_params,
    by lift_components [imulR32R32Imm32Effect_components]⟩

theorem imulR64R64Imm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (imulR64R64Imm32Effect p len dst src imm) ([.gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal imulR64R64Imm32Effect_local, by lift_reads [imulR64R64Imm32Effect, imulFlags], by lift_closed, by lift_params,
    by lift_components [imulR64R64Imm32Effect_components]⟩

theorem imulR16M16Imm16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 16) :
    EffectFootprint (σ := σ) p (imulR16M16Imm16Effect p len dst am imm) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal imulR16M16Imm16Effect_local, by lift_reads [imulR16M16Imm16Effect, imulFlags], by lift_closed, by lift_params,
    by lift_components [imulR16M16Imm16Effect_components]⟩

theorem imulR32M32Imm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (imulR32M32Imm32Effect p len dst am imm) (addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal imulR32M32Imm32Effect_local, by lift_reads [imulR32M32Imm32Effect, imulFlags], by lift_closed, by lift_params,
    by lift_components [imulR32M32Imm32Effect_components]⟩

theorem imulR64M64Imm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (imulR64M64Imm32Effect p len dst am imm) (addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal imulR64M64Imm32Effect_local, by lift_reads [imulR64M64Imm32Effect, imulFlags], by lift_closed, by lift_params,
    by lift_components [imulR64M64Imm32Effect_components]⟩

theorem imulR16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (imulR16Effect p len src) ([.gpr src, .gpr 0, .gpr 2]) []
      [.reg 0, .reg 2, .flags, .rip] :=
  ⟨.ofLocal imulR16Effect_local, by lift_reads [imulR16Effect, imulWideFlags], by lift_closed, by lift_params,
    by lift_components [imulR16Effect_components]⟩

theorem imulR32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (imulR32Effect p len src) ([.gpr src, .gpr 0]) []
      [.reg 0, .reg 2, .flags, .rip] :=
  ⟨.ofLocal imulR32Effect_local, by lift_reads [imulR32Effect, imulWideFlags], by lift_closed, by lift_params,
    by lift_components [imulR32Effect_components]⟩

theorem imulR64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (imulR64Effect p src) ([.gpr src, .gpr 0]) []
      [.reg 0, .reg 2, .flags, .rip] :=
  ⟨.ofLocal imulR64Effect_local, by lift_reads [imulR64Effect, imulWideFlags], by lift_closed, by lift_params,
    by lift_components [imulR64Effect_components]⟩

theorem imulR8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (imulR8Effect p len src) ([.gpr src, .gpr 0]) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal imulR8Effect_local, by lift_reads [imulR8Effect, imulWideFlags], by lift_closed, by lift_params,
    by lift_components [imulR8Effect_components]⟩

theorem imulR8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) :
    EffectFootprint (σ := σ) p (imulR8NoRexEffect p len src) ([.gpr (byteRegGpr src), .gpr 0]) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal imulR8NoRexEffect_local, by lift_reads [imulR8NoRexEffect, imulWideFlags], by lift_closed, by lift_params,
    by lift_components [imulR8NoRexEffect_components]⟩

theorem imulM16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (imulM16Effect p len am) (([.gpr 0, .gpr 2] : List Reg) ++ addrRegs am) []
      [.reg 0, .reg 2, .flags, .rip] :=
  ⟨.ofLocal imulM16Effect_local, by lift_reads [imulM16Effect, imulWideFlags], by lift_closed, by lift_params,
    by lift_components [imulM16Effect_components]⟩

theorem imulM32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (imulM32Effect p len am) (([.gpr 0] : List Reg) ++ addrRegs am) []
      [.reg 0, .reg 2, .flags, .rip] :=
  ⟨.ofLocal imulM32Effect_local, by lift_reads [imulM32Effect, imulWideFlags], by lift_closed, by lift_params,
    by lift_components [imulM32Effect_components]⟩

theorem imulM64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (imulM64Effect p len am) (([.gpr 0] : List Reg) ++ addrRegs am) []
      [.reg 0, .reg 2, .flags, .rip] :=
  ⟨.ofLocal imulM64Effect_local, by lift_reads [imulM64Effect, imulWideFlags], by lift_closed, by lift_params,
    by lift_components [imulM64Effect_components]⟩

theorem imulM8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (imulM8Effect p len am) (([.gpr 0] : List Reg) ++ addrRegs am) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal imulM8Effect_local, by lift_reads [imulM8Effect, imulWideFlags], by lift_closed, by lift_params,
    by lift_components [imulM8Effect_components]⟩

end X86Proofs.Lift
