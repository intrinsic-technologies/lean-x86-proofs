import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple
import X86Proofs.Instructions.Mov.Generated.MImm32C7.Triple
import X86Proofs.Instructions.Mov.Generated.MR.Triple
import X86Proofs.Instructions.Mov.Generated.R16Imm16.Triple
import X86Proofs.Instructions.Mov.Generated.R8.Triple
import X86Proofs.Instructions.Mov.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Mov.Generated.R8Imm8C6.Triple
import X86Proofs.Instructions.Mov.Generated.R8M8.Triple
import X86Proofs.Instructions.Mov.Generated.R8Rev.Triple
import X86Proofs.Instructions.Mov.Generated.RImmC7.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Generated.RR16.Triple
import X86Proofs.Instructions.Mov.Generated.RRRev.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Program.ReadWrite.Store

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem movR16R16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movR16R16Effect p len dst src) ([.gpr src, .gpr dst]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movR16R16Effect_local, by lift_reads [movR16R16Effect], by lift_closed, by lift_params,
    by lift_components [movR16R16Effect_components]⟩

theorem movR32R32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movR32R32Effect p len dst src) ([.gpr src]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movR32R32Effect_local, by lift_reads [movR32R32Effect], by lift_closed, by lift_params,
    by lift_components [movR32R32Effect_components]⟩

theorem movR64R64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movR64R64Effect p dst src) ([.gpr src]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movR64R64Effect_local, by lift_reads [movR64R64Effect], by lift_closed, by lift_params,
    by lift_components [movR64R64Effect_components]⟩

theorem movR8R8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movR8R8Effect p len dst src) ([.gpr src, .gpr dst]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movR8R8Effect_local, by lift_reads [movR8R8Effect], by lift_closed, by lift_params,
    by lift_components [movR8R8Effect_components]⟩

theorem movR8R8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) :
    EffectFootprint (σ := σ) p (movR8R8NoRexEffect p len dst src) ([.gpr (byteRegGpr src), .gpr (byteRegGpr dst)]) []
      [.reg (byteRegGpr dst), .rip] :=
  ⟨.ofLocal movR8R8NoRexEffect_local, by lift_reads [movR8R8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [movR8R8NoRexEffect_components]⟩

theorem movR8Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (movR8Imm8Effect p len dst imm) ([.gpr dst]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movR8Imm8Effect_local, by lift_reads [movR8Imm8Effect], by lift_closed, by lift_params,
    by lift_components [movR8Imm8Effect_components]⟩

theorem movR8Imm8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (movR8Imm8NoRexEffect p len dst imm) ([.gpr (byteRegGpr dst)]) []
      [.reg (byteRegGpr dst), .rip] :=
  ⟨.ofLocal movR8Imm8NoRexEffect_local, by lift_reads [movR8Imm8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [movR8Imm8NoRexEffect_components]⟩

theorem movR16Imm16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) :
    EffectFootprint (σ := σ) p (movR16Imm16Effect p len dst imm) ([.gpr dst]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movR16Imm16Effect_local, by lift_reads [movR16Imm16Effect], by lift_closed, by lift_params,
    by lift_components [movR16Imm16Effect_components]⟩

theorem movR32Imm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (movR32Imm32Effect p len dst imm) ([]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movR32Imm32Effect_local, by lift_reads [movR32Imm32Effect], by lift_closed, by lift_params,
    by lift_components [movR32Imm32Effect_components]⟩

theorem movR64Imm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (movR64Imm32Effect p dst imm) ([]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movR64Imm32Effect_local, by lift_reads [movR64Imm32Effect], by lift_closed, by lift_params,
    by lift_components [movR64Imm32Effect_components]⟩

theorem movR64Imm64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 64) :
    EffectFootprint (σ := σ) p (movR64Imm64Effect p dst imm) ([]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movR64Imm64Effect_local, by lift_reads [movR64Imm64Effect], by lift_closed, by lift_params,
    by lift_components [movR64Imm64Effect_components]⟩

theorem movR16M16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movR16M16Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movR16M16Effect_local, by lift_reads [movR16M16Effect], by lift_closed, by lift_params,
    by lift_components [movR16M16Effect_components]⟩

theorem movR32M32LowEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movR32M32LowEffect p dst am) (addrRegs am) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movR32M32LowEffect_local, by lift_reads [movR32M32LowEffect], by lift_closed, by lift_params,
    by lift_components [movR32M32LowEffect_components]⟩

theorem movR8M8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movR8M8Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movR8M8Effect_local, by lift_reads [movR8M8Effect], by lift_closed, by lift_params,
    by lift_components [movR8M8Effect_components]⟩

theorem movR8M8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movR8M8NoRexEffect p len dst am) (([.gpr (byteRegGpr dst)] : List Reg) ++ addrRegs am) []
      [.reg (byteRegGpr dst), .rip] :=
  ⟨.ofLocal movR8M8NoRexEffect_local, by lift_reads [movR8M8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [movR8M8NoRexEffect_components]⟩

theorem movM16R16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movM16R16Effect p len src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.rip] :=
  ⟨.ofLocal movM16R16Effect_local, by lift_reads [movM16R16Effect, storeEffect], by lift_closed, by lift_params,
    by lift_components [movM16R16Effect, storeEffect_components]⟩

theorem movM32R32LowEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movM32R32LowEffect p src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.rip] :=
  ⟨.ofLocal movM32R32LowEffect_local, by lift_reads [movM32R32LowEffect, storeEffect], by lift_closed, by lift_params,
    by lift_components [movM32R32LowEffect, storeEffect_components]⟩

theorem movM8R8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movM8R8Effect p len src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.rip] :=
  ⟨.ofLocal movM8R8Effect_local, by lift_reads [movM8R8Effect, storeEffect], by lift_closed, by lift_params,
    by lift_components [movM8R8Effect, storeEffect_components]⟩

theorem movM8R8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movM8R8NoRexEffect p len src am) (([.gpr (byteRegGpr src)] : List Reg) ++ addrRegs am) []
      [.rip] :=
  ⟨.ofLocal movM8R8NoRexEffect_local, by lift_reads [movM8R8NoRexEffect, storeEffect], by lift_closed, by lift_params,
    by lift_components [movM8R8NoRexEffect, storeEffect_components]⟩

theorem movM32Imm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (movM32Imm32Effect p len am imm) (addrRegs am) []
      [.rip] :=
  ⟨.ofLocal movM32Imm32Effect_local, by lift_reads [movM32Imm32Effect, storeEffect], by lift_closed, by lift_params,
    by lift_components [movM32Imm32Effect, storeEffect_components]⟩

end X86Proofs.Lift
