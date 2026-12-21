import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.And.Generated.AccImm32.Triple
import X86Proofs.Instructions.And.Generated.AccImm8.Triple
import X86Proofs.Instructions.And.Generated.Imm32.Triple
import X86Proofs.Instructions.And.Generated.Imm8.Triple
import X86Proofs.Instructions.And.Generated.M8Imm8.Triple
import X86Proofs.Instructions.And.Generated.M8Imm8Lock.Triple
import X86Proofs.Instructions.And.Generated.M8R8.Triple
import X86Proofs.Instructions.And.Generated.M8R8Lock.Triple
import X86Proofs.Instructions.And.Generated.MImm32.Triple
import X86Proofs.Instructions.And.Generated.MImm32Lock.Triple
import X86Proofs.Instructions.And.Generated.MImm8.Triple
import X86Proofs.Instructions.And.Generated.MImm8Lock.Triple
import X86Proofs.Instructions.And.Generated.MR.Triple
import X86Proofs.Instructions.And.Generated.MRLock.Triple
import X86Proofs.Instructions.And.Generated.R8.Triple
import X86Proofs.Instructions.And.Generated.R8Imm8.Triple
import X86Proofs.Instructions.And.Generated.R8M8.Triple
import X86Proofs.Instructions.And.Generated.R8Rev.Triple
import X86Proofs.Instructions.And.Generated.RM.Triple
import X86Proofs.Instructions.And.Generated.RR.Triple
import X86Proofs.Instructions.And.Generated.Rev.Triple
import X86Proofs.Instructions.MovLoad.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem andR16R16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (andR16R16Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal andR16R16Effect_local, by lift_reads [andR16R16Effect], by lift_closed, by lift_params,
    by lift_components [andR16R16Effect_components]⟩

theorem andR32R32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (andR32R32Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal andR32R32Effect_local, by lift_reads [andR32R32Effect], by lift_closed, by lift_params,
    by lift_components [andR32R32Effect_components]⟩

theorem andR64R64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (andR64R64Effect p dst src) ([.gpr dst, .gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal andR64R64Effect_local, by lift_reads [andR64R64Effect], by lift_closed, by lift_params,
    by lift_components [andR64R64Effect_components]⟩

theorem andR8R8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (andR8R8Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal andR8R8Effect_local, by lift_reads [andR8R8Effect], by lift_closed, by lift_params,
    by lift_components [andR8R8Effect_components]⟩

theorem andR8R8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) :
    EffectFootprint (σ := σ) p (andR8R8NoRexEffect p len dst src) ([.gpr (byteRegGpr dst), .gpr (byteRegGpr src)]) []
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨.ofLocal andR8R8NoRexEffect_local, by lift_reads [andR8R8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [andR8R8NoRexEffect_components]⟩

theorem andR16Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (andR16Imm8Effect p len dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal andR16Imm8Effect_local, by lift_reads [andR16Imm8Effect], by lift_closed, by lift_params,
    by lift_components [andR16Imm8Effect_components]⟩

theorem andR32Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (andR32Imm8Effect p len dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal andR32Imm8Effect_local, by lift_reads [andR32Imm8Effect], by lift_closed, by lift_params,
    by lift_components [andR32Imm8Effect_components]⟩

theorem andR64Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (andR64Imm8Effect p dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal andR64Imm8Effect_local, by lift_reads [andR64Imm8Effect], by lift_closed, by lift_params,
    by lift_components [andR64Imm8Effect_components]⟩

theorem andR16Imm16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) :
    EffectFootprint (σ := σ) p (andR16Imm16Effect p len dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal andR16Imm16Effect_local, by lift_reads [andR16Imm16Effect], by lift_closed, by lift_params,
    by lift_components [andR16Imm16Effect_components]⟩

theorem andR32Imm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (andR32Imm32Effect p len dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal andR32Imm32Effect_local, by lift_reads [andR32Imm32Effect], by lift_closed, by lift_params,
    by lift_components [andR32Imm32Effect_components]⟩

theorem andR64Imm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (andR64Imm32Effect p dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal andR64Imm32Effect_local, by lift_reads [andR64Imm32Effect], by lift_closed, by lift_params,
    by lift_components [andR64Imm32Effect_components]⟩

theorem andR8Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (andR8Imm8Effect p len dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal andR8Imm8Effect_local, by lift_reads [andR8Imm8Effect], by lift_closed, by lift_params,
    by lift_components [andR8Imm8Effect_components]⟩

theorem andR8Imm8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (andR8Imm8NoRexEffect p len dst imm) ([.gpr (byteRegGpr dst)]) []
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨.ofLocal andR8Imm8NoRexEffect_local, by lift_reads [andR8Imm8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [andR8Imm8NoRexEffect_components]⟩

theorem andAlImm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (andAlImm8Effect p imm) ([.gpr 0]) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal andAlImm8Effect_local, by lift_reads [andAlImm8Effect], by lift_closed, by lift_params,
    by lift_components [andAlImm8Effect_components]⟩

theorem andAxImm16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) :
    EffectFootprint (σ := σ) p (andAxImm16Effect p imm) ([.gpr 0]) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal andAxImm16Effect_local, by lift_reads [andAxImm16Effect], by lift_closed, by lift_params,
    by lift_components [andAxImm16Effect_components]⟩

theorem andEaxImm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (andEaxImm32Effect p imm) ([.gpr 0]) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal andEaxImm32Effect_local, by lift_reads [andEaxImm32Effect], by lift_closed, by lift_params,
    by lift_components [andEaxImm32Effect_components]⟩

theorem andRaxImm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (andRaxImm32Effect p imm) ([.gpr 0]) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal andRaxImm32Effect_local, by lift_reads [andRaxImm32Effect], by lift_closed, by lift_params,
    by lift_components [andRaxImm32Effect_components]⟩

theorem andR16M16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (andR16M16Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal andR16M16Effect_local, by lift_reads [andR16M16Effect], by lift_closed, by lift_params,
    by lift_components [andR16M16Effect_components]⟩

theorem andR32M32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (andR32M32Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal andR32M32Effect_local, by lift_reads [andR32M32Effect], by lift_closed, by lift_params,
    by lift_components [andR32M32Effect_components]⟩

theorem andR64M64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (andR64M64Effect p dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal andR64M64Effect_local, by lift_reads [andR64M64Effect, movLoadLen], by lift_closed, by lift_params,
    by lift_components [andR64M64Effect_components]⟩

theorem andR8M8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (andR8M8Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal andR8M8Effect_local, by lift_reads [andR8M8Effect], by lift_closed, by lift_params,
    by lift_components [andR8M8Effect_components]⟩

theorem andR8M8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) :
    EffectFootprint (σ := σ) p (andR8M8NoRexEffect p len dst am) (([.gpr (byteRegGpr dst)] : List Reg) ++ addrRegs am) []
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨.ofLocal andR8M8NoRexEffect_local, by lift_reads [andR8M8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [andR8M8NoRexEffect_components]⟩

theorem andMREffect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (andMREffect p len 16 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal andMREffect_local16, by lift_reads [andMREffect], by lift_closed, by lift_params,
    by lift_components [andMREffect_components]⟩

theorem andMREffect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (andMREffect p len 32 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal andMREffect_local32, by lift_reads [andMREffect], by lift_closed, by lift_params,
    by lift_components [andMREffect_components]⟩

theorem andMREffect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (andMREffect p len 64 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal andMREffect_local64, by lift_reads [andMREffect], by lift_closed, by lift_params,
    by lift_components [andMREffect_components]⟩

theorem andMREffect8_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (andMREffect p len 8 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal andMREffect_local8, by lift_reads [andMREffect], by lift_closed, by lift_params,
    by lift_components [andMREffect_components]⟩

theorem andM8R8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) :
    EffectFootprint (σ := σ) p (andM8R8NoRexEffect p len src am) (([.gpr (byteRegGpr src)] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal andM8R8NoRexEffect_local, by lift_reads [andM8R8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [andM8R8NoRexEffect_components]⟩

theorem andM8Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (andM8Imm8Effect p len am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal andM8Imm8Effect_local, by lift_reads [andM8Imm8Effect], by lift_closed, by lift_params,
    by lift_components [andM8Imm8Effect_components]⟩

theorem andMImm8Effect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (andMImm8Effect p len 16 am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal andMImm8Effect_local16, by lift_reads [andMImm8Effect], by lift_closed, by lift_params,
    by lift_components [andMImm8Effect_components]⟩

theorem andMImm8Effect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (andMImm8Effect p len 32 am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal andMImm8Effect_local32, by lift_reads [andMImm8Effect], by lift_closed, by lift_params,
    by lift_components [andMImm8Effect_components]⟩

theorem andMImm8Effect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (andMImm8Effect p len 64 am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal andMImm8Effect_local64, by lift_reads [andMImm8Effect], by lift_closed, by lift_params,
    by lift_components [andMImm8Effect_components]⟩

theorem andM16Imm16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) :
    EffectFootprint (σ := σ) p (andM16Imm16Effect p len am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal andM16Imm16Effect_local, by lift_reads [andM16Imm16Effect], by lift_closed, by lift_params,
    by lift_components [andM16Imm16Effect_components]⟩

theorem andMImm32Effect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (andMImm32Effect p len 32 am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal andMImm32Effect_local32, by lift_reads [andMImm32Effect], by lift_closed, by lift_params,
    by lift_components [andMImm32Effect_components]⟩

theorem andMImm32Effect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (andMImm32Effect p len 64 am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal andMImm32Effect_local64, by lift_reads [andMImm32Effect], by lift_closed, by lift_params,
    by lift_components [andMImm32Effect_components]⟩

end X86Proofs.Lift
