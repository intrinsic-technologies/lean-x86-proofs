import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Sub.Generated.AccImm32.Triple
import X86Proofs.Instructions.Sub.Generated.AccImm8.Triple
import X86Proofs.Instructions.Sub.Generated.Imm32.Triple
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple
import X86Proofs.Instructions.Sub.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Sub.Generated.M8Imm8Lock.Triple
import X86Proofs.Instructions.Sub.Generated.M8R8.Triple
import X86Proofs.Instructions.Sub.Generated.M8R8Lock.Triple
import X86Proofs.Instructions.Sub.Generated.MImm32.Triple
import X86Proofs.Instructions.Sub.Generated.MImm32Lock.Triple
import X86Proofs.Instructions.Sub.Generated.MImm8.Triple
import X86Proofs.Instructions.Sub.Generated.MImm8Lock.Triple
import X86Proofs.Instructions.Sub.Generated.MR.Triple
import X86Proofs.Instructions.Sub.Generated.MRLock.Triple
import X86Proofs.Instructions.Sub.Generated.R8.Triple
import X86Proofs.Instructions.Sub.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Sub.Generated.R8M8.Triple
import X86Proofs.Instructions.Sub.Generated.R8Rev.Triple
import X86Proofs.Instructions.Sub.Generated.RM.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import X86Proofs.Instructions.Sub.Generated.Rev.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem subR16R16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (subR16R16Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal subR16R16Effect_local, by lift_reads [subR16R16Effect], by lift_closed, by lift_params,
    by lift_components [subR16R16Effect_components]⟩

theorem subR32R32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (subR32R32Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal subR32R32Effect_local, by lift_reads [subR32R32Effect], by lift_closed, by lift_params,
    by lift_components [subR32R32Effect_components]⟩

theorem subR64R64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (subR64R64Effect p dst src) ([.gpr dst, .gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal subR64R64Effect_local, by lift_reads [subR64R64Effect], by lift_closed, by lift_params,
    by lift_components [subR64R64Effect_components]⟩

theorem subR8R8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (subR8R8Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal subR8R8Effect_local, by lift_reads [subR8R8Effect], by lift_closed, by lift_params,
    by lift_components [subR8R8Effect_components]⟩

theorem subR8R8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) :
    EffectFootprint (σ := σ) p (subR8R8NoRexEffect p len dst src) ([.gpr (byteRegGpr dst), .gpr (byteRegGpr src)]) []
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨.ofLocal subR8R8NoRexEffect_local, by lift_reads [subR8R8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [subR8R8NoRexEffect_components]⟩

theorem subR16Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (subR16Imm8Effect p len dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal subR16Imm8Effect_local, by lift_reads [subR16Imm8Effect], by lift_closed, by lift_params,
    by lift_components [subR16Imm8Effect_components]⟩

theorem subR32Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (subR32Imm8Effect p len dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal subR32Imm8Effect_local, by lift_reads [subR32Imm8Effect], by lift_closed, by lift_params,
    by lift_components [subR32Imm8Effect_components]⟩

theorem subR64Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (subR64Imm8Effect p dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal subR64Imm8Effect_local, by lift_reads [subR64Imm8Effect], by lift_closed, by lift_params,
    by lift_components [subR64Imm8Effect_components]⟩

theorem subR16Imm16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) :
    EffectFootprint (σ := σ) p (subR16Imm16Effect p len dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal subR16Imm16Effect_local, by lift_reads [subR16Imm16Effect], by lift_closed, by lift_params,
    by lift_components [subR16Imm16Effect_components]⟩

theorem subR32Imm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (subR32Imm32Effect p len dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal subR32Imm32Effect_local, by lift_reads [subR32Imm32Effect], by lift_closed, by lift_params,
    by lift_components [subR32Imm32Effect_components]⟩

theorem subR64Imm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (subR64Imm32Effect p dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal subR64Imm32Effect_local, by lift_reads [subR64Imm32Effect], by lift_closed, by lift_params,
    by lift_components [subR64Imm32Effect_components]⟩

theorem subR8Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (subR8Imm8Effect p len dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal subR8Imm8Effect_local, by lift_reads [subR8Imm8Effect], by lift_closed, by lift_params,
    by lift_components [subR8Imm8Effect_components]⟩

theorem subR8Imm8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (subR8Imm8NoRexEffect p len dst imm) ([.gpr (byteRegGpr dst)]) []
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨.ofLocal subR8Imm8NoRexEffect_local, by lift_reads [subR8Imm8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [subR8Imm8NoRexEffect_components]⟩

theorem subAlImm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (subAlImm8Effect p imm) ([.gpr 0]) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal subAlImm8Effect_local, by lift_reads [subAlImm8Effect], by lift_closed, by lift_params,
    by lift_components [subAlImm8Effect_components]⟩

theorem subAxImm16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) :
    EffectFootprint (σ := σ) p (subAxImm16Effect p imm) ([.gpr 0]) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal subAxImm16Effect_local, by lift_reads [subAxImm16Effect], by lift_closed, by lift_params,
    by lift_components [subAxImm16Effect_components]⟩

theorem subEaxImm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (subEaxImm32Effect p imm) ([.gpr 0]) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal subEaxImm32Effect_local, by lift_reads [subEaxImm32Effect], by lift_closed, by lift_params,
    by lift_components [subEaxImm32Effect_components]⟩

theorem subRaxImm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (subRaxImm32Effect p imm) ([.gpr 0]) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal subRaxImm32Effect_local, by lift_reads [subRaxImm32Effect], by lift_closed, by lift_params,
    by lift_components [subRaxImm32Effect_components]⟩

theorem subR16M16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (subR16M16Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal subR16M16Effect_local, by lift_reads [subR16M16Effect], by lift_closed, by lift_params,
    by lift_components [subR16M16Effect_components]⟩

theorem subR32M32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (subR32M32Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal subR32M32Effect_local, by lift_reads [subR32M32Effect], by lift_closed, by lift_params,
    by lift_components [subR32M32Effect_components]⟩

theorem subR64M64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (subR64M64Effect p dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal subR64M64Effect_local, by lift_reads [subR64M64Effect, movLoadLen], by lift_closed, by lift_params,
    by lift_components [subR64M64Effect_components]⟩

theorem subR8M8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (subR8M8Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal subR8M8Effect_local, by lift_reads [subR8M8Effect], by lift_closed, by lift_params,
    by lift_components [subR8M8Effect_components]⟩

theorem subR8M8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) :
    EffectFootprint (σ := σ) p (subR8M8NoRexEffect p len dst am) (([.gpr (byteRegGpr dst)] : List Reg) ++ addrRegs am) []
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨.ofLocal subR8M8NoRexEffect_local, by lift_reads [subR8M8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [subR8M8NoRexEffect_components]⟩

theorem subMREffect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (subMREffect p len 16 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal subMREffect_local16, by lift_reads [subMREffect], by lift_closed, by lift_params,
    by lift_components [subMREffect_components]⟩

theorem subMREffect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (subMREffect p len 32 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal subMREffect_local32, by lift_reads [subMREffect], by lift_closed, by lift_params,
    by lift_components [subMREffect_components]⟩

theorem subMREffect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (subMREffect p len 64 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal subMREffect_local64, by lift_reads [subMREffect], by lift_closed, by lift_params,
    by lift_components [subMREffect_components]⟩

theorem subMREffect8_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (subMREffect p len 8 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal subMREffect_local8, by lift_reads [subMREffect], by lift_closed, by lift_params,
    by lift_components [subMREffect_components]⟩

theorem subM8R8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) :
    EffectFootprint (σ := σ) p (subM8R8NoRexEffect p len src am) (([.gpr (byteRegGpr src)] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal subM8R8NoRexEffect_local, by lift_reads [subM8R8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [subM8R8NoRexEffect_components]⟩

theorem subM8Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (subM8Imm8Effect p len am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal subM8Imm8Effect_local, by lift_reads [subM8Imm8Effect], by lift_closed, by lift_params,
    by lift_components [subM8Imm8Effect_components]⟩

theorem subMImm8Effect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (subMImm8Effect p len 16 am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal subMImm8Effect_local16, by lift_reads [subMImm8Effect], by lift_closed, by lift_params,
    by lift_components [subMImm8Effect_components]⟩

theorem subMImm8Effect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (subMImm8Effect p len 32 am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal subMImm8Effect_local32, by lift_reads [subMImm8Effect], by lift_closed, by lift_params,
    by lift_components [subMImm8Effect_components]⟩

theorem subMImm8Effect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (subMImm8Effect p len 64 am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal subMImm8Effect_local64, by lift_reads [subMImm8Effect], by lift_closed, by lift_params,
    by lift_components [subMImm8Effect_components]⟩

theorem subM16Imm16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) :
    EffectFootprint (σ := σ) p (subM16Imm16Effect p len am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal subM16Imm16Effect_local, by lift_reads [subM16Imm16Effect], by lift_closed, by lift_params,
    by lift_components [subM16Imm16Effect_components]⟩

theorem subMImm32Effect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (subMImm32Effect p len 32 am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal subMImm32Effect_local32, by lift_reads [subMImm32Effect], by lift_closed, by lift_params,
    by lift_components [subMImm32Effect_components]⟩

theorem subMImm32Effect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (subMImm32Effect p len 64 am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal subMImm32Effect_local64, by lift_reads [subMImm32Effect], by lift_closed, by lift_params,
    by lift_components [subMImm32Effect_components]⟩

end X86Proofs.Lift
