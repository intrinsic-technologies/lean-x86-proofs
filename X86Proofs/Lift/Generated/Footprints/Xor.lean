import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Xor.Generated.AccImm32.Triple
import X86Proofs.Instructions.Xor.Generated.AccImm8.Triple
import X86Proofs.Instructions.Xor.Generated.Imm32.Triple
import X86Proofs.Instructions.Xor.Generated.Imm8.Triple
import X86Proofs.Instructions.Xor.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Xor.Generated.M8Imm8Lock.Triple
import X86Proofs.Instructions.Xor.Generated.M8R8.Triple
import X86Proofs.Instructions.Xor.Generated.M8R8Lock.Triple
import X86Proofs.Instructions.Xor.Generated.MImm32.Triple
import X86Proofs.Instructions.Xor.Generated.MImm32Lock.Triple
import X86Proofs.Instructions.Xor.Generated.MImm8.Triple
import X86Proofs.Instructions.Xor.Generated.MImm8Lock.Triple
import X86Proofs.Instructions.Xor.Generated.MR.Triple
import X86Proofs.Instructions.Xor.Generated.MRLock.Triple
import X86Proofs.Instructions.Xor.Generated.R8.Triple
import X86Proofs.Instructions.Xor.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Xor.Generated.R8M8.Triple
import X86Proofs.Instructions.Xor.Generated.R8Rev.Triple
import X86Proofs.Instructions.Xor.Generated.RM.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple
import X86Proofs.Instructions.Xor.Generated.Rev.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem xorR16R16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (xorR16R16Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal xorR16R16Effect_local, by lift_reads [xorR16R16Effect], by lift_closed, by lift_params,
    by lift_components [xorR16R16Effect_components]⟩

theorem xorR32R32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (xorR32R32Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal xorR32R32Effect_local, by lift_reads [xorR32R32Effect], by lift_closed, by lift_params,
    by lift_components [xorR32R32Effect_components]⟩

/-- `xorR32R32Effect` with its destination its source (`xor eax, eax`, `x ^^^ x = 0`) reads nothing. -/
theorem xorR32R32Effect_self_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (xorR32R32Effect p len dst dst) [] []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal xorR32R32Effect_local, by lift_reads [xorR32R32Effect, BitVec.xor_self],
    by lift_closed, by lift_params, by lift_components [xorR32R32Effect_components]⟩

theorem xorR64R64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (xorR64R64Effect p dst src) ([.gpr dst, .gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal xorR64R64Effect_local, by lift_reads [xorR64R64Effect], by lift_closed, by lift_params,
    by lift_components [xorR64R64Effect_components]⟩

/-- `xorR64R64Effect` with its destination its source (`xor eax, eax`, `x ^^^ x = 0`) reads nothing. -/
theorem xorR64R64Effect_self_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (xorR64R64Effect p dst dst) [] []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal xorR64R64Effect_local, by lift_reads [xorR64R64Effect, BitVec.xor_self],
    by lift_closed, by lift_params, by lift_components [xorR64R64Effect_components]⟩

theorem xorR8R8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (xorR8R8Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal xorR8R8Effect_local, by lift_reads [xorR8R8Effect], by lift_closed, by lift_params,
    by lift_components [xorR8R8Effect_components]⟩

theorem xorR8R8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) :
    EffectFootprint (σ := σ) p (xorR8R8NoRexEffect p len dst src) ([.gpr (byteRegGpr dst), .gpr (byteRegGpr src)]) []
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨.ofLocal xorR8R8NoRexEffect_local, by lift_reads [xorR8R8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [xorR8R8NoRexEffect_components]⟩

theorem xorR16Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (xorR16Imm8Effect p len dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal xorR16Imm8Effect_local, by lift_reads [xorR16Imm8Effect], by lift_closed, by lift_params,
    by lift_components [xorR16Imm8Effect_components]⟩

theorem xorR32Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (xorR32Imm8Effect p len dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal xorR32Imm8Effect_local, by lift_reads [xorR32Imm8Effect], by lift_closed, by lift_params,
    by lift_components [xorR32Imm8Effect_components]⟩

theorem xorR64Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (xorR64Imm8Effect p dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal xorR64Imm8Effect_local, by lift_reads [xorR64Imm8Effect], by lift_closed, by lift_params,
    by lift_components [xorR64Imm8Effect_components]⟩

theorem xorR16Imm16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) :
    EffectFootprint (σ := σ) p (xorR16Imm16Effect p len dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal xorR16Imm16Effect_local, by lift_reads [xorR16Imm16Effect], by lift_closed, by lift_params,
    by lift_components [xorR16Imm16Effect_components]⟩

theorem xorR32Imm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (xorR32Imm32Effect p len dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal xorR32Imm32Effect_local, by lift_reads [xorR32Imm32Effect], by lift_closed, by lift_params,
    by lift_components [xorR32Imm32Effect_components]⟩

theorem xorR64Imm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (xorR64Imm32Effect p dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal xorR64Imm32Effect_local, by lift_reads [xorR64Imm32Effect], by lift_closed, by lift_params,
    by lift_components [xorR64Imm32Effect_components]⟩

theorem xorR8Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (xorR8Imm8Effect p len dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal xorR8Imm8Effect_local, by lift_reads [xorR8Imm8Effect], by lift_closed, by lift_params,
    by lift_components [xorR8Imm8Effect_components]⟩

theorem xorR8Imm8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (xorR8Imm8NoRexEffect p len dst imm) ([.gpr (byteRegGpr dst)]) []
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨.ofLocal xorR8Imm8NoRexEffect_local, by lift_reads [xorR8Imm8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [xorR8Imm8NoRexEffect_components]⟩

theorem xorAlImm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (xorAlImm8Effect p imm) ([.gpr 0]) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal xorAlImm8Effect_local, by lift_reads [xorAlImm8Effect], by lift_closed, by lift_params,
    by lift_components [xorAlImm8Effect_components]⟩

theorem xorAxImm16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) :
    EffectFootprint (σ := σ) p (xorAxImm16Effect p imm) ([.gpr 0]) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal xorAxImm16Effect_local, by lift_reads [xorAxImm16Effect], by lift_closed, by lift_params,
    by lift_components [xorAxImm16Effect_components]⟩

theorem xorEaxImm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (xorEaxImm32Effect p imm) ([.gpr 0]) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal xorEaxImm32Effect_local, by lift_reads [xorEaxImm32Effect], by lift_closed, by lift_params,
    by lift_components [xorEaxImm32Effect_components]⟩

theorem xorRaxImm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (xorRaxImm32Effect p imm) ([.gpr 0]) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal xorRaxImm32Effect_local, by lift_reads [xorRaxImm32Effect], by lift_closed, by lift_params,
    by lift_components [xorRaxImm32Effect_components]⟩

theorem xorR16M16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (xorR16M16Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal xorR16M16Effect_local, by lift_reads [xorR16M16Effect], by lift_closed, by lift_params,
    by lift_components [xorR16M16Effect_components]⟩

theorem xorR32M32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (xorR32M32Effect p dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal xorR32M32Effect_local, by lift_reads [xorR32M32Effect, movLoadLen], by lift_closed, by lift_params,
    by lift_components [xorR32M32Effect_components]⟩

theorem xorR32M32LowEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (xorR32M32LowEffect p dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal xorR32M32LowEffect_local, by lift_reads [xorR32M32LowEffect], by lift_closed, by lift_params,
    by lift_components [xorR32M32LowEffect_components]⟩

theorem xorR64M64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (xorR64M64Effect p dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal xorR64M64Effect_local, by lift_reads [xorR64M64Effect, movLoadLen], by lift_closed, by lift_params,
    by lift_components [xorR64M64Effect_components]⟩

theorem xorR8M8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (xorR8M8Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal xorR8M8Effect_local, by lift_reads [xorR8M8Effect], by lift_closed, by lift_params,
    by lift_components [xorR8M8Effect_components]⟩

theorem xorR8M8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) :
    EffectFootprint (σ := σ) p (xorR8M8NoRexEffect p len dst am) (([.gpr (byteRegGpr dst)] : List Reg) ++ addrRegs am) []
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨.ofLocal xorR8M8NoRexEffect_local, by lift_reads [xorR8M8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [xorR8M8NoRexEffect_components]⟩

theorem xorMREffect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (xorMREffect p len 16 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal xorMREffect_local16, by lift_reads [xorMREffect], by lift_closed, by lift_params,
    by lift_components [xorMREffect_components]⟩

theorem xorMREffect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (xorMREffect p len 32 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal xorMREffect_local32, by lift_reads [xorMREffect], by lift_closed, by lift_params,
    by lift_components [xorMREffect_components]⟩

theorem xorMREffect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (xorMREffect p len 64 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal xorMREffect_local64, by lift_reads [xorMREffect], by lift_closed, by lift_params,
    by lift_components [xorMREffect_components]⟩

theorem xorMREffect8_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (xorMREffect p len 8 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal xorMREffect_local8, by lift_reads [xorMREffect], by lift_closed, by lift_params,
    by lift_components [xorMREffect_components]⟩

theorem xorM8R8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) :
    EffectFootprint (σ := σ) p (xorM8R8NoRexEffect p len src am) (([.gpr (byteRegGpr src)] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal xorM8R8NoRexEffect_local, by lift_reads [xorM8R8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [xorM8R8NoRexEffect_components]⟩

theorem xorM8Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (xorM8Imm8Effect p len am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal xorM8Imm8Effect_local, by lift_reads [xorM8Imm8Effect], by lift_closed, by lift_params,
    by lift_components [xorM8Imm8Effect_components]⟩

theorem xorMImm8Effect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (xorMImm8Effect p len 16 am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal xorMImm8Effect_local16, by lift_reads [xorMImm8Effect], by lift_closed, by lift_params,
    by lift_components [xorMImm8Effect_components]⟩

theorem xorMImm8Effect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (xorMImm8Effect p len 32 am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal xorMImm8Effect_local32, by lift_reads [xorMImm8Effect], by lift_closed, by lift_params,
    by lift_components [xorMImm8Effect_components]⟩

theorem xorMImm8Effect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (xorMImm8Effect p len 64 am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal xorMImm8Effect_local64, by lift_reads [xorMImm8Effect], by lift_closed, by lift_params,
    by lift_components [xorMImm8Effect_components]⟩

theorem xorM16Imm16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) :
    EffectFootprint (σ := σ) p (xorM16Imm16Effect p len am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal xorM16Imm16Effect_local, by lift_reads [xorM16Imm16Effect], by lift_closed, by lift_params,
    by lift_components [xorM16Imm16Effect_components]⟩

theorem xorMImm32Effect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (xorMImm32Effect p len 32 am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal xorMImm32Effect_local32, by lift_reads [xorMImm32Effect], by lift_closed, by lift_params,
    by lift_components [xorMImm32Effect_components]⟩

theorem xorMImm32Effect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (xorMImm32Effect p len 64 am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal xorMImm32Effect_local64, by lift_reads [xorMImm32Effect], by lift_closed, by lift_params,
    by lift_components [xorMImm32Effect_components]⟩

end X86Proofs.Lift
