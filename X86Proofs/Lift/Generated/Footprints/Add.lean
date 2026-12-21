import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Add.Generated.AccImm32.Triple
import X86Proofs.Instructions.Add.Generated.AccImm8.Triple
import X86Proofs.Instructions.Add.Generated.Imm32.Triple
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Add.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Add.Generated.M8Imm8Lock.Triple
import X86Proofs.Instructions.Add.Generated.M8R8.Triple
import X86Proofs.Instructions.Add.Generated.M8R8Lock.Triple
import X86Proofs.Instructions.Add.Generated.MImm32.Triple
import X86Proofs.Instructions.Add.Generated.MImm32Lock.Triple
import X86Proofs.Instructions.Add.Generated.MImm8.Triple
import X86Proofs.Instructions.Add.Generated.MImm8Lock.Triple
import X86Proofs.Instructions.Add.Generated.MR.Triple
import X86Proofs.Instructions.Add.Generated.MRLock.Triple
import X86Proofs.Instructions.Add.Generated.R8.Triple
import X86Proofs.Instructions.Add.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Add.Generated.R8M8.Triple
import X86Proofs.Instructions.Add.Generated.R8Rev.Triple
import X86Proofs.Instructions.Add.Generated.RM.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.Add.Generated.Rev.Triple
import X86Proofs.Instructions.MovLoad.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem addR16R16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (addR16R16Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal addR16R16Effect_local, by lift_reads [addR16R16Effect], by lift_closed, by lift_params,
    by lift_components [addR16R16Effect_components]⟩

theorem addR32R32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (addR32R32Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal addR32R32Effect_local, by lift_reads [addR32R32Effect], by lift_closed, by lift_params,
    by lift_components [addR32R32Effect_components]⟩

theorem addR64R64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (addR64R64Effect p dst src) ([.gpr dst, .gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal addR64R64Effect_local, by lift_reads [addR64R64Effect], by lift_closed, by lift_params,
    by lift_components [addR64R64Effect_components]⟩

theorem addR8R8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (addR8R8Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal addR8R8Effect_local, by lift_reads [addR8R8Effect], by lift_closed, by lift_params,
    by lift_components [addR8R8Effect_components]⟩

theorem addR8R8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) :
    EffectFootprint (σ := σ) p (addR8R8NoRexEffect p len dst src) ([.gpr (byteRegGpr dst), .gpr (byteRegGpr src)]) []
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨.ofLocal addR8R8NoRexEffect_local, by lift_reads [addR8R8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [addR8R8NoRexEffect_components]⟩

theorem addR16Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (addR16Imm8Effect p len dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal addR16Imm8Effect_local, by lift_reads [addR16Imm8Effect], by lift_closed, by lift_params,
    by lift_components [addR16Imm8Effect_components]⟩

theorem addR32Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (addR32Imm8Effect p len dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal addR32Imm8Effect_local, by lift_reads [addR32Imm8Effect], by lift_closed, by lift_params,
    by lift_components [addR32Imm8Effect_components]⟩

theorem addR64Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (addR64Imm8Effect p dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal addR64Imm8Effect_local, by lift_reads [addR64Imm8Effect], by lift_closed, by lift_params,
    by lift_components [addR64Imm8Effect_components]⟩

theorem addR16Imm16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) :
    EffectFootprint (σ := σ) p (addR16Imm16Effect p len dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal addR16Imm16Effect_local, by lift_reads [addR16Imm16Effect], by lift_closed, by lift_params,
    by lift_components [addR16Imm16Effect_components]⟩

theorem addR32Imm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (addR32Imm32Effect p len dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal addR32Imm32Effect_local, by lift_reads [addR32Imm32Effect], by lift_closed, by lift_params,
    by lift_components [addR32Imm32Effect_components]⟩

theorem addR64Imm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (addR64Imm32Effect p dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal addR64Imm32Effect_local, by lift_reads [addR64Imm32Effect], by lift_closed, by lift_params,
    by lift_components [addR64Imm32Effect_components]⟩

theorem addR8Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (addR8Imm8Effect p len dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal addR8Imm8Effect_local, by lift_reads [addR8Imm8Effect], by lift_closed, by lift_params,
    by lift_components [addR8Imm8Effect_components]⟩

theorem addR8Imm8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (addR8Imm8NoRexEffect p len dst imm) ([.gpr (byteRegGpr dst)]) []
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨.ofLocal addR8Imm8NoRexEffect_local, by lift_reads [addR8Imm8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [addR8Imm8NoRexEffect_components]⟩

theorem addAlImm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (addAlImm8Effect p imm) ([.gpr 0]) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal addAlImm8Effect_local, by lift_reads [addAlImm8Effect], by lift_closed, by lift_params,
    by lift_components [addAlImm8Effect_components]⟩

theorem addAxImm16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) :
    EffectFootprint (σ := σ) p (addAxImm16Effect p imm) ([.gpr 0]) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal addAxImm16Effect_local, by lift_reads [addAxImm16Effect], by lift_closed, by lift_params,
    by lift_components [addAxImm16Effect_components]⟩

theorem addEaxImm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (addEaxImm32Effect p imm) ([.gpr 0]) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal addEaxImm32Effect_local, by lift_reads [addEaxImm32Effect], by lift_closed, by lift_params,
    by lift_components [addEaxImm32Effect_components]⟩

theorem addRaxImm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (addRaxImm32Effect p imm) ([.gpr 0]) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal addRaxImm32Effect_local, by lift_reads [addRaxImm32Effect], by lift_closed, by lift_params,
    by lift_components [addRaxImm32Effect_components]⟩

theorem addR16M16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (addR16M16Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal addR16M16Effect_local, by lift_reads [addR16M16Effect], by lift_closed, by lift_params,
    by lift_components [addR16M16Effect_components]⟩

theorem addR32M32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (addR32M32Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal addR32M32Effect_local, by lift_reads [addR32M32Effect], by lift_closed, by lift_params,
    by lift_components [addR32M32Effect_components]⟩

theorem addR64M64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (addR64M64Effect p dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal addR64M64Effect_local, by lift_reads [addR64M64Effect, movLoadLen], by lift_closed, by lift_params,
    by lift_components [addR64M64Effect_components]⟩

theorem addR8M8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (addR8M8Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal addR8M8Effect_local, by lift_reads [addR8M8Effect], by lift_closed, by lift_params,
    by lift_components [addR8M8Effect_components]⟩

theorem addR8M8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) :
    EffectFootprint (σ := σ) p (addR8M8NoRexEffect p len dst am) (([.gpr (byteRegGpr dst)] : List Reg) ++ addrRegs am) []
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨.ofLocal addR8M8NoRexEffect_local, by lift_reads [addR8M8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [addR8M8NoRexEffect_components]⟩

theorem addMREffect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (addMREffect p len 16 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal addMREffect_local16, by lift_reads [addMREffect], by lift_closed, by lift_params,
    by lift_components [addMREffect_components]⟩

theorem addMREffect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (addMREffect p len 32 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal addMREffect_local32, by lift_reads [addMREffect], by lift_closed, by lift_params,
    by lift_components [addMREffect_components]⟩

theorem addMREffect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (addMREffect p len 64 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal addMREffect_local64, by lift_reads [addMREffect], by lift_closed, by lift_params,
    by lift_components [addMREffect_components]⟩

theorem addMREffect8_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (addMREffect p len 8 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal addMREffect_local8, by lift_reads [addMREffect], by lift_closed, by lift_params,
    by lift_components [addMREffect_components]⟩

theorem addM8R8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) :
    EffectFootprint (σ := σ) p (addM8R8NoRexEffect p len src am) (([.gpr (byteRegGpr src)] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal addM8R8NoRexEffect_local, by lift_reads [addM8R8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [addM8R8NoRexEffect_components]⟩

theorem addM8Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (addM8Imm8Effect p len am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal addM8Imm8Effect_local, by lift_reads [addM8Imm8Effect], by lift_closed, by lift_params,
    by lift_components [addM8Imm8Effect_components]⟩

theorem addMImm8Effect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (addMImm8Effect p len 16 am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal addMImm8Effect_local16, by lift_reads [addMImm8Effect], by lift_closed, by lift_params,
    by lift_components [addMImm8Effect_components]⟩

theorem addMImm8Effect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (addMImm8Effect p len 32 am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal addMImm8Effect_local32, by lift_reads [addMImm8Effect], by lift_closed, by lift_params,
    by lift_components [addMImm8Effect_components]⟩

theorem addMImm8Effect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (addMImm8Effect p len 64 am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal addMImm8Effect_local64, by lift_reads [addMImm8Effect], by lift_closed, by lift_params,
    by lift_components [addMImm8Effect_components]⟩

theorem addM16Imm16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) :
    EffectFootprint (σ := σ) p (addM16Imm16Effect p len am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal addM16Imm16Effect_local, by lift_reads [addM16Imm16Effect], by lift_closed, by lift_params,
    by lift_components [addM16Imm16Effect_components]⟩

theorem addMImm32Effect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (addMImm32Effect p len 32 am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal addMImm32Effect_local32, by lift_reads [addMImm32Effect], by lift_closed, by lift_params,
    by lift_components [addMImm32Effect_components]⟩

theorem addMImm32Effect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (addMImm32Effect p len 64 am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal addMImm32Effect_local64, by lift_reads [addMImm32Effect], by lift_closed, by lift_params,
    by lift_components [addMImm32Effect_components]⟩

end X86Proofs.Lift
