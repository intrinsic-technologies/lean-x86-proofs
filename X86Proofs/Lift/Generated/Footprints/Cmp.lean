import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Cmp.Generated.AccImm32.Triple
import X86Proofs.Instructions.Cmp.Generated.AccImm8.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.M8R8.Triple
import X86Proofs.Instructions.Cmp.Generated.MImm32.Triple
import X86Proofs.Instructions.Cmp.Generated.MImm8.Triple
import X86Proofs.Instructions.Cmp.Generated.MR.Triple
import X86Proofs.Instructions.Cmp.Generated.R8.Triple
import X86Proofs.Instructions.Cmp.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.R8M8.Triple
import X86Proofs.Instructions.Cmp.Generated.R8Rev.Triple
import X86Proofs.Instructions.Cmp.Generated.RM.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.Rev.Triple
import X86Proofs.Instructions.MovLoad.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem cmpR16R16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (cmpR16R16Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpR16R16Effect_local, by lift_reads [cmpR16R16Effect], by lift_closed, by lift_params,
    by lift_components [cmpR16R16Effect_components]⟩

theorem cmpR32R32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (cmpR32R32Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpR32R32Effect_local, by lift_reads [cmpR32R32Effect], by lift_closed, by lift_params,
    by lift_components [cmpR32R32Effect_components]⟩

theorem cmpR64R64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (cmpR64R64Effect p dst src) ([.gpr dst, .gpr src]) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpR64R64Effect_local, by lift_reads [cmpR64R64Effect], by lift_closed, by lift_params,
    by lift_components [cmpR64R64Effect_components]⟩

theorem cmpR8R8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (cmpR8R8Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpR8R8Effect_local, by lift_reads [cmpR8R8Effect], by lift_closed, by lift_params,
    by lift_components [cmpR8R8Effect_components]⟩

theorem cmpR8R8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) :
    EffectFootprint (σ := σ) p (cmpR8R8NoRexEffect p len dst src) ([.gpr (byteRegGpr dst), .gpr (byteRegGpr src)]) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpR8R8NoRexEffect_local, by lift_reads [cmpR8R8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [cmpR8R8NoRexEffect_components]⟩

theorem cmpR16Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (cmpR16Imm8Effect p len dst imm) ([.gpr dst]) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpR16Imm8Effect_local, by lift_reads [cmpR16Imm8Effect], by lift_closed, by lift_params,
    by lift_components [cmpR16Imm8Effect_components]⟩

theorem cmpR32Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (cmpR32Imm8Effect p len dst imm) ([.gpr dst]) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpR32Imm8Effect_local, by lift_reads [cmpR32Imm8Effect], by lift_closed, by lift_params,
    by lift_components [cmpR32Imm8Effect_components]⟩

theorem cmpR64Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (cmpR64Imm8Effect p dst imm) ([.gpr dst]) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpR64Imm8Effect_local, by lift_reads [cmpR64Imm8Effect], by lift_closed, by lift_params,
    by lift_components [cmpR64Imm8Effect_components]⟩

theorem cmpR16Imm16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) :
    EffectFootprint (σ := σ) p (cmpR16Imm16Effect p len dst imm) ([.gpr dst]) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpR16Imm16Effect_local, by lift_reads [cmpR16Imm16Effect], by lift_closed, by lift_params,
    by lift_components [cmpR16Imm16Effect_components]⟩

theorem cmpR32Imm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (cmpR32Imm32Effect p len dst imm) ([.gpr dst]) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpR32Imm32Effect_local, by lift_reads [cmpR32Imm32Effect], by lift_closed, by lift_params,
    by lift_components [cmpR32Imm32Effect_components]⟩

theorem cmpR64Imm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (cmpR64Imm32Effect p dst imm) ([.gpr dst]) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpR64Imm32Effect_local, by lift_reads [cmpR64Imm32Effect], by lift_closed, by lift_params,
    by lift_components [cmpR64Imm32Effect_components]⟩

theorem cmpR8Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (cmpR8Imm8Effect p len dst imm) ([.gpr dst]) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpR8Imm8Effect_local, by lift_reads [cmpR8Imm8Effect], by lift_closed, by lift_params,
    by lift_components [cmpR8Imm8Effect_components]⟩

theorem cmpR8Imm8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (cmpR8Imm8NoRexEffect p len dst imm) ([.gpr (byteRegGpr dst)]) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpR8Imm8NoRexEffect_local, by lift_reads [cmpR8Imm8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [cmpR8Imm8NoRexEffect_components]⟩

theorem cmpAlImm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (cmpAlImm8Effect p imm) ([.gpr 0]) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpAlImm8Effect_local, by lift_reads [cmpAlImm8Effect], by lift_closed, by lift_params,
    by lift_components [cmpAlImm8Effect_components]⟩

theorem cmpAxImm16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) :
    EffectFootprint (σ := σ) p (cmpAxImm16Effect p imm) ([.gpr 0]) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpAxImm16Effect_local, by lift_reads [cmpAxImm16Effect], by lift_closed, by lift_params,
    by lift_components [cmpAxImm16Effect_components]⟩

theorem cmpEaxImm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (cmpEaxImm32Effect p imm) ([.gpr 0]) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpEaxImm32Effect_local, by lift_reads [cmpEaxImm32Effect], by lift_closed, by lift_params,
    by lift_components [cmpEaxImm32Effect_components]⟩

theorem cmpRaxImm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (cmpRaxImm32Effect p imm) ([.gpr 0]) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpRaxImm32Effect_local, by lift_reads [cmpRaxImm32Effect], by lift_closed, by lift_params,
    by lift_components [cmpRaxImm32Effect_components]⟩

theorem cmpR16M16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (cmpR16M16Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpR16M16Effect_local, by lift_reads [cmpR16M16Effect], by lift_closed, by lift_params,
    by lift_components [cmpR16M16Effect_components]⟩

theorem cmpR32M32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (cmpR32M32Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpR32M32Effect_local, by lift_reads [cmpR32M32Effect], by lift_closed, by lift_params,
    by lift_components [cmpR32M32Effect_components]⟩

theorem cmpR64M64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (cmpR64M64Effect p dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpR64M64Effect_local, by lift_reads [cmpR64M64Effect, movLoadLen], by lift_closed, by lift_params,
    by lift_components [cmpR64M64Effect_components]⟩

theorem cmpR8M8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (cmpR8M8Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpR8M8Effect_local, by lift_reads [cmpR8M8Effect], by lift_closed, by lift_params,
    by lift_components [cmpR8M8Effect_components]⟩

theorem cmpR8M8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) :
    EffectFootprint (σ := σ) p (cmpR8M8NoRexEffect p len dst am) (([.gpr (byteRegGpr dst)] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpR8M8NoRexEffect_local, by lift_reads [cmpR8M8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [cmpR8M8NoRexEffect_components]⟩

theorem cmpMREffect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (cmpMREffect p len 16 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpMREffect_local, by lift_reads [cmpMREffect], by lift_closed, by lift_params,
    by lift_components [cmpMREffect_components]⟩

theorem cmpMREffect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (cmpMREffect p len 32 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpMREffect_local, by lift_reads [cmpMREffect], by lift_closed, by lift_params,
    by lift_components [cmpMREffect_components]⟩

theorem cmpMREffect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (cmpMREffect p len 64 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpMREffect_local, by lift_reads [cmpMREffect], by lift_closed, by lift_params,
    by lift_components [cmpMREffect_components]⟩

theorem cmpMREffect8_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (cmpMREffect p len 8 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpMREffect_local, by lift_reads [cmpMREffect], by lift_closed, by lift_params,
    by lift_components [cmpMREffect_components]⟩

theorem cmpM8R8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) :
    EffectFootprint (σ := σ) p (cmpM8R8NoRexEffect p len src am) (([.gpr (byteRegGpr src)] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpM8R8NoRexEffect_local, by lift_reads [cmpM8R8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [cmpM8R8NoRexEffect_components]⟩

theorem cmpM8Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (cmpM8Imm8Effect p len am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpM8Imm8Effect_local, by lift_reads [cmpM8Imm8Effect], by lift_closed, by lift_params,
    by lift_components [cmpM8Imm8Effect_components]⟩

theorem cmpMImm8Effect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (cmpMImm8Effect p len 16 am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpMImm8Effect_local, by lift_reads [cmpMImm8Effect], by lift_closed, by lift_params,
    by lift_components [cmpMImm8Effect_components]⟩

theorem cmpMImm8Effect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (cmpMImm8Effect p len 32 am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpMImm8Effect_local, by lift_reads [cmpMImm8Effect], by lift_closed, by lift_params,
    by lift_components [cmpMImm8Effect_components]⟩

theorem cmpMImm8Effect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (cmpMImm8Effect p len 64 am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpMImm8Effect_local, by lift_reads [cmpMImm8Effect], by lift_closed, by lift_params,
    by lift_components [cmpMImm8Effect_components]⟩

theorem cmpM16Imm16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) :
    EffectFootprint (σ := σ) p (cmpM16Imm16Effect p len am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpM16Imm16Effect_local, by lift_reads [cmpM16Imm16Effect], by lift_closed, by lift_params,
    by lift_components [cmpM16Imm16Effect_components]⟩

theorem cmpMImm32Effect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (cmpMImm32Effect p len 32 am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpMImm32Effect_local, by lift_reads [cmpMImm32Effect], by lift_closed, by lift_params,
    by lift_components [cmpMImm32Effect_components]⟩

theorem cmpMImm32Effect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (cmpMImm32Effect p len 64 am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal cmpMImm32Effect_local, by lift_reads [cmpMImm32Effect], by lift_closed, by lift_params,
    by lift_components [cmpMImm32Effect_components]⟩

end X86Proofs.Lift
