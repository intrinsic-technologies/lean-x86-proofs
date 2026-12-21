import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Or.Generated.AccImm32.Triple
import X86Proofs.Instructions.Or.Generated.AccImm8.Triple
import X86Proofs.Instructions.Or.Generated.Imm32.Triple
import X86Proofs.Instructions.Or.Generated.Imm8.Triple
import X86Proofs.Instructions.Or.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Or.Generated.M8Imm8Lock.Triple
import X86Proofs.Instructions.Or.Generated.M8R8.Triple
import X86Proofs.Instructions.Or.Generated.M8R8Lock.Triple
import X86Proofs.Instructions.Or.Generated.MImm32.Triple
import X86Proofs.Instructions.Or.Generated.MImm32Lock.Triple
import X86Proofs.Instructions.Or.Generated.MImm8.Triple
import X86Proofs.Instructions.Or.Generated.MImm8Lock.Triple
import X86Proofs.Instructions.Or.Generated.MR.Triple
import X86Proofs.Instructions.Or.Generated.MRLock.Triple
import X86Proofs.Instructions.Or.Generated.R8.Triple
import X86Proofs.Instructions.Or.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Or.Generated.R8M8.Triple
import X86Proofs.Instructions.Or.Generated.R8Rev.Triple
import X86Proofs.Instructions.Or.Generated.RM.Triple
import X86Proofs.Instructions.Or.Generated.RR.Triple
import X86Proofs.Instructions.Or.Generated.Rev.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem orR16R16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (orR16R16Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal orR16R16Effect_local, by lift_reads [orR16R16Effect], by lift_closed, by lift_params,
    by lift_components [orR16R16Effect_components]⟩

theorem orR32R32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (orR32R32Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal orR32R32Effect_local, by lift_reads [orR32R32Effect], by lift_closed, by lift_params,
    by lift_components [orR32R32Effect_components]⟩

theorem orR64R64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (orR64R64Effect p dst src) ([.gpr dst, .gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal orR64R64Effect_local, by lift_reads [orR64R64Effect], by lift_closed, by lift_params,
    by lift_components [orR64R64Effect_components]⟩

theorem orR8R8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (orR8R8Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal orR8R8Effect_local, by lift_reads [orR8R8Effect], by lift_closed, by lift_params,
    by lift_components [orR8R8Effect_components]⟩

theorem orR8R8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) :
    EffectFootprint (σ := σ) p (orR8R8NoRexEffect p len dst src) ([.gpr (byteRegGpr dst), .gpr (byteRegGpr src)]) []
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨.ofLocal orR8R8NoRexEffect_local, by lift_reads [orR8R8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [orR8R8NoRexEffect_components]⟩

theorem orR16Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (orR16Imm8Effect p len dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal orR16Imm8Effect_local, by lift_reads [orR16Imm8Effect], by lift_closed, by lift_params,
    by lift_components [orR16Imm8Effect_components]⟩

theorem orR32Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (orR32Imm8Effect p len dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal orR32Imm8Effect_local, by lift_reads [orR32Imm8Effect], by lift_closed, by lift_params,
    by lift_components [orR32Imm8Effect_components]⟩

/-- `orR32Imm8Effect` with all ones (`or eax, -1`, `x ||| -1 = -1`) reads nothing. -/
theorem orR32Imm8Effect_ones_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (orR32Imm8Effect p len dst 0xff) [] []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal orR32Imm8Effect_local, by lift_reads [orR32Imm8Effect, BitVec.signExtend_0xff, BitVec.or_allOnes],
    by lift_closed, by lift_params, by lift_components [orR32Imm8Effect_components]⟩

theorem orR64Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (orR64Imm8Effect p dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal orR64Imm8Effect_local, by lift_reads [orR64Imm8Effect], by lift_closed, by lift_params,
    by lift_components [orR64Imm8Effect_components]⟩

/-- `orR64Imm8Effect` with all ones (`or eax, -1`, `x ||| -1 = -1`) reads nothing. -/
theorem orR64Imm8Effect_ones_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (orR64Imm8Effect p dst 0xff) [] []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal orR64Imm8Effect_local, by lift_reads [orR64Imm8Effect, BitVec.signExtend_0xff, BitVec.or_allOnes],
    by lift_closed, by lift_params, by lift_components [orR64Imm8Effect_components]⟩

theorem orR16Imm16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) :
    EffectFootprint (σ := σ) p (orR16Imm16Effect p len dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal orR16Imm16Effect_local, by lift_reads [orR16Imm16Effect], by lift_closed, by lift_params,
    by lift_components [orR16Imm16Effect_components]⟩

theorem orR32Imm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (orR32Imm32Effect p len dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal orR32Imm32Effect_local, by lift_reads [orR32Imm32Effect], by lift_closed, by lift_params,
    by lift_components [orR32Imm32Effect_components]⟩

/-- `orR32Imm32Effect` with all ones (`or eax, -1`, `x ||| -1 = -1`) reads nothing. -/
theorem orR32Imm32Effect_ones_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (orR32Imm32Effect p len dst 0xffffffff) [] []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal orR32Imm32Effect_local, by lift_reads [orR32Imm32Effect, BitVec.signExtend_0xffffffff, BitVec.or_allOnes],
    by lift_closed, by lift_params, by lift_components [orR32Imm32Effect_components]⟩

theorem orR64Imm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (orR64Imm32Effect p dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal orR64Imm32Effect_local, by lift_reads [orR64Imm32Effect], by lift_closed, by lift_params,
    by lift_components [orR64Imm32Effect_components]⟩

/-- `orR64Imm32Effect` with all ones (`or eax, -1`, `x ||| -1 = -1`) reads nothing. -/
theorem orR64Imm32Effect_ones_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (orR64Imm32Effect p dst 0xffffffff) [] []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal orR64Imm32Effect_local, by lift_reads [orR64Imm32Effect, BitVec.signExtend_0xffffffff, BitVec.or_allOnes],
    by lift_closed, by lift_params, by lift_components [orR64Imm32Effect_components]⟩

theorem orR8Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (orR8Imm8Effect p len dst imm) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal orR8Imm8Effect_local, by lift_reads [orR8Imm8Effect], by lift_closed, by lift_params,
    by lift_components [orR8Imm8Effect_components]⟩

theorem orR8Imm8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (orR8Imm8NoRexEffect p len dst imm) ([.gpr (byteRegGpr dst)]) []
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨.ofLocal orR8Imm8NoRexEffect_local, by lift_reads [orR8Imm8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [orR8Imm8NoRexEffect_components]⟩

theorem orAlImm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (orAlImm8Effect p imm) ([.gpr 0]) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal orAlImm8Effect_local, by lift_reads [orAlImm8Effect], by lift_closed, by lift_params,
    by lift_components [orAlImm8Effect_components]⟩

theorem orAxImm16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) :
    EffectFootprint (σ := σ) p (orAxImm16Effect p imm) ([.gpr 0]) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal orAxImm16Effect_local, by lift_reads [orAxImm16Effect], by lift_closed, by lift_params,
    by lift_components [orAxImm16Effect_components]⟩

theorem orEaxImm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (orEaxImm32Effect p imm) ([.gpr 0]) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal orEaxImm32Effect_local, by lift_reads [orEaxImm32Effect], by lift_closed, by lift_params,
    by lift_components [orEaxImm32Effect_components]⟩

/-- `orEaxImm32Effect` with all ones (`or eax, -1`, `x ||| -1 = -1`) reads nothing. -/
theorem orEaxImm32Effect_ones_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) :
    EffectFootprint (σ := σ) p (orEaxImm32Effect p 0xffffffff) [] []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal orEaxImm32Effect_local, by lift_reads [orEaxImm32Effect, BitVec.signExtend_0xffffffff, BitVec.or_allOnes],
    by lift_closed, by lift_params, by lift_components [orEaxImm32Effect_components]⟩

theorem orRaxImm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (orRaxImm32Effect p imm) ([.gpr 0]) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal orRaxImm32Effect_local, by lift_reads [orRaxImm32Effect], by lift_closed, by lift_params,
    by lift_components [orRaxImm32Effect_components]⟩

/-- `orRaxImm32Effect` with all ones (`or eax, -1`, `x ||| -1 = -1`) reads nothing. -/
theorem orRaxImm32Effect_ones_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) :
    EffectFootprint (σ := σ) p (orRaxImm32Effect p 0xffffffff) [] []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal orRaxImm32Effect_local, by lift_reads [orRaxImm32Effect, BitVec.signExtend_0xffffffff, BitVec.or_allOnes],
    by lift_closed, by lift_params, by lift_components [orRaxImm32Effect_components]⟩

theorem orR16M16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (orR16M16Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal orR16M16Effect_local, by lift_reads [orR16M16Effect], by lift_closed, by lift_params,
    by lift_components [orR16M16Effect_components]⟩

theorem orR32M32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (orR32M32Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal orR32M32Effect_local, by lift_reads [orR32M32Effect], by lift_closed, by lift_params,
    by lift_components [orR32M32Effect_components]⟩

theorem orR64M64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (orR64M64Effect p dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal orR64M64Effect_local, by lift_reads [orR64M64Effect, movLoadLen], by lift_closed, by lift_params,
    by lift_components [orR64M64Effect_components]⟩

theorem orR8M8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (orR8M8Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal orR8M8Effect_local, by lift_reads [orR8M8Effect], by lift_closed, by lift_params,
    by lift_components [orR8M8Effect_components]⟩

theorem orR8M8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) :
    EffectFootprint (σ := σ) p (orR8M8NoRexEffect p len dst am) (([.gpr (byteRegGpr dst)] : List Reg) ++ addrRegs am) []
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨.ofLocal orR8M8NoRexEffect_local, by lift_reads [orR8M8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [orR8M8NoRexEffect_components]⟩

theorem orMREffect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (orMREffect p len 16 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal orMREffect_local16, by lift_reads [orMREffect], by lift_closed, by lift_params,
    by lift_components [orMREffect_components]⟩

theorem orMREffect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (orMREffect p len 32 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal orMREffect_local32, by lift_reads [orMREffect], by lift_closed, by lift_params,
    by lift_components [orMREffect_components]⟩

theorem orMREffect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (orMREffect p len 64 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal orMREffect_local64, by lift_reads [orMREffect], by lift_closed, by lift_params,
    by lift_components [orMREffect_components]⟩

theorem orMREffect8_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (orMREffect p len 8 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal orMREffect_local8, by lift_reads [orMREffect], by lift_closed, by lift_params,
    by lift_components [orMREffect_components]⟩

theorem orM8R8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) :
    EffectFootprint (σ := σ) p (orM8R8NoRexEffect p len src am) (([.gpr (byteRegGpr src)] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal orM8R8NoRexEffect_local, by lift_reads [orM8R8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [orM8R8NoRexEffect_components]⟩

theorem orM8Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (orM8Imm8Effect p len am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal orM8Imm8Effect_local, by lift_reads [orM8Imm8Effect], by lift_closed, by lift_params,
    by lift_components [orM8Imm8Effect_components]⟩

theorem orMImm8Effect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (orMImm8Effect p len 16 am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal orMImm8Effect_local16, by lift_reads [orMImm8Effect], by lift_closed, by lift_params,
    by lift_components [orMImm8Effect_components]⟩

theorem orMImm8Effect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (orMImm8Effect p len 32 am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal orMImm8Effect_local32, by lift_reads [orMImm8Effect], by lift_closed, by lift_params,
    by lift_components [orMImm8Effect_components]⟩

theorem orMImm8Effect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (orMImm8Effect p len 64 am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal orMImm8Effect_local64, by lift_reads [orMImm8Effect], by lift_closed, by lift_params,
    by lift_components [orMImm8Effect_components]⟩

theorem orM16Imm16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) :
    EffectFootprint (σ := σ) p (orM16Imm16Effect p len am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal orM16Imm16Effect_local, by lift_reads [orM16Imm16Effect], by lift_closed, by lift_params,
    by lift_components [orM16Imm16Effect_components]⟩

theorem orMImm32Effect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (orMImm32Effect p len 32 am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal orMImm32Effect_local32, by lift_reads [orMImm32Effect], by lift_closed, by lift_params,
    by lift_components [orMImm32Effect_components]⟩

theorem orMImm32Effect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (orMImm32Effect p len 64 am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal orMImm32Effect_local64, by lift_reads [orMImm32Effect], by lift_closed, by lift_params,
    by lift_components [orMImm32Effect_components]⟩

end X86Proofs.Lift
