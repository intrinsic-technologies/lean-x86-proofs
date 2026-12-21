import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Test.Generated.AccImm32.Triple
import X86Proofs.Instructions.Test.Generated.AccImm8.Triple
import X86Proofs.Instructions.Test.Generated.Imm32.Triple
import X86Proofs.Instructions.Test.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Test.Generated.M8R8.Triple
import X86Proofs.Instructions.Test.Generated.MImm32.Triple
import X86Proofs.Instructions.Test.Generated.MR.Triple
import X86Proofs.Instructions.Test.Generated.R8.Triple
import X86Proofs.Instructions.Test.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem testR16R16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (testR16R16Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.flags, .rip] :=
  ⟨.ofLocal testR16R16Effect_local, by lift_reads [testR16R16Effect], by lift_closed, by lift_params,
    by lift_components [testR16R16Effect_components]⟩

theorem testR32R32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (testR32R32Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.flags, .rip] :=
  ⟨.ofLocal testR32R32Effect_local, by lift_reads [testR32R32Effect], by lift_closed, by lift_params,
    by lift_components [testR32R32Effect_components]⟩

theorem testR64R64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (testR64R64Effect p dst src) ([.gpr dst, .gpr src]) []
      [.flags, .rip] :=
  ⟨.ofLocal testR64R64Effect_local, by lift_reads [testR64R64Effect], by lift_closed, by lift_params,
    by lift_components [testR64R64Effect_components]⟩

theorem testR8R8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (testR8R8Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.flags, .rip] :=
  ⟨.ofLocal testR8R8Effect_local, by lift_reads [testR8R8Effect], by lift_closed, by lift_params,
    by lift_components [testR8R8Effect_components]⟩

theorem testR8R8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) :
    EffectFootprint (σ := σ) p (testR8R8NoRexEffect p len dst src) ([.gpr (byteRegGpr dst), .gpr (byteRegGpr src)]) []
      [.flags, .rip] :=
  ⟨.ofLocal testR8R8NoRexEffect_local, by lift_reads [testR8R8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [testR8R8NoRexEffect_components]⟩

theorem testR16Imm16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) :
    EffectFootprint (σ := σ) p (testR16Imm16Effect p len dst imm) ([.gpr dst]) []
      [.flags, .rip] :=
  ⟨.ofLocal testR16Imm16Effect_local, by lift_reads [testR16Imm16Effect], by lift_closed, by lift_params,
    by lift_components [testR16Imm16Effect_components]⟩

theorem testR32Imm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (testR32Imm32Effect p len dst imm) ([.gpr dst]) []
      [.flags, .rip] :=
  ⟨.ofLocal testR32Imm32Effect_local, by lift_reads [testR32Imm32Effect], by lift_closed, by lift_params,
    by lift_components [testR32Imm32Effect_components]⟩

theorem testR64Imm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (testR64Imm32Effect p dst imm) ([.gpr dst]) []
      [.flags, .rip] :=
  ⟨.ofLocal testR64Imm32Effect_local, by lift_reads [testR64Imm32Effect], by lift_closed, by lift_params,
    by lift_components [testR64Imm32Effect_components]⟩

theorem testR8Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (testR8Imm8Effect p dst imm) ([.gpr dst]) []
      [.flags, .rip] :=
  ⟨.ofLocal testR8Imm8Effect_local, by lift_reads [testR8Imm8Effect], by lift_closed, by lift_params,
    by lift_components [testR8Imm8Effect_components]⟩

theorem testR8Imm8LowEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (testR8Imm8LowEffect p dst imm) ([.gpr dst]) []
      [.flags, .rip] :=
  ⟨.ofLocal testR8Imm8LowEffect_local, by lift_reads [testR8Imm8LowEffect], by lift_closed, by lift_params,
    by lift_components [testR8Imm8LowEffect_components]⟩

theorem testR8Imm8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (testR8Imm8NoRexEffect p len dst imm) ([.gpr (byteRegGpr dst)]) []
      [.flags, .rip] :=
  ⟨.ofLocal testR8Imm8NoRexEffect_local, by lift_reads [testR8Imm8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [testR8Imm8NoRexEffect_components]⟩

theorem testAlImm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (testAlImm8Effect p imm) ([.gpr 0]) []
      [.flags, .rip] :=
  ⟨.ofLocal testAlImm8Effect_local, by lift_reads [testAlImm8Effect], by lift_closed, by lift_params,
    by lift_components [testAlImm8Effect_components]⟩

theorem testAxImm16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) :
    EffectFootprint (σ := σ) p (testAxImm16Effect p imm) ([.gpr 0]) []
      [.flags, .rip] :=
  ⟨.ofLocal testAxImm16Effect_local, by lift_reads [testAxImm16Effect], by lift_closed, by lift_params,
    by lift_components [testAxImm16Effect_components]⟩

theorem testEaxImm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (testEaxImm32Effect p imm) ([.gpr 0]) []
      [.flags, .rip] :=
  ⟨.ofLocal testEaxImm32Effect_local, by lift_reads [testEaxImm32Effect], by lift_closed, by lift_params,
    by lift_components [testEaxImm32Effect_components]⟩

theorem testRaxImm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (testRaxImm32Effect p imm) ([.gpr 0]) []
      [.flags, .rip] :=
  ⟨.ofLocal testRaxImm32Effect_local, by lift_reads [testRaxImm32Effect], by lift_closed, by lift_params,
    by lift_components [testRaxImm32Effect_components]⟩

theorem testMREffect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (testMREffect p len 16 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal testMREffect_local, by lift_reads [testMREffect], by lift_closed, by lift_params,
    by lift_components [testMREffect_components]⟩

theorem testMREffect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (testMREffect p len 32 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal testMREffect_local, by lift_reads [testMREffect], by lift_closed, by lift_params,
    by lift_components [testMREffect_components]⟩

theorem testMREffect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (testMREffect p len 64 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal testMREffect_local, by lift_reads [testMREffect], by lift_closed, by lift_params,
    by lift_components [testMREffect_components]⟩

theorem testMREffect8_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (testMREffect p len 8 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal testMREffect_local, by lift_reads [testMREffect], by lift_closed, by lift_params,
    by lift_components [testMREffect_components]⟩

theorem testM8R8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) :
    EffectFootprint (σ := σ) p (testM8R8NoRexEffect p len src am) (([.gpr (byteRegGpr src)] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal testM8R8NoRexEffect_local, by lift_reads [testM8R8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [testM8R8NoRexEffect_components]⟩

theorem testM8Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (testM8Imm8Effect p len am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal testM8Imm8Effect_local, by lift_reads [testM8Imm8Effect], by lift_closed, by lift_params,
    by lift_components [testM8Imm8Effect_components]⟩

theorem testM16Imm16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) :
    EffectFootprint (σ := σ) p (testM16Imm16Effect p len am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal testM16Imm16Effect_local, by lift_reads [testM16Imm16Effect], by lift_closed, by lift_params,
    by lift_components [testM16Imm16Effect_components]⟩

theorem testMImm32Effect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (testMImm32Effect p len 32 am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal testMImm32Effect_local, by lift_reads [testMImm32Effect], by lift_closed, by lift_params,
    by lift_components [testMImm32Effect_components]⟩

theorem testMImm32Effect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (testMImm32Effect p len 64 am imm) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal testMImm32Effect_local, by lift_reads [testMImm32Effect], by lift_closed, by lift_params,
    by lift_components [testMImm32Effect_components]⟩

end X86Proofs.Lift
