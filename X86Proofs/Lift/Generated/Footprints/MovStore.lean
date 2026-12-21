import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Program.ReadWrite.Store

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem movM16Imm16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (am : AddrMode) (imm : BitVec 16) :
    EffectFootprint (σ := σ) p (movM16Imm16Effect p am imm) (addrRegs am) []
      [.rip] :=
  ⟨.ofLocal movM16Imm16Effect_local, by lift_reads [movM16Imm16Effect, storeEffect, storeAddrAt], by lift_closed, by lift_params,
    by lift_components [movM16Imm16Effect_components]⟩

theorem movM16Imm16RexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (am : AddrMode) (imm : BitVec 16) :
    EffectFootprint (σ := σ) p (movM16Imm16RexEffect p am imm) (addrRegs am) []
      [.rip] :=
  ⟨.ofLocal movM16Imm16RexEffect_local, by lift_reads [movM16Imm16RexEffect, storeEffect, storeAddrAt], by lift_closed, by lift_params,
    by lift_components [movM16Imm16RexEffect_components]⟩

theorem movM32R32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movM32R32Effect p src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.rip] :=
  ⟨.ofLocal movM32R32Effect_local, by lift_reads [movM32R32Effect, storeEffect, storeAddrAt], by lift_closed, by lift_params,
    by lift_components [movM32R32Effect_components]⟩

theorem movM64Imm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (am : AddrMode) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (movM64Imm32Effect p am imm) (addrRegs am) []
      [.rip] :=
  ⟨.ofLocal movM64Imm32Effect_local, by lift_reads [movM64Imm32Effect, storeEffect, storeAddrAt], by lift_closed, by lift_params,
    by lift_components [movM64Imm32Effect_components]⟩

theorem movM64R64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movM64R64Effect p src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.rip] :=
  ⟨.ofLocal movM64R64Effect_local, by lift_reads [movM64R64Effect, storeEffect, storeAddrAt], by lift_closed, by lift_params,
    by lift_components [movM64R64Effect_components]⟩

theorem movM8Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (movM8Imm8Effect p am imm) (addrRegs am) []
      [.rip] :=
  ⟨.ofLocal movM8Imm8Effect_local, by lift_reads [movM8Imm8Effect, storeEffect, storeAddrAt], by lift_closed, by lift_params,
    by lift_components [movM8Imm8Effect_components]⟩

theorem movM8Imm8RexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (movM8Imm8RexEffect p am imm) (addrRegs am) []
      [.rip] :=
  ⟨.ofLocal movM8Imm8RexEffect_local, by lift_reads [movM8Imm8RexEffect, storeEffect, storeAddrAt], by lift_closed, by lift_params,
    by lift_components [movM8Imm8RexEffect_components]⟩

end X86Proofs.Lift
