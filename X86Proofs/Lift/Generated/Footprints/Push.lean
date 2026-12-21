import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Push.Generated.Imm32.Triple
import X86Proofs.Instructions.Push.Generated.Imm8.Triple
import X86Proofs.Instructions.Push.Generated.M.Triple
import X86Proofs.Instructions.Push.Triple
import X86Proofs.Program.ReadWrite.Stack

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem pushR64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (pushR64Effect p len src) ([.gpr 4, .gpr src]) []
      [.reg 4, .rip] :=
  ⟨.ofLocal pushR64Effect_local, by lift_reads [pushR64Effect, pushEffect], by lift_closed, by lift_params,
    by lift_components [pushR64Effect_components]⟩

theorem pushImm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (pushImm8Effect p len imm) ([.gpr 4]) []
      [.reg 4, .rip] :=
  ⟨.ofLocal pushImm8Effect_local, by lift_reads [pushImm8Effect, pushEffect], by lift_closed, by lift_params,
    by lift_components [pushImm8Effect_components]⟩

theorem pushImm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (pushImm32Effect p len imm) ([.gpr 4]) []
      [.reg 4, .rip] :=
  ⟨.ofLocal pushImm32Effect_local, by lift_reads [pushImm32Effect, pushEffect], by lift_closed, by lift_params,
    by lift_components [pushImm32Effect_components]⟩

theorem pushM64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (pushM64Effect p len am) (([.gpr 4] : List Reg) ++ addrRegs am) []
      [.reg 4, .rip] :=
  ⟨.ofLocal pushM64Effect_local, by lift_reads [pushM64Effect, pushEffect], by lift_closed, by lift_params,
    by lift_components [pushM64Effect_components]⟩

end X86Proofs.Lift
