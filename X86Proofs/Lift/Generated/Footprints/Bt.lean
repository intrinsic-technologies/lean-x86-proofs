import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Bt.Generated.Imm8.Triple
import X86Proofs.Instructions.Bt.Generated.MImm8.Triple
import X86Proofs.Instructions.Bt.Generated.RR.Triple
import X86Proofs.Instructions.Bt.Operation

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem btR16R16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (btR16R16Effect p len dst src) ([.gpr dst, .gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.flags, .rip] :=
  ⟨.ofLocal btR16R16Effect_local, by lift_reads [btR16R16Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btR16R16Effect_components]⟩

theorem btR16R16Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := σ) [] (btR16R16Effect p len dst src) f := by
  lift_fresh [btR16R16Effect, btFlags]

theorem btR32R32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (btR32R32Effect p len dst src) ([.gpr dst, .gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.flags, .rip] :=
  ⟨.ofLocal btR32R32Effect_local, by lift_reads [btR32R32Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btR32R32Effect_components]⟩

theorem btR32R32Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := σ) [] (btR32R32Effect p len dst src) f := by
  lift_fresh [btR32R32Effect, btFlags]

theorem btR64R64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (btR64R64Effect p len dst src) ([.gpr dst, .gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.flags, .rip] :=
  ⟨.ofLocal btR64R64Effect_local, by lift_reads [btR64R64Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btR64R64Effect_components]⟩

theorem btR64R64Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := σ) [] (btR64R64Effect p len dst src) f := by
  lift_fresh [btR64R64Effect, btFlags]

theorem btR16Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (btR16Imm8Effect p len dst imm) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.flags, .rip] :=
  ⟨.ofLocal btR16Imm8Effect_local, by lift_reads [btR16Imm8Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btR16Imm8Effect_components]⟩

theorem btR16Imm8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := σ) [] (btR16Imm8Effect p len dst imm) f := by
  lift_fresh [btR16Imm8Effect, btFlags]

theorem btR32Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (btR32Imm8Effect p len dst imm) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.flags, .rip] :=
  ⟨.ofLocal btR32Imm8Effect_local, by lift_reads [btR32Imm8Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btR32Imm8Effect_components]⟩

theorem btR32Imm8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := σ) [] (btR32Imm8Effect p len dst imm) f := by
  lift_fresh [btR32Imm8Effect, btFlags]

theorem btR64Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (btR64Imm8Effect p len dst imm) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.flags, .rip] :=
  ⟨.ofLocal btR64Imm8Effect_local, by lift_reads [btR64Imm8Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btR64Imm8Effect_components]⟩

theorem btR64Imm8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := σ) [] (btR64Imm8Effect p len dst imm) f := by
  lift_fresh [btR64Imm8Effect, btFlags]

theorem btM16Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (btM16Imm8Effect p len am imm) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal btM16Imm8Effect_local, by lift_reads [btM16Imm8Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btM16Imm8Effect_components]⟩

theorem btM16Imm8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := σ) [] (btM16Imm8Effect p len am imm) f := by
  lift_fresh [btM16Imm8Effect, btFlags]

theorem btM32Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (btM32Imm8Effect p len am imm) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal btM32Imm8Effect_local, by lift_reads [btM32Imm8Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btM32Imm8Effect_components]⟩

theorem btM32Imm8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := σ) [] (btM32Imm8Effect p len am imm) f := by
  lift_fresh [btM32Imm8Effect, btFlags]

theorem btM64Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (btM64Imm8Effect p len am imm) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal btM64Imm8Effect_local, by lift_reads [btM64Imm8Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btM64Imm8Effect_components]⟩

theorem btM64Imm8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := σ) [] (btM64Imm8Effect p len am imm) f := by
  lift_fresh [btM64Imm8Effect, btFlags]

end X86Proofs.Lift
