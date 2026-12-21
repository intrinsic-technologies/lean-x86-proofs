import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Bt.Operation
import X86Proofs.Instructions.Bts.Generated.Imm8.Triple
import X86Proofs.Instructions.Bts.Generated.MImm8.Triple
import X86Proofs.Instructions.Bts.Generated.RR.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem btsR16R16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (btsR16R16Effect p len dst src) ([.gpr dst, .gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal btsR16R16Effect_local, by lift_reads [btsR16R16Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btsR16R16Effect_components]⟩

theorem btsR16R16Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := σ) [] (btsR16R16Effect p len dst src) f := by
  lift_fresh [btsR16R16Effect, btFlags]

theorem btsR32R32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (btsR32R32Effect p len dst src) ([.gpr dst, .gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal btsR32R32Effect_local, by lift_reads [btsR32R32Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btsR32R32Effect_components]⟩

theorem btsR32R32Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := σ) [] (btsR32R32Effect p len dst src) f := by
  lift_fresh [btsR32R32Effect, btFlags]

theorem btsR64R64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (btsR64R64Effect p len dst src) ([.gpr dst, .gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal btsR64R64Effect_local, by lift_reads [btsR64R64Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btsR64R64Effect_components]⟩

theorem btsR64R64Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := σ) [] (btsR64R64Effect p len dst src) f := by
  lift_fresh [btsR64R64Effect, btFlags]

theorem btsR16Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (btsR16Imm8Effect p len dst imm) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal btsR16Imm8Effect_local, by lift_reads [btsR16Imm8Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btsR16Imm8Effect_components]⟩

theorem btsR16Imm8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := σ) [] (btsR16Imm8Effect p len dst imm) f := by
  lift_fresh [btsR16Imm8Effect, btFlags]

theorem btsR32Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (btsR32Imm8Effect p len dst imm) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal btsR32Imm8Effect_local, by lift_reads [btsR32Imm8Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btsR32Imm8Effect_components]⟩

theorem btsR32Imm8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := σ) [] (btsR32Imm8Effect p len dst imm) f := by
  lift_fresh [btsR32Imm8Effect, btFlags]

theorem btsR64Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (btsR64Imm8Effect p len dst imm) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal btsR64Imm8Effect_local, by lift_reads [btsR64Imm8Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btsR64Imm8Effect_components]⟩

theorem btsR64Imm8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := σ) [] (btsR64Imm8Effect p len dst imm) f := by
  lift_fresh [btsR64Imm8Effect, btFlags]

theorem btsM16Imm8Effect_footprint (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := Ram) p (btsM16Imm8Effect p len am imm) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal btsM16Imm8Effect_local, by lift_reads [btsM16Imm8Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btsM16Imm8Effect_components]⟩

theorem btsM16Imm8Effect_fresh (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := Ram) [] (btsM16Imm8Effect p len am imm) f := by
  lift_fresh [btsM16Imm8Effect, btFlags]

theorem btsM32Imm8Effect_footprint (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := Ram) p (btsM32Imm8Effect p len am imm) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal btsM32Imm8Effect_local, by lift_reads [btsM32Imm8Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btsM32Imm8Effect_components]⟩

theorem btsM32Imm8Effect_fresh (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := Ram) [] (btsM32Imm8Effect p len am imm) f := by
  lift_fresh [btsM32Imm8Effect, btFlags]

theorem btsM64Imm8Effect_footprint (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := Ram) p (btsM64Imm8Effect p len am imm) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal btsM64Imm8Effect_local, by lift_reads [btsM64Imm8Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btsM64Imm8Effect_components]⟩

theorem btsM64Imm8Effect_fresh (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := Ram) [] (btsM64Imm8Effect p len am imm) f := by
  lift_fresh [btsM64Imm8Effect, btFlags]

end X86Proofs.Lift
