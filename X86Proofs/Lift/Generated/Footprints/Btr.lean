import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Bt.Operation
import X86Proofs.Instructions.Btr.Generated.Imm8.Triple
import X86Proofs.Instructions.Btr.Generated.MImm8.Triple
import X86Proofs.Instructions.Btr.Generated.RR.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem btrR16R16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (btrR16R16Effect p len dst src) ([.gpr dst, .gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal btrR16R16Effect_local, by lift_reads [btrR16R16Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btrR16R16Effect_components]⟩

theorem btrR16R16Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := σ) [] (btrR16R16Effect p len dst src) f := by
  lift_fresh [btrR16R16Effect, btFlags]

theorem btrR32R32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (btrR32R32Effect p len dst src) ([.gpr dst, .gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal btrR32R32Effect_local, by lift_reads [btrR32R32Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btrR32R32Effect_components]⟩

theorem btrR32R32Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := σ) [] (btrR32R32Effect p len dst src) f := by
  lift_fresh [btrR32R32Effect, btFlags]

theorem btrR64R64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (btrR64R64Effect p len dst src) ([.gpr dst, .gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal btrR64R64Effect_local, by lift_reads [btrR64R64Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btrR64R64Effect_components]⟩

theorem btrR64R64Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := σ) [] (btrR64R64Effect p len dst src) f := by
  lift_fresh [btrR64R64Effect, btFlags]

theorem btrR16Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (btrR16Imm8Effect p len dst imm) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal btrR16Imm8Effect_local, by lift_reads [btrR16Imm8Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btrR16Imm8Effect_components]⟩

theorem btrR16Imm8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := σ) [] (btrR16Imm8Effect p len dst imm) f := by
  lift_fresh [btrR16Imm8Effect, btFlags]

theorem btrR32Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (btrR32Imm8Effect p len dst imm) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal btrR32Imm8Effect_local, by lift_reads [btrR32Imm8Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btrR32Imm8Effect_components]⟩

theorem btrR32Imm8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := σ) [] (btrR32Imm8Effect p len dst imm) f := by
  lift_fresh [btrR32Imm8Effect, btFlags]

theorem btrR64Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (btrR64Imm8Effect p len dst imm) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal btrR64Imm8Effect_local, by lift_reads [btrR64Imm8Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btrR64Imm8Effect_components]⟩

theorem btrR64Imm8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := σ) [] (btrR64Imm8Effect p len dst imm) f := by
  lift_fresh [btrR64Imm8Effect, btFlags]

theorem btrM16Imm8Effect_footprint (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := Ram) p (btrM16Imm8Effect p len am imm) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal btrM16Imm8Effect_local, by lift_reads [btrM16Imm8Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btrM16Imm8Effect_components]⟩

theorem btrM16Imm8Effect_fresh (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := Ram) [] (btrM16Imm8Effect p len am imm) f := by
  lift_fresh [btrM16Imm8Effect, btFlags]

theorem btrM32Imm8Effect_footprint (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := Ram) p (btrM32Imm8Effect p len am imm) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal btrM32Imm8Effect_local, by lift_reads [btrM32Imm8Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btrM32Imm8Effect_components]⟩

theorem btrM32Imm8Effect_fresh (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := Ram) [] (btrM32Imm8Effect p len am imm) f := by
  lift_fresh [btrM32Imm8Effect, btFlags]

theorem btrM64Imm8Effect_footprint (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := Ram) p (btrM64Imm8Effect p len am imm) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal btrM64Imm8Effect_local, by lift_reads [btrM64Imm8Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btrM64Imm8Effect_components]⟩

theorem btrM64Imm8Effect_fresh (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := Ram) [] (btrM64Imm8Effect p len am imm) f := by
  lift_fresh [btrM64Imm8Effect, btFlags]

end X86Proofs.Lift
