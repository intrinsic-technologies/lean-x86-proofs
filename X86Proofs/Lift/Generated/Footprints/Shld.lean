import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Shld.Generated.MRCl.Triple
import X86Proofs.Instructions.Shld.Generated.MRImm8.Triple
import X86Proofs.Instructions.Shld.Generated.RRCl.Triple
import X86Proofs.Instructions.Shld.Generated.RRImm8.Triple
import X86Proofs.Instructions.Shld.Operation

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem shldR16R16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) :
    EffectFootprint (σ := σ) p (shldR16R16Effect p len dst src c) ([.gpr dst, .gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal shldR16R16Effect_local, by lift_reads [shldR16R16Effect, shldFlags], by lift_closed, by lift_params,
    by lift_components [shldR16R16Effect_components]⟩

theorem shldR16R16Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (shldR16R16Effect p len dst src c) f := by
  lift_fresh [shldR16R16Effect, shldFlags]

theorem shldR32R32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) :
    EffectFootprint (σ := σ) p (shldR32R32Effect p len dst src c) ([.gpr dst, .gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal shldR32R32Effect_local, by lift_reads [shldR32R32Effect, shldFlags], by lift_closed, by lift_params,
    by lift_components [shldR32R32Effect_components]⟩

theorem shldR32R32Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (shldR32R32Effect p len dst src c) f := by
  lift_fresh [shldR32R32Effect, shldFlags]

theorem shldR64R64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) :
    EffectFootprint (σ := σ) p (shldR64R64Effect p len dst src c) ([.gpr dst, .gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal shldR64R64Effect_local, by lift_reads [shldR64R64Effect, shldFlags], by lift_closed, by lift_params,
    by lift_components [shldR64R64Effect_components]⟩

theorem shldR64R64Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (shldR64R64Effect p len dst src c) f := by
  lift_fresh [shldR64R64Effect, shldFlags]

theorem shldR32R32ClEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (shldR32R32ClEffect p len dst src) ([.gpr dst, .gpr src, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal shldR32R32ClEffect_local, by lift_reads [shldR32R32ClEffect, shldR32R32Effect, shldFlags], by lift_closed, by lift_params,
    by lift_components [shldR32R32ClEffect_components]⟩

theorem shldR64R64ClEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (shldR64R64ClEffect p len dst src) ([.gpr dst, .gpr src, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal shldR64R64ClEffect_local, by lift_reads [shldR64R64ClEffect, shldR64R64Effect, shldFlags], by lift_closed, by lift_params,
    by lift_components [shldR64R64ClEffect_components]⟩

theorem shldM16R16Effect_footprint (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) :
    EffectFootprint (σ := Ram) p (shldM16R16Effect p len am src c) (([.gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal shldM16R16Effect_local, by lift_reads [shldM16R16Effect, shldFlags], by lift_closed, by lift_params,
    by lift_components [shldM16R16Effect_components]⟩

theorem shldM16R16Effect_fresh (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := Ram) [] (shldM16R16Effect p len am src c) f := by
  lift_fresh [shldM16R16Effect, shldFlags]

theorem shldM32R32Effect_footprint (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) :
    EffectFootprint (σ := Ram) p (shldM32R32Effect p len am src c) (([.gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal shldM32R32Effect_local, by lift_reads [shldM32R32Effect, shldFlags], by lift_closed, by lift_params,
    by lift_components [shldM32R32Effect_components]⟩

theorem shldM32R32Effect_fresh (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := Ram) [] (shldM32R32Effect p len am src c) f := by
  lift_fresh [shldM32R32Effect, shldFlags]

theorem shldM64R64Effect_footprint (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) :
    EffectFootprint (σ := Ram) p (shldM64R64Effect p len am src c) (([.gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal shldM64R64Effect_local, by lift_reads [shldM64R64Effect, shldFlags], by lift_closed, by lift_params,
    by lift_components [shldM64R64Effect_components]⟩

theorem shldM64R64Effect_fresh (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := Ram) [] (shldM64R64Effect p len am src c) f := by
  lift_fresh [shldM64R64Effect, shldFlags]

theorem shldM32R32ClEffect_footprint (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) :
    EffectFootprint (σ := Ram) p (shldM32R32ClEffect p len am src) (([.gpr src, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal shldM32R32ClEffect_local, by lift_reads [shldM32R32ClEffect, shldM32R32Effect, shldFlags], by lift_closed, by lift_params,
    by lift_components [shldM32R32ClEffect_components]⟩

theorem shldM64R64ClEffect_footprint (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) :
    EffectFootprint (σ := Ram) p (shldM64R64ClEffect p len am src) (([.gpr src, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal shldM64R64ClEffect_local, by lift_reads [shldM64R64ClEffect, shldM64R64Effect, shldFlags], by lift_closed, by lift_params,
    by lift_components [shldM64R64ClEffect_components]⟩

end X86Proofs.Lift
