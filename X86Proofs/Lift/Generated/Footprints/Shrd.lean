import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Shrd.Generated.MRCl.Triple
import X86Proofs.Instructions.Shrd.Generated.MRImm8.Triple
import X86Proofs.Instructions.Shrd.Generated.RRCl.Triple
import X86Proofs.Instructions.Shrd.Generated.RRImm8.Triple
import X86Proofs.Instructions.Shrd.Operation

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem shrdR16R16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) :
    EffectFootprint (σ := σ) p (shrdR16R16Effect p len dst src c) ([.gpr dst, .gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal shrdR16R16Effect_local, by lift_reads [shrdR16R16Effect, shrdFlags], by lift_closed, by lift_params,
    by lift_components [shrdR16R16Effect_components]⟩

theorem shrdR16R16Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (shrdR16R16Effect p len dst src c) f := by
  lift_fresh [shrdR16R16Effect, shrdFlags]

theorem shrdR32R32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) :
    EffectFootprint (σ := σ) p (shrdR32R32Effect p len dst src c) ([.gpr dst, .gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal shrdR32R32Effect_local, by lift_reads [shrdR32R32Effect, shrdFlags], by lift_closed, by lift_params,
    by lift_components [shrdR32R32Effect_components]⟩

theorem shrdR32R32Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (shrdR32R32Effect p len dst src c) f := by
  lift_fresh [shrdR32R32Effect, shrdFlags]

theorem shrdR64R64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) :
    EffectFootprint (σ := σ) p (shrdR64R64Effect p len dst src c) ([.gpr dst, .gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal shrdR64R64Effect_local, by lift_reads [shrdR64R64Effect, shrdFlags], by lift_closed, by lift_params,
    by lift_components [shrdR64R64Effect_components]⟩

theorem shrdR64R64Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (shrdR64R64Effect p len dst src c) f := by
  lift_fresh [shrdR64R64Effect, shrdFlags]

theorem shrdR32R32ClEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (shrdR32R32ClEffect p len dst src) ([.gpr dst, .gpr src, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal shrdR32R32ClEffect_local, by lift_reads [shrdR32R32ClEffect, shrdR32R32Effect, shrdFlags], by lift_closed, by lift_params,
    by lift_components [shrdR32R32ClEffect_components]⟩

theorem shrdR64R64ClEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (shrdR64R64ClEffect p len dst src) ([.gpr dst, .gpr src, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal shrdR64R64ClEffect_local, by lift_reads [shrdR64R64ClEffect, shrdR64R64Effect, shrdFlags], by lift_closed, by lift_params,
    by lift_components [shrdR64R64ClEffect_components]⟩

theorem shrdM16R16Effect_footprint (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) :
    EffectFootprint (σ := Ram) p (shrdM16R16Effect p len am src c) (([.gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal shrdM16R16Effect_local, by lift_reads [shrdM16R16Effect, shrdFlags], by lift_closed, by lift_params,
    by lift_components [shrdM16R16Effect_components]⟩

theorem shrdM16R16Effect_fresh (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := Ram) [] (shrdM16R16Effect p len am src c) f := by
  lift_fresh [shrdM16R16Effect, shrdFlags]

theorem shrdM32R32Effect_footprint (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) :
    EffectFootprint (σ := Ram) p (shrdM32R32Effect p len am src c) (([.gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal shrdM32R32Effect_local, by lift_reads [shrdM32R32Effect, shrdFlags], by lift_closed, by lift_params,
    by lift_components [shrdM32R32Effect_components]⟩

theorem shrdM32R32Effect_fresh (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := Ram) [] (shrdM32R32Effect p len am src c) f := by
  lift_fresh [shrdM32R32Effect, shrdFlags]

theorem shrdM64R64Effect_footprint (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) :
    EffectFootprint (σ := Ram) p (shrdM64R64Effect p len am src c) (([.gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal shrdM64R64Effect_local, by lift_reads [shrdM64R64Effect, shrdFlags], by lift_closed, by lift_params,
    by lift_components [shrdM64R64Effect_components]⟩

theorem shrdM64R64Effect_fresh (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := Ram) [] (shrdM64R64Effect p len am src c) f := by
  lift_fresh [shrdM64R64Effect, shrdFlags]

theorem shrdM32R32ClEffect_footprint (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) :
    EffectFootprint (σ := Ram) p (shrdM32R32ClEffect p len am src) (([.gpr src, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal shrdM32R32ClEffect_local, by lift_reads [shrdM32R32ClEffect, shrdM32R32Effect, shrdFlags], by lift_closed, by lift_params,
    by lift_components [shrdM32R32ClEffect_components]⟩

theorem shrdM64R64ClEffect_footprint (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) :
    EffectFootprint (σ := Ram) p (shrdM64R64ClEffect p len am src) (([.gpr src, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal shrdM64R64ClEffect_local, by lift_reads [shrdM64R64ClEffect, shrdM64R64Effect, shrdFlags], by lift_closed, by lift_params,
    by lift_components [shrdM64R64ClEffect_components]⟩

end X86Proofs.Lift
