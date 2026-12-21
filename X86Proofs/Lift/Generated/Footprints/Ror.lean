import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Ror.Generated.Cl.Triple
import X86Proofs.Instructions.Ror.Generated.M.Triple
import X86Proofs.Instructions.Ror.Generated.M8.Triple
import X86Proofs.Instructions.Ror.Generated.M8Cl.Triple
import X86Proofs.Instructions.Ror.Generated.MCl.Triple
import X86Proofs.Instructions.Ror.Generated.R.Triple
import X86Proofs.Instructions.Ror.Generated.R8.Triple
import X86Proofs.Instructions.Ror.Generated.R8Cl.Triple
import X86Proofs.Instructions.Ror.Operation

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem rorR16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) :
    EffectFootprint (σ := σ) p (rorR16Effect p len dst c) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal rorR16Effect_local, by lift_reads [rorR16Effect, rorFlags], by lift_closed, by lift_params,
    by lift_components [rorR16Effect_components]⟩

theorem rorR16Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (rorR16Effect p len dst c) f := by
  lift_fresh [rorR16Effect, rorFlags]

theorem rorR32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) :
    EffectFootprint (σ := σ) p (rorR32Effect p len dst c) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal rorR32Effect_local, by lift_reads [rorR32Effect, rorFlags], by lift_closed, by lift_params,
    by lift_components [rorR32Effect_components]⟩

theorem rorR32Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (rorR32Effect p len dst c) f := by
  lift_fresh [rorR32Effect, rorFlags]

theorem rorR64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) :
    EffectFootprint (σ := σ) p (rorR64Effect p len dst c) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal rorR64Effect_local, by lift_reads [rorR64Effect, rorFlags], by lift_closed, by lift_params,
    by lift_components [rorR64Effect_components]⟩

theorem rorR64Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (rorR64Effect p len dst c) f := by
  lift_fresh [rorR64Effect, rorFlags]

theorem rorR16ClEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (rorR16ClEffect p len dst) ([.gpr dst, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal rorR16ClEffect_local, by lift_reads [rorR16ClEffect, rorR16Effect, rorFlags], by lift_closed, by lift_params,
    by lift_components [rorR16ClEffect_components]⟩

theorem rorR32ClEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (rorR32ClEffect p len dst) ([.gpr dst, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal rorR32ClEffect_local, by lift_reads [rorR32ClEffect, rorR32Effect, rorFlags], by lift_closed, by lift_params,
    by lift_components [rorR32ClEffect_components]⟩

theorem rorR64ClEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (rorR64ClEffect p len dst) ([.gpr dst, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal rorR64ClEffect_local, by lift_reads [rorR64ClEffect, rorR64Effect, rorFlags], by lift_closed, by lift_params,
    by lift_components [rorR64ClEffect_components]⟩

theorem rorR8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) :
    EffectFootprint (σ := σ) p (rorR8Effect p len dst c) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal rorR8Effect_local, by lift_reads [rorR8Effect, rorFlags], by lift_closed, by lift_params,
    by lift_components [rorR8Effect_components]⟩

theorem rorR8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (rorR8Effect p len dst c) f := by
  lift_fresh [rorR8Effect, rorFlags]

theorem rorR8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) :
    EffectFootprint (σ := σ) p (rorR8NoRexEffect p len dst c) ([.gpr (byteRegGpr dst), .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨.ofLocal rorR8NoRexEffect_local, by lift_reads [rorR8NoRexEffect, rorFlags], by lift_closed, by lift_params,
    by lift_components [rorR8NoRexEffect_components]⟩

theorem rorR8NoRexEffect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (rorR8NoRexEffect p len dst c) f := by
  lift_fresh [rorR8NoRexEffect, rorFlags]

theorem rorR8ClEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (rorR8ClEffect p len dst) ([.gpr dst, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal rorR8ClEffect_local, by lift_reads [rorR8ClEffect, rorR8Effect, rorFlags], by lift_closed, by lift_params,
    by lift_components [rorR8ClEffect_components]⟩

theorem rorR8ClNoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) :
    EffectFootprint (σ := σ) p (rorR8ClNoRexEffect p len dst) ([.gpr (byteRegGpr dst), .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨.ofLocal rorR8ClNoRexEffect_local, by lift_reads [rorR8ClNoRexEffect, rorR8NoRexEffect, rorFlags], by lift_closed, by lift_params,
    by lift_components [rorR8ClNoRexEffect_components]⟩

theorem rorMEffect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) :
    EffectFootprint (σ := σ) p (rorMEffect p len 16 am c) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal rorMEffect_local16, by lift_reads [rorMEffect, rorFlags], by lift_closed, by lift_params,
    by lift_components [rorMEffect_components]⟩

theorem rorMEffect16_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (rorMEffect p len 16 am c) f := by
  lift_fresh [rorMEffect, rorFlags]

theorem rorMEffect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) :
    EffectFootprint (σ := σ) p (rorMEffect p len 32 am c) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal rorMEffect_local32, by lift_reads [rorMEffect, rorFlags], by lift_closed, by lift_params,
    by lift_components [rorMEffect_components]⟩

theorem rorMEffect32_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (rorMEffect p len 32 am c) f := by
  lift_fresh [rorMEffect, rorFlags]

theorem rorMEffect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) :
    EffectFootprint (σ := σ) p (rorMEffect p len 64 am c) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal rorMEffect_local64, by lift_reads [rorMEffect, rorFlags], by lift_closed, by lift_params,
    by lift_components [rorMEffect_components]⟩

theorem rorMEffect64_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (rorMEffect p len 64 am c) f := by
  lift_fresh [rorMEffect, rorFlags]

theorem rorMClEffect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (rorMClEffect p len 16 am) (([.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal rorMClEffect_local16, by lift_reads [rorMClEffect, rorMEffect, rorFlags], by lift_closed, by lift_params,
    by lift_components [rorMClEffect_components]⟩

theorem rorMClEffect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (rorMClEffect p len 32 am) (([.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal rorMClEffect_local32, by lift_reads [rorMClEffect, rorMEffect, rorFlags], by lift_closed, by lift_params,
    by lift_components [rorMClEffect_components]⟩

theorem rorMClEffect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (rorMClEffect p len 64 am) (([.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal rorMClEffect_local64, by lift_reads [rorMClEffect, rorMEffect, rorFlags], by lift_closed, by lift_params,
    by lift_components [rorMClEffect_components]⟩

theorem rorMEffect8_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) :
    EffectFootprint (σ := σ) p (rorMEffect p len 8 am c) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal rorMEffect_local8, by lift_reads [rorMEffect, rorFlags], by lift_closed, by lift_params,
    by lift_components [rorMEffect_components]⟩

theorem rorMEffect8_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (rorMEffect p len 8 am c) f := by
  lift_fresh [rorMEffect, rorFlags]

theorem rorMClEffect8_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (rorMClEffect p len 8 am) (([.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal rorMClEffect_local8, by lift_reads [rorMClEffect, rorMEffect, rorFlags], by lift_closed, by lift_params,
    by lift_components [rorMClEffect_components]⟩

end X86Proofs.Lift
