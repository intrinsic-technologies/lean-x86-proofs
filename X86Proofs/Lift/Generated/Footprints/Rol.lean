import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Rol.Generated.Cl.Triple
import X86Proofs.Instructions.Rol.Generated.M.Triple
import X86Proofs.Instructions.Rol.Generated.M8.Triple
import X86Proofs.Instructions.Rol.Generated.M8Cl.Triple
import X86Proofs.Instructions.Rol.Generated.MCl.Triple
import X86Proofs.Instructions.Rol.Generated.R.Triple
import X86Proofs.Instructions.Rol.Generated.R8.Triple
import X86Proofs.Instructions.Rol.Generated.R8Cl.Triple
import X86Proofs.Instructions.Rol.Operation

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem rolR16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) :
    EffectFootprint (σ := σ) p (rolR16Effect p len dst c) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal rolR16Effect_local, by lift_reads [rolR16Effect, rolFlags], by lift_closed, by lift_params,
    by lift_components [rolR16Effect_components]⟩

theorem rolR16Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (rolR16Effect p len dst c) f := by
  lift_fresh [rolR16Effect, rolFlags]

theorem rolR32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) :
    EffectFootprint (σ := σ) p (rolR32Effect p len dst c) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal rolR32Effect_local, by lift_reads [rolR32Effect, rolFlags], by lift_closed, by lift_params,
    by lift_components [rolR32Effect_components]⟩

theorem rolR32Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (rolR32Effect p len dst c) f := by
  lift_fresh [rolR32Effect, rolFlags]

theorem rolR64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) :
    EffectFootprint (σ := σ) p (rolR64Effect p len dst c) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal rolR64Effect_local, by lift_reads [rolR64Effect, rolFlags], by lift_closed, by lift_params,
    by lift_components [rolR64Effect_components]⟩

theorem rolR64Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (rolR64Effect p len dst c) f := by
  lift_fresh [rolR64Effect, rolFlags]

theorem rolR16ClEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (rolR16ClEffect p len dst) ([.gpr dst, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal rolR16ClEffect_local, by lift_reads [rolR16ClEffect, rolR16Effect, rolFlags], by lift_closed, by lift_params,
    by lift_components [rolR16ClEffect_components]⟩

theorem rolR32ClEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (rolR32ClEffect p len dst) ([.gpr dst, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal rolR32ClEffect_local, by lift_reads [rolR32ClEffect, rolR32Effect, rolFlags], by lift_closed, by lift_params,
    by lift_components [rolR32ClEffect_components]⟩

theorem rolR64ClEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (rolR64ClEffect p len dst) ([.gpr dst, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal rolR64ClEffect_local, by lift_reads [rolR64ClEffect, rolR64Effect, rolFlags], by lift_closed, by lift_params,
    by lift_components [rolR64ClEffect_components]⟩

theorem rolR8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) :
    EffectFootprint (σ := σ) p (rolR8Effect p len dst c) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal rolR8Effect_local, by lift_reads [rolR8Effect, rolFlags], by lift_closed, by lift_params,
    by lift_components [rolR8Effect_components]⟩

theorem rolR8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (rolR8Effect p len dst c) f := by
  lift_fresh [rolR8Effect, rolFlags]

theorem rolR8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) :
    EffectFootprint (σ := σ) p (rolR8NoRexEffect p len dst c) ([.gpr (byteRegGpr dst), .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨.ofLocal rolR8NoRexEffect_local, by lift_reads [rolR8NoRexEffect, rolFlags], by lift_closed, by lift_params,
    by lift_components [rolR8NoRexEffect_components]⟩

theorem rolR8NoRexEffect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (rolR8NoRexEffect p len dst c) f := by
  lift_fresh [rolR8NoRexEffect, rolFlags]

theorem rolR8ClEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (rolR8ClEffect p len dst) ([.gpr dst, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal rolR8ClEffect_local, by lift_reads [rolR8ClEffect, rolR8Effect, rolFlags], by lift_closed, by lift_params,
    by lift_components [rolR8ClEffect_components]⟩

theorem rolR8ClNoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) :
    EffectFootprint (σ := σ) p (rolR8ClNoRexEffect p len dst) ([.gpr (byteRegGpr dst), .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨.ofLocal rolR8ClNoRexEffect_local, by lift_reads [rolR8ClNoRexEffect, rolR8NoRexEffect, rolFlags], by lift_closed, by lift_params,
    by lift_components [rolR8ClNoRexEffect_components]⟩

theorem rolMEffect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) :
    EffectFootprint (σ := σ) p (rolMEffect p len 16 am c) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal rolMEffect_local16, by lift_reads [rolMEffect, rolFlags], by lift_closed, by lift_params,
    by lift_components [rolMEffect_components]⟩

theorem rolMEffect16_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (rolMEffect p len 16 am c) f := by
  lift_fresh [rolMEffect, rolFlags]

theorem rolMEffect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) :
    EffectFootprint (σ := σ) p (rolMEffect p len 32 am c) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal rolMEffect_local32, by lift_reads [rolMEffect, rolFlags], by lift_closed, by lift_params,
    by lift_components [rolMEffect_components]⟩

theorem rolMEffect32_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (rolMEffect p len 32 am c) f := by
  lift_fresh [rolMEffect, rolFlags]

theorem rolMEffect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) :
    EffectFootprint (σ := σ) p (rolMEffect p len 64 am c) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal rolMEffect_local64, by lift_reads [rolMEffect, rolFlags], by lift_closed, by lift_params,
    by lift_components [rolMEffect_components]⟩

theorem rolMEffect64_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (rolMEffect p len 64 am c) f := by
  lift_fresh [rolMEffect, rolFlags]

theorem rolMClEffect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (rolMClEffect p len 16 am) (([.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal rolMClEffect_local16, by lift_reads [rolMClEffect, rolMEffect, rolFlags], by lift_closed, by lift_params,
    by lift_components [rolMClEffect_components]⟩

theorem rolMClEffect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (rolMClEffect p len 32 am) (([.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal rolMClEffect_local32, by lift_reads [rolMClEffect, rolMEffect, rolFlags], by lift_closed, by lift_params,
    by lift_components [rolMClEffect_components]⟩

theorem rolMClEffect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (rolMClEffect p len 64 am) (([.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal rolMClEffect_local64, by lift_reads [rolMClEffect, rolMEffect, rolFlags], by lift_closed, by lift_params,
    by lift_components [rolMClEffect_components]⟩

theorem rolMEffect8_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) :
    EffectFootprint (σ := σ) p (rolMEffect p len 8 am c) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal rolMEffect_local8, by lift_reads [rolMEffect, rolFlags], by lift_closed, by lift_params,
    by lift_components [rolMEffect_components]⟩

theorem rolMEffect8_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (rolMEffect p len 8 am c) f := by
  lift_fresh [rolMEffect, rolFlags]

theorem rolMClEffect8_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (rolMClEffect p len 8 am) (([.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal rolMClEffect_local8, by lift_reads [rolMClEffect, rolMEffect, rolFlags], by lift_closed, by lift_params,
    by lift_components [rolMClEffect_components]⟩

end X86Proofs.Lift
