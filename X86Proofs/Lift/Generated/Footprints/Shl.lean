import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Shl.Generated.Cl.Triple
import X86Proofs.Instructions.Shl.Generated.M.Triple
import X86Proofs.Instructions.Shl.Generated.M8.Triple
import X86Proofs.Instructions.Shl.Generated.M8Cl.Triple
import X86Proofs.Instructions.Shl.Generated.MCl.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple
import X86Proofs.Instructions.Shl.Generated.R8.Triple
import X86Proofs.Instructions.Shl.Generated.R8Cl.Triple
import X86Proofs.Instructions.Shl.Operation

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem shlR16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) :
    EffectFootprint (σ := σ) p (shlR16Effect p len dst c) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal shlR16Effect_local, by lift_reads [shlR16Effect, shlFlags], by lift_closed, by lift_params,
    by lift_components [shlR16Effect_components]⟩

theorem shlR16Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (shlR16Effect p len dst c) f := by
  lift_fresh [shlR16Effect, shlFlags]

theorem shlR32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) :
    EffectFootprint (σ := σ) p (shlR32Effect p len dst c) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal shlR32Effect_local, by lift_reads [shlR32Effect, shlFlags], by lift_closed, by lift_params,
    by lift_components [shlR32Effect_components]⟩

theorem shlR32Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (shlR32Effect p len dst c) f := by
  lift_fresh [shlR32Effect, shlFlags]

theorem shlR64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) :
    EffectFootprint (σ := σ) p (shlR64Effect p len dst c) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal shlR64Effect_local, by lift_reads [shlR64Effect, shlFlags], by lift_closed, by lift_params,
    by lift_components [shlR64Effect_components]⟩

theorem shlR64Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (shlR64Effect p len dst c) f := by
  lift_fresh [shlR64Effect, shlFlags]

theorem shlR16ClEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (shlR16ClEffect p len dst) ([.gpr dst, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal shlR16ClEffect_local, by lift_reads [shlR16ClEffect, shlR16Effect, shlFlags], by lift_closed, by lift_params,
    by lift_components [shlR16ClEffect_components]⟩

theorem shlR32ClEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (shlR32ClEffect p len dst) ([.gpr dst, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal shlR32ClEffect_local, by lift_reads [shlR32ClEffect, shlR32Effect, shlFlags], by lift_closed, by lift_params,
    by lift_components [shlR32ClEffect_components]⟩

theorem shlR64ClEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (shlR64ClEffect p len dst) ([.gpr dst, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal shlR64ClEffect_local, by lift_reads [shlR64ClEffect, shlR64Effect, shlFlags], by lift_closed, by lift_params,
    by lift_components [shlR64ClEffect_components]⟩

theorem shlR8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) :
    EffectFootprint (σ := σ) p (shlR8Effect p len dst c) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal shlR8Effect_local, by lift_reads [shlR8Effect, shlFlags], by lift_closed, by lift_params,
    by lift_components [shlR8Effect_components]⟩

theorem shlR8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (shlR8Effect p len dst c) f := by
  lift_fresh [shlR8Effect, shlFlags]

theorem shlR8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) :
    EffectFootprint (σ := σ) p (shlR8NoRexEffect p len dst c) ([.gpr (byteRegGpr dst), .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨.ofLocal shlR8NoRexEffect_local, by lift_reads [shlR8NoRexEffect, shlFlags], by lift_closed, by lift_params,
    by lift_components [shlR8NoRexEffect_components]⟩

theorem shlR8NoRexEffect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (shlR8NoRexEffect p len dst c) f := by
  lift_fresh [shlR8NoRexEffect, shlFlags]

theorem shlR8ClEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (shlR8ClEffect p len dst) ([.gpr dst, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal shlR8ClEffect_local, by lift_reads [shlR8ClEffect, shlR8Effect, shlFlags], by lift_closed, by lift_params,
    by lift_components [shlR8ClEffect_components]⟩

theorem shlR8ClNoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) :
    EffectFootprint (σ := σ) p (shlR8ClNoRexEffect p len dst) ([.gpr (byteRegGpr dst), .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨.ofLocal shlR8ClNoRexEffect_local, by lift_reads [shlR8ClNoRexEffect, shlR8NoRexEffect, shlFlags], by lift_closed, by lift_params,
    by lift_components [shlR8ClNoRexEffect_components]⟩

theorem shlMEffect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) :
    EffectFootprint (σ := σ) p (shlMEffect p len 16 am c) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal shlMEffect_local16, by lift_reads [shlMEffect, shlFlags], by lift_closed, by lift_params,
    by lift_components [shlMEffect_components]⟩

theorem shlMEffect16_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (shlMEffect p len 16 am c) f := by
  lift_fresh [shlMEffect, shlFlags]

theorem shlMEffect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) :
    EffectFootprint (σ := σ) p (shlMEffect p len 32 am c) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal shlMEffect_local32, by lift_reads [shlMEffect, shlFlags], by lift_closed, by lift_params,
    by lift_components [shlMEffect_components]⟩

theorem shlMEffect32_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (shlMEffect p len 32 am c) f := by
  lift_fresh [shlMEffect, shlFlags]

theorem shlMEffect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) :
    EffectFootprint (σ := σ) p (shlMEffect p len 64 am c) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal shlMEffect_local64, by lift_reads [shlMEffect, shlFlags], by lift_closed, by lift_params,
    by lift_components [shlMEffect_components]⟩

theorem shlMEffect64_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (shlMEffect p len 64 am c) f := by
  lift_fresh [shlMEffect, shlFlags]

theorem shlMClEffect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (shlMClEffect p len 16 am) (([.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal shlMClEffect_local16, by lift_reads [shlMClEffect, shlMEffect, shlFlags], by lift_closed, by lift_params,
    by lift_components [shlMClEffect_components]⟩

theorem shlMClEffect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (shlMClEffect p len 32 am) (([.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal shlMClEffect_local32, by lift_reads [shlMClEffect, shlMEffect, shlFlags], by lift_closed, by lift_params,
    by lift_components [shlMClEffect_components]⟩

theorem shlMClEffect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (shlMClEffect p len 64 am) (([.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal shlMClEffect_local64, by lift_reads [shlMClEffect, shlMEffect, shlFlags], by lift_closed, by lift_params,
    by lift_components [shlMClEffect_components]⟩

theorem shlMEffect8_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) :
    EffectFootprint (σ := σ) p (shlMEffect p len 8 am c) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal shlMEffect_local8, by lift_reads [shlMEffect, shlFlags], by lift_closed, by lift_params,
    by lift_components [shlMEffect_components]⟩

theorem shlMEffect8_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (shlMEffect p len 8 am c) f := by
  lift_fresh [shlMEffect, shlFlags]

theorem shlMClEffect8_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (shlMClEffect p len 8 am) (([.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal shlMClEffect_local8, by lift_reads [shlMClEffect, shlMEffect, shlFlags], by lift_closed, by lift_params,
    by lift_components [shlMClEffect_components]⟩

end X86Proofs.Lift
