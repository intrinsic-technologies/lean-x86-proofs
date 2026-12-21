import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Sal.Generated.Cl.Triple
import X86Proofs.Instructions.Sal.Generated.M.Triple
import X86Proofs.Instructions.Sal.Generated.M8.Triple
import X86Proofs.Instructions.Sal.Generated.M8Cl.Triple
import X86Proofs.Instructions.Sal.Generated.MCl.Triple
import X86Proofs.Instructions.Sal.Generated.R.Triple
import X86Proofs.Instructions.Sal.Generated.R8.Triple
import X86Proofs.Instructions.Sal.Generated.R8Cl.Triple
import X86Proofs.Instructions.Shl.Operation

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem salR16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) :
    EffectFootprint (σ := σ) p (salR16Effect p len dst c) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal salR16Effect_local, by lift_reads [salR16Effect, shlFlags], by lift_closed, by lift_params,
    by lift_components [salR16Effect_components]⟩

theorem salR16Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (salR16Effect p len dst c) f := by
  lift_fresh [salR16Effect, shlFlags]

theorem salR32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) :
    EffectFootprint (σ := σ) p (salR32Effect p len dst c) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal salR32Effect_local, by lift_reads [salR32Effect, shlFlags], by lift_closed, by lift_params,
    by lift_components [salR32Effect_components]⟩

theorem salR32Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (salR32Effect p len dst c) f := by
  lift_fresh [salR32Effect, shlFlags]

theorem salR64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) :
    EffectFootprint (σ := σ) p (salR64Effect p len dst c) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal salR64Effect_local, by lift_reads [salR64Effect, shlFlags], by lift_closed, by lift_params,
    by lift_components [salR64Effect_components]⟩

theorem salR64Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (salR64Effect p len dst c) f := by
  lift_fresh [salR64Effect, shlFlags]

theorem salR16ClEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (salR16ClEffect p len dst) ([.gpr dst, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal salR16ClEffect_local, by lift_reads [salR16ClEffect, salR16Effect, shlFlags], by lift_closed, by lift_params,
    by lift_components [salR16ClEffect_components]⟩

theorem salR32ClEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (salR32ClEffect p len dst) ([.gpr dst, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal salR32ClEffect_local, by lift_reads [salR32ClEffect, salR32Effect, shlFlags], by lift_closed, by lift_params,
    by lift_components [salR32ClEffect_components]⟩

theorem salR64ClEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (salR64ClEffect p len dst) ([.gpr dst, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal salR64ClEffect_local, by lift_reads [salR64ClEffect, salR64Effect, shlFlags], by lift_closed, by lift_params,
    by lift_components [salR64ClEffect_components]⟩

theorem salR8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) :
    EffectFootprint (σ := σ) p (salR8Effect p len dst c) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal salR8Effect_local, by lift_reads [salR8Effect, shlFlags], by lift_closed, by lift_params,
    by lift_components [salR8Effect_components]⟩

theorem salR8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (salR8Effect p len dst c) f := by
  lift_fresh [salR8Effect, shlFlags]

theorem salR8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) :
    EffectFootprint (σ := σ) p (salR8NoRexEffect p len dst c) ([.gpr (byteRegGpr dst), .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨.ofLocal salR8NoRexEffect_local, by lift_reads [salR8NoRexEffect, shlFlags], by lift_closed, by lift_params,
    by lift_components [salR8NoRexEffect_components]⟩

theorem salR8NoRexEffect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (salR8NoRexEffect p len dst c) f := by
  lift_fresh [salR8NoRexEffect, shlFlags]

theorem salR8ClEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (salR8ClEffect p len dst) ([.gpr dst, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal salR8ClEffect_local, by lift_reads [salR8ClEffect, salR8Effect, shlFlags], by lift_closed, by lift_params,
    by lift_components [salR8ClEffect_components]⟩

theorem salR8ClNoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) :
    EffectFootprint (σ := σ) p (salR8ClNoRexEffect p len dst) ([.gpr (byteRegGpr dst), .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨.ofLocal salR8ClNoRexEffect_local, by lift_reads [salR8ClNoRexEffect, salR8NoRexEffect, shlFlags], by lift_closed, by lift_params,
    by lift_components [salR8ClNoRexEffect_components]⟩

theorem salMEffect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) :
    EffectFootprint (σ := σ) p (salMEffect p len 16 am c) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal salMEffect_local16, by lift_reads [salMEffect, shlFlags], by lift_closed, by lift_params,
    by lift_components [salMEffect_components]⟩

theorem salMEffect16_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (salMEffect p len 16 am c) f := by
  lift_fresh [salMEffect, shlFlags]

theorem salMEffect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) :
    EffectFootprint (σ := σ) p (salMEffect p len 32 am c) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal salMEffect_local32, by lift_reads [salMEffect, shlFlags], by lift_closed, by lift_params,
    by lift_components [salMEffect_components]⟩

theorem salMEffect32_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (salMEffect p len 32 am c) f := by
  lift_fresh [salMEffect, shlFlags]

theorem salMEffect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) :
    EffectFootprint (σ := σ) p (salMEffect p len 64 am c) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal salMEffect_local64, by lift_reads [salMEffect, shlFlags], by lift_closed, by lift_params,
    by lift_components [salMEffect_components]⟩

theorem salMEffect64_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (salMEffect p len 64 am c) f := by
  lift_fresh [salMEffect, shlFlags]

theorem salMClEffect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (salMClEffect p len 16 am) (([.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal salMClEffect_local16, by lift_reads [salMClEffect, salMEffect, shlFlags], by lift_closed, by lift_params,
    by lift_components [salMClEffect_components]⟩

theorem salMClEffect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (salMClEffect p len 32 am) (([.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal salMClEffect_local32, by lift_reads [salMClEffect, salMEffect, shlFlags], by lift_closed, by lift_params,
    by lift_components [salMClEffect_components]⟩

theorem salMClEffect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (salMClEffect p len 64 am) (([.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal salMClEffect_local64, by lift_reads [salMClEffect, salMEffect, shlFlags], by lift_closed, by lift_params,
    by lift_components [salMClEffect_components]⟩

theorem salMEffect8_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) :
    EffectFootprint (σ := σ) p (salMEffect p len 8 am c) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal salMEffect_local8, by lift_reads [salMEffect, shlFlags], by lift_closed, by lift_params,
    by lift_components [salMEffect_components]⟩

theorem salMEffect8_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (salMEffect p len 8 am c) f := by
  lift_fresh [salMEffect, shlFlags]

theorem salMClEffect8_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (salMClEffect p len 8 am) (([.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal salMClEffect_local8, by lift_reads [salMClEffect, salMEffect, shlFlags], by lift_closed, by lift_params,
    by lift_components [salMClEffect_components]⟩

end X86Proofs.Lift
