import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Sar.Generated.Cl.Triple
import X86Proofs.Instructions.Sar.Generated.M.Triple
import X86Proofs.Instructions.Sar.Generated.M8.Triple
import X86Proofs.Instructions.Sar.Generated.M8Cl.Triple
import X86Proofs.Instructions.Sar.Generated.MCl.Triple
import X86Proofs.Instructions.Sar.Generated.R.Triple
import X86Proofs.Instructions.Sar.Generated.R8.Triple
import X86Proofs.Instructions.Sar.Generated.R8Cl.Triple
import X86Proofs.Instructions.Sar.Operation

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem sarR16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) :
    EffectFootprint (σ := σ) p (sarR16Effect p len dst c) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal sarR16Effect_local, by lift_reads [sarR16Effect, sarFlags], by lift_closed, by lift_params,
    by lift_components [sarR16Effect_components]⟩

theorem sarR16Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (sarR16Effect p len dst c) f := by
  lift_fresh [sarR16Effect, sarFlags]

theorem sarR32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) :
    EffectFootprint (σ := σ) p (sarR32Effect p len dst c) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal sarR32Effect_local, by lift_reads [sarR32Effect, sarFlags], by lift_closed, by lift_params,
    by lift_components [sarR32Effect_components]⟩

theorem sarR32Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (sarR32Effect p len dst c) f := by
  lift_fresh [sarR32Effect, sarFlags]

theorem sarR64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) :
    EffectFootprint (σ := σ) p (sarR64Effect p len dst c) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal sarR64Effect_local, by lift_reads [sarR64Effect, sarFlags], by lift_closed, by lift_params,
    by lift_components [sarR64Effect_components]⟩

theorem sarR64Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (sarR64Effect p len dst c) f := by
  lift_fresh [sarR64Effect, sarFlags]

theorem sarR16ClEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (sarR16ClEffect p len dst) ([.gpr dst, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal sarR16ClEffect_local, by lift_reads [sarR16ClEffect, sarR16Effect, sarFlags], by lift_closed, by lift_params,
    by lift_components [sarR16ClEffect_components]⟩

theorem sarR32ClEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (sarR32ClEffect p len dst) ([.gpr dst, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal sarR32ClEffect_local, by lift_reads [sarR32ClEffect, sarR32Effect, sarFlags], by lift_closed, by lift_params,
    by lift_components [sarR32ClEffect_components]⟩

theorem sarR64ClEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (sarR64ClEffect p len dst) ([.gpr dst, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal sarR64ClEffect_local, by lift_reads [sarR64ClEffect, sarR64Effect, sarFlags], by lift_closed, by lift_params,
    by lift_components [sarR64ClEffect_components]⟩

theorem sarR8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) :
    EffectFootprint (σ := σ) p (sarR8Effect p len dst c) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal sarR8Effect_local, by lift_reads [sarR8Effect, sarFlags], by lift_closed, by lift_params,
    by lift_components [sarR8Effect_components]⟩

theorem sarR8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (sarR8Effect p len dst c) f := by
  lift_fresh [sarR8Effect, sarFlags]

theorem sarR8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) :
    EffectFootprint (σ := σ) p (sarR8NoRexEffect p len dst c) ([.gpr (byteRegGpr dst), .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨.ofLocal sarR8NoRexEffect_local, by lift_reads [sarR8NoRexEffect, sarFlags], by lift_closed, by lift_params,
    by lift_components [sarR8NoRexEffect_components]⟩

theorem sarR8NoRexEffect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (sarR8NoRexEffect p len dst c) f := by
  lift_fresh [sarR8NoRexEffect, sarFlags]

theorem sarR8ClEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (sarR8ClEffect p len dst) ([.gpr dst, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal sarR8ClEffect_local, by lift_reads [sarR8ClEffect, sarR8Effect, sarFlags], by lift_closed, by lift_params,
    by lift_components [sarR8ClEffect_components]⟩

theorem sarR8ClNoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) :
    EffectFootprint (σ := σ) p (sarR8ClNoRexEffect p len dst) ([.gpr (byteRegGpr dst), .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨.ofLocal sarR8ClNoRexEffect_local, by lift_reads [sarR8ClNoRexEffect, sarR8NoRexEffect, sarFlags], by lift_closed, by lift_params,
    by lift_components [sarR8ClNoRexEffect_components]⟩

theorem sarMEffect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) :
    EffectFootprint (σ := σ) p (sarMEffect p len 16 am c) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal sarMEffect_local16, by lift_reads [sarMEffect, sarFlags], by lift_closed, by lift_params,
    by lift_components [sarMEffect_components]⟩

theorem sarMEffect16_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (sarMEffect p len 16 am c) f := by
  lift_fresh [sarMEffect, sarFlags]

theorem sarMEffect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) :
    EffectFootprint (σ := σ) p (sarMEffect p len 32 am c) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal sarMEffect_local32, by lift_reads [sarMEffect, sarFlags], by lift_closed, by lift_params,
    by lift_components [sarMEffect_components]⟩

theorem sarMEffect32_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (sarMEffect p len 32 am c) f := by
  lift_fresh [sarMEffect, sarFlags]

theorem sarMEffect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) :
    EffectFootprint (σ := σ) p (sarMEffect p len 64 am c) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal sarMEffect_local64, by lift_reads [sarMEffect, sarFlags], by lift_closed, by lift_params,
    by lift_components [sarMEffect_components]⟩

theorem sarMEffect64_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (sarMEffect p len 64 am c) f := by
  lift_fresh [sarMEffect, sarFlags]

theorem sarMClEffect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (sarMClEffect p len 16 am) (([.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal sarMClEffect_local16, by lift_reads [sarMClEffect, sarMEffect, sarFlags], by lift_closed, by lift_params,
    by lift_components [sarMClEffect_components]⟩

theorem sarMClEffect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (sarMClEffect p len 32 am) (([.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal sarMClEffect_local32, by lift_reads [sarMClEffect, sarMEffect, sarFlags], by lift_closed, by lift_params,
    by lift_components [sarMClEffect_components]⟩

theorem sarMClEffect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (sarMClEffect p len 64 am) (([.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal sarMClEffect_local64, by lift_reads [sarMClEffect, sarMEffect, sarFlags], by lift_closed, by lift_params,
    by lift_components [sarMClEffect_components]⟩

theorem sarMEffect8_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) :
    EffectFootprint (σ := σ) p (sarMEffect p len 8 am c) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal sarMEffect_local8, by lift_reads [sarMEffect, sarFlags], by lift_closed, by lift_params,
    by lift_components [sarMEffect_components]⟩

theorem sarMEffect8_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (hc : c ≠ 0) :
    ∀ f ∈ ([.CF, .PF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (sarMEffect p len 8 am c) f := by
  lift_fresh [sarMEffect, sarFlags]

theorem sarMClEffect8_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (sarMClEffect p len 8 am) (([.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal sarMClEffect_local8, by lift_reads [sarMClEffect, sarMEffect, sarFlags], by lift_closed, by lift_params,
    by lift_components [sarMClEffect_components]⟩

end X86Proofs.Lift
