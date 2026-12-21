import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Inc.Generated.M.Triple
import X86Proofs.Instructions.Inc.Generated.M8.Triple
import X86Proofs.Instructions.Inc.Generated.M8Lock.Triple
import X86Proofs.Instructions.Inc.Generated.MLock.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Inc.Generated.R8.Triple
import X86Proofs.Instructions.Inc.Operation

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem incR16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (incR16Effect p len dst) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal incR16Effect_local, by lift_reads [incR16Effect, incSpec], by lift_closed, by lift_params,
    by lift_components [incR16Effect_components]⟩

theorem incR16Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    ∀ f ∈ ([.PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (incR16Effect p len dst) f := by
  lift_fresh [incR16Effect, incSpec]

theorem incR32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (incR32Effect p len dst) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal incR32Effect_local, by lift_reads [incR32Effect, incSpec], by lift_closed, by lift_params,
    by lift_components [incR32Effect_components]⟩

theorem incR32Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    ∀ f ∈ ([.PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (incR32Effect p len dst) f := by
  lift_fresh [incR32Effect, incSpec]

theorem incR64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (incR64Effect p dst) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal incR64Effect_local, by lift_reads [incR64Effect, incSpec], by lift_closed, by lift_params,
    by lift_components [incR64Effect_components]⟩

theorem incR64Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) :
    ∀ f ∈ ([.PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (incR64Effect p dst) f := by
  lift_fresh [incR64Effect, incSpec]

theorem incR8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (incR8Effect p len dst) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal incR8Effect_local, by lift_reads [incR8Effect, incSpec], by lift_closed, by lift_params,
    by lift_components [incR8Effect_components]⟩

theorem incR8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    ∀ f ∈ ([.PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (incR8Effect p len dst) f := by
  lift_fresh [incR8Effect, incSpec]

theorem incR8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) :
    EffectFootprint (σ := σ) p (incR8NoRexEffect p len dst) ([.gpr (byteRegGpr dst), .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨.ofLocal incR8NoRexEffect_local, by lift_reads [incR8NoRexEffect, incSpec], by lift_closed, by lift_params,
    by lift_components [incR8NoRexEffect_components]⟩

theorem incR8NoRexEffect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) :
    ∀ f ∈ ([.PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (incR8NoRexEffect p len dst) f := by
  lift_fresh [incR8NoRexEffect, incSpec]

theorem incMEffect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (incMEffect p len 16 am) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal incMEffect_local16, by lift_reads [incMEffect, incSpec], by lift_closed, by lift_params,
    by lift_components [incMEffect_components]⟩

theorem incMEffect16_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    ∀ f ∈ ([.PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (incMEffect p len 16 am) f := by
  lift_fresh [incMEffect, incSpec]

theorem incMEffect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (incMEffect p len 32 am) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal incMEffect_local32, by lift_reads [incMEffect, incSpec], by lift_closed, by lift_params,
    by lift_components [incMEffect_components]⟩

theorem incMEffect32_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    ∀ f ∈ ([.PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (incMEffect p len 32 am) f := by
  lift_fresh [incMEffect, incSpec]

theorem incMEffect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (incMEffect p len 64 am) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal incMEffect_local64, by lift_reads [incMEffect, incSpec], by lift_closed, by lift_params,
    by lift_components [incMEffect_components]⟩

theorem incMEffect64_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    ∀ f ∈ ([.PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (incMEffect p len 64 am) f := by
  lift_fresh [incMEffect, incSpec]

theorem incMEffect8_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (incMEffect p len 8 am) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal incMEffect_local8, by lift_reads [incMEffect, incSpec], by lift_closed, by lift_params,
    by lift_components [incMEffect_components]⟩

theorem incMEffect8_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    ∀ f ∈ ([.PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (incMEffect p len 8 am) f := by
  lift_fresh [incMEffect, incSpec]

end X86Proofs.Lift
