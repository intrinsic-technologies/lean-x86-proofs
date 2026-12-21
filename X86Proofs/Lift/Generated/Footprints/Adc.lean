import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Adc.Generated.AccImm32.Triple
import X86Proofs.Instructions.Adc.Generated.AccImm8.Triple
import X86Proofs.Instructions.Adc.Generated.Imm32.Triple
import X86Proofs.Instructions.Adc.Generated.Imm8.Triple
import X86Proofs.Instructions.Adc.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Adc.Generated.M8Imm8Lock.Triple
import X86Proofs.Instructions.Adc.Generated.M8R8.Triple
import X86Proofs.Instructions.Adc.Generated.M8R8Lock.Triple
import X86Proofs.Instructions.Adc.Generated.MImm32.Triple
import X86Proofs.Instructions.Adc.Generated.MImm32Lock.Triple
import X86Proofs.Instructions.Adc.Generated.MImm8.Triple
import X86Proofs.Instructions.Adc.Generated.MImm8Lock.Triple
import X86Proofs.Instructions.Adc.Generated.MR.Triple
import X86Proofs.Instructions.Adc.Generated.MRLock.Triple
import X86Proofs.Instructions.Adc.Generated.R8.Triple
import X86Proofs.Instructions.Adc.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Adc.Generated.R8M8.Triple
import X86Proofs.Instructions.Adc.Generated.R8Rev.Triple
import X86Proofs.Instructions.Adc.Generated.RM.Triple
import X86Proofs.Instructions.Adc.Generated.RR.Triple
import X86Proofs.Instructions.Adc.Generated.Rev.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Lift.IR
import X86Proofs.Lift.Lemma.Lockstep

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem adcR16R16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcR16R16Effect p len dst src)) ([.gpr dst, .gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg dst, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcR16R16Effect_local, by lift_reads [adcR16R16Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcR16R16Effect_components]⟩

theorem adcR16R16Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcR16R16Effect p len dst src)) f := by
  lift_fresh [adcR16R16Effect, atFlags]

theorem adcR32R32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcR32R32Effect p len dst src)) ([.gpr dst, .gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg dst, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcR32R32Effect_local, by lift_reads [adcR32R32Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcR32R32Effect_components]⟩

theorem adcR32R32Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcR32R32Effect p len dst src)) f := by
  lift_fresh [adcR32R32Effect, atFlags]

theorem adcR64R64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcR64R64Effect p dst src)) ([.gpr dst, .gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg dst, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcR64R64Effect_local, by lift_reads [adcR64R64Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcR64R64Effect_components]⟩

theorem adcR64R64Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcR64R64Effect p dst src)) f := by
  lift_fresh [adcR64R64Effect, atFlags]

theorem adcR8R8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcR8R8Effect p len dst src)) ([.gpr dst, .gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg dst, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcR8R8Effect_local, by lift_reads [adcR8R8Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcR8R8Effect_components]⟩

theorem adcR8R8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcR8R8Effect p len dst src)) f := by
  lift_fresh [adcR8R8Effect, atFlags]

theorem adcR8R8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcR8R8NoRexEffect p len dst src)) ([.gpr (byteRegGpr dst), .gpr (byteRegGpr src), .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcR8R8NoRexEffect_local, by lift_reads [adcR8R8NoRexEffect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcR8R8NoRexEffect_components]⟩

theorem adcR8R8NoRexEffect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcR8R8NoRexEffect p len dst src)) f := by
  lift_fresh [adcR8R8NoRexEffect, atFlags]

theorem adcR16Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcR16Imm8Effect p len dst imm)) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg dst, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcR16Imm8Effect_local, by lift_reads [adcR16Imm8Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcR16Imm8Effect_components]⟩

theorem adcR16Imm8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcR16Imm8Effect p len dst imm)) f := by
  lift_fresh [adcR16Imm8Effect, atFlags]

theorem adcR32Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcR32Imm8Effect p len dst imm)) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg dst, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcR32Imm8Effect_local, by lift_reads [adcR32Imm8Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcR32Imm8Effect_components]⟩

theorem adcR32Imm8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcR32Imm8Effect p len dst imm)) f := by
  lift_fresh [adcR32Imm8Effect, atFlags]

theorem adcR64Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcR64Imm8Effect p dst imm)) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg dst, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcR64Imm8Effect_local, by lift_reads [adcR64Imm8Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcR64Imm8Effect_components]⟩

theorem adcR64Imm8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcR64Imm8Effect p dst imm)) f := by
  lift_fresh [adcR64Imm8Effect, atFlags]

theorem adcR16Imm16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcR16Imm16Effect p len dst imm)) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg dst, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcR16Imm16Effect_local, by lift_reads [adcR16Imm16Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcR16Imm16Effect_components]⟩

theorem adcR16Imm16Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcR16Imm16Effect p len dst imm)) f := by
  lift_fresh [adcR16Imm16Effect, atFlags]

theorem adcR32Imm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcR32Imm32Effect p len dst imm)) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg dst, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcR32Imm32Effect_local, by lift_reads [adcR32Imm32Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcR32Imm32Effect_components]⟩

theorem adcR32Imm32Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcR32Imm32Effect p len dst imm)) f := by
  lift_fresh [adcR32Imm32Effect, atFlags]

theorem adcR64Imm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcR64Imm32Effect p dst imm)) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg dst, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcR64Imm32Effect_local, by lift_reads [adcR64Imm32Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcR64Imm32Effect_components]⟩

theorem adcR64Imm32Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcR64Imm32Effect p dst imm)) f := by
  lift_fresh [adcR64Imm32Effect, atFlags]

theorem adcR8Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcR8Imm8Effect p len dst imm)) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg dst, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcR8Imm8Effect_local, by lift_reads [adcR8Imm8Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcR8Imm8Effect_components]⟩

theorem adcR8Imm8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcR8Imm8Effect p len dst imm)) f := by
  lift_fresh [adcR8Imm8Effect, atFlags]

theorem adcR8Imm8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcR8Imm8NoRexEffect p len dst imm)) ([.gpr (byteRegGpr dst), .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcR8Imm8NoRexEffect_local, by lift_reads [adcR8Imm8NoRexEffect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcR8Imm8NoRexEffect_components]⟩

theorem adcR8Imm8NoRexEffect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcR8Imm8NoRexEffect p len dst imm)) f := by
  lift_fresh [adcR8Imm8NoRexEffect, atFlags]

theorem adcAlImm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcAlImm8Effect p imm)) ([.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg 0, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcAlImm8Effect_local, by lift_reads [adcAlImm8Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcAlImm8Effect_components]⟩

theorem adcAlImm8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcAlImm8Effect p imm)) f := by
  lift_fresh [adcAlImm8Effect, atFlags]

theorem adcAxImm16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcAxImm16Effect p imm)) ([.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg 0, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcAxImm16Effect_local, by lift_reads [adcAxImm16Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcAxImm16Effect_components]⟩

theorem adcAxImm16Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcAxImm16Effect p imm)) f := by
  lift_fresh [adcAxImm16Effect, atFlags]

theorem adcEaxImm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcEaxImm32Effect p imm)) ([.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg 0, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcEaxImm32Effect_local, by lift_reads [adcEaxImm32Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcEaxImm32Effect_components]⟩

theorem adcEaxImm32Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcEaxImm32Effect p imm)) f := by
  lift_fresh [adcEaxImm32Effect, atFlags]

theorem adcRaxImm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcRaxImm32Effect p imm)) ([.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg 0, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcRaxImm32Effect_local, by lift_reads [adcRaxImm32Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcRaxImm32Effect_components]⟩

theorem adcRaxImm32Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcRaxImm32Effect p imm)) f := by
  lift_fresh [adcRaxImm32Effect, atFlags]

theorem adcR16M16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcR16M16Effect p len dst am)) (([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.reg dst, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcR16M16Effect_local, by lift_reads [adcR16M16Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcR16M16Effect_components]⟩

theorem adcR16M16Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcR16M16Effect p len dst am)) f := by
  lift_fresh [adcR16M16Effect, atFlags]

theorem adcR32M32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcR32M32Effect p len dst am)) (([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.reg dst, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcR32M32Effect_local, by lift_reads [adcR32M32Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcR32M32Effect_components]⟩

theorem adcR32M32Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcR32M32Effect p len dst am)) f := by
  lift_fresh [adcR32M32Effect, atFlags]

theorem adcR64M64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcR64M64Effect p dst am)) (([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.reg dst, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcR64M64Effect_local, by lift_reads [adcR64M64Effect, atFlags, movLoadLen], by lift_closed, by lift_params,
    by lift_components [atFlags, adcR64M64Effect_components]⟩

theorem adcR64M64Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcR64M64Effect p dst am)) f := by
  lift_fresh [adcR64M64Effect, atFlags, movLoadLen]

theorem adcR8M8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcR8M8Effect p len dst am)) (([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.reg dst, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcR8M8Effect_local, by lift_reads [adcR8M8Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcR8M8Effect_components]⟩

theorem adcR8M8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcR8M8Effect p len dst am)) f := by
  lift_fresh [adcR8M8Effect, atFlags]

theorem adcR8M8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcR8M8NoRexEffect p len dst am)) (([.gpr (byteRegGpr dst), .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcR8M8NoRexEffect_local, by lift_reads [adcR8M8NoRexEffect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcR8M8NoRexEffect_components]⟩

theorem adcR8M8NoRexEffect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcR8M8NoRexEffect p len dst am)) f := by
  lift_fresh [adcR8M8NoRexEffect, atFlags]

theorem adcMREffect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcMREffect p len 16 src am)) (([.gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcMREffect_local16, by lift_reads [adcMREffect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcMREffect_components]⟩

theorem adcMREffect16_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcMREffect p len 16 src am)) f := by
  lift_fresh [adcMREffect, atFlags]

theorem adcMREffect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcMREffect p len 32 src am)) (([.gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcMREffect_local32, by lift_reads [adcMREffect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcMREffect_components]⟩

theorem adcMREffect32_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcMREffect p len 32 src am)) f := by
  lift_fresh [adcMREffect, atFlags]

theorem adcMREffect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcMREffect p len 64 src am)) (([.gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcMREffect_local64, by lift_reads [adcMREffect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcMREffect_components]⟩

theorem adcMREffect64_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcMREffect p len 64 src am)) f := by
  lift_fresh [adcMREffect, atFlags]

theorem adcMREffect8_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcMREffect p len 8 src am)) (([.gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcMREffect_local8, by lift_reads [adcMREffect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcMREffect_components]⟩

theorem adcMREffect8_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcMREffect p len 8 src am)) f := by
  lift_fresh [adcMREffect, atFlags]

theorem adcM8R8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcM8R8NoRexEffect p len src am)) (([.gpr (byteRegGpr src), .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcM8R8NoRexEffect_local, by lift_reads [adcM8R8NoRexEffect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcM8R8NoRexEffect_components]⟩

theorem adcM8R8NoRexEffect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcM8R8NoRexEffect p len src am)) f := by
  lift_fresh [adcM8R8NoRexEffect, atFlags]

theorem adcM8Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcM8Imm8Effect p len am imm)) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcM8Imm8Effect_local, by lift_reads [adcM8Imm8Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcM8Imm8Effect_components]⟩

theorem adcM8Imm8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcM8Imm8Effect p len am imm)) f := by
  lift_fresh [adcM8Imm8Effect, atFlags]

theorem adcMImm8Effect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcMImm8Effect p len 16 am imm)) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcMImm8Effect_local16, by lift_reads [adcMImm8Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcMImm8Effect_components]⟩

theorem adcMImm8Effect16_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcMImm8Effect p len 16 am imm)) f := by
  lift_fresh [adcMImm8Effect, atFlags]

theorem adcMImm8Effect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcMImm8Effect p len 32 am imm)) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcMImm8Effect_local32, by lift_reads [adcMImm8Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcMImm8Effect_components]⟩

theorem adcMImm8Effect32_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcMImm8Effect p len 32 am imm)) f := by
  lift_fresh [adcMImm8Effect, atFlags]

theorem adcMImm8Effect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcMImm8Effect p len 64 am imm)) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcMImm8Effect_local64, by lift_reads [adcMImm8Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcMImm8Effect_components]⟩

theorem adcMImm8Effect64_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcMImm8Effect p len 64 am imm)) f := by
  lift_fresh [adcMImm8Effect, atFlags]

theorem adcM16Imm16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcM16Imm16Effect p len am imm)) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcM16Imm16Effect_local, by lift_reads [adcM16Imm16Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcM16Imm16Effect_components]⟩

theorem adcM16Imm16Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcM16Imm16Effect p len am imm)) f := by
  lift_fresh [adcM16Imm16Effect, atFlags]

theorem adcMImm32Effect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcMImm32Effect p len 32 am imm)) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcMImm32Effect_local32, by lift_reads [adcMImm32Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcMImm32Effect_components]⟩

theorem adcMImm32Effect32_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcMImm32Effect p len 32 am imm)) f := by
  lift_fresh [adcMImm32Effect, atFlags]

theorem adcMImm32Effect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (adcMImm32Effect p len 64 am imm)) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => adcMImm32Effect_local64, by lift_reads [adcMImm32Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, adcMImm32Effect_components]⟩

theorem adcMImm32Effect64_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (adcMImm32Effect p len 64 am imm)) f := by
  lift_fresh [adcMImm32Effect, atFlags]

end X86Proofs.Lift
