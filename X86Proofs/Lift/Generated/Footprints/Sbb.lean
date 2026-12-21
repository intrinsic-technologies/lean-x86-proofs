import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Sbb.Generated.AccImm32.Triple
import X86Proofs.Instructions.Sbb.Generated.AccImm8.Triple
import X86Proofs.Instructions.Sbb.Generated.Imm32.Triple
import X86Proofs.Instructions.Sbb.Generated.Imm8.Triple
import X86Proofs.Instructions.Sbb.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Sbb.Generated.M8Imm8Lock.Triple
import X86Proofs.Instructions.Sbb.Generated.M8R8.Triple
import X86Proofs.Instructions.Sbb.Generated.M8R8Lock.Triple
import X86Proofs.Instructions.Sbb.Generated.MImm32.Triple
import X86Proofs.Instructions.Sbb.Generated.MImm32Lock.Triple
import X86Proofs.Instructions.Sbb.Generated.MImm8.Triple
import X86Proofs.Instructions.Sbb.Generated.MImm8Lock.Triple
import X86Proofs.Instructions.Sbb.Generated.MR.Triple
import X86Proofs.Instructions.Sbb.Generated.MRLock.Triple
import X86Proofs.Instructions.Sbb.Generated.R8.Triple
import X86Proofs.Instructions.Sbb.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Sbb.Generated.R8M8.Triple
import X86Proofs.Instructions.Sbb.Generated.R8Rev.Triple
import X86Proofs.Instructions.Sbb.Generated.RM.Triple
import X86Proofs.Instructions.Sbb.Generated.RR.Triple
import X86Proofs.Instructions.Sbb.Generated.Rev.Triple
import X86Proofs.Lift.IR
import X86Proofs.Lift.Lemma.Lockstep

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem sbbR16R16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbR16R16Effect p len dst src)) ([.gpr dst, .gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg dst, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbR16R16Effect_local, by lift_reads [sbbR16R16Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbR16R16Effect_components]⟩

theorem sbbR16R16Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbR16R16Effect p len dst src)) f := by
  lift_fresh [sbbR16R16Effect, atFlags]

theorem sbbR32R32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbR32R32Effect p len dst src)) ([.gpr dst, .gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg dst, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbR32R32Effect_local, by lift_reads [sbbR32R32Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbR32R32Effect_components]⟩

theorem sbbR32R32Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbR32R32Effect p len dst src)) f := by
  lift_fresh [sbbR32R32Effect, atFlags]

theorem sbbR64R64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbR64R64Effect p dst src)) ([.gpr dst, .gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg dst, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbR64R64Effect_local, by lift_reads [sbbR64R64Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbR64R64Effect_components]⟩

theorem sbbR64R64Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbR64R64Effect p dst src)) f := by
  lift_fresh [sbbR64R64Effect, atFlags]

theorem sbbR8R8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbR8R8Effect p len dst src)) ([.gpr dst, .gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg dst, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbR8R8Effect_local, by lift_reads [sbbR8R8Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbR8R8Effect_components]⟩

theorem sbbR8R8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbR8R8Effect p len dst src)) f := by
  lift_fresh [sbbR8R8Effect, atFlags]

theorem sbbR8R8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbR8R8NoRexEffect p len dst src)) ([.gpr (byteRegGpr dst), .gpr (byteRegGpr src), .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbR8R8NoRexEffect_local, by lift_reads [sbbR8R8NoRexEffect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbR8R8NoRexEffect_components]⟩

theorem sbbR8R8NoRexEffect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbR8R8NoRexEffect p len dst src)) f := by
  lift_fresh [sbbR8R8NoRexEffect, atFlags]

theorem sbbR16Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbR16Imm8Effect p len dst imm)) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg dst, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbR16Imm8Effect_local, by lift_reads [sbbR16Imm8Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbR16Imm8Effect_components]⟩

theorem sbbR16Imm8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbR16Imm8Effect p len dst imm)) f := by
  lift_fresh [sbbR16Imm8Effect, atFlags]

theorem sbbR32Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbR32Imm8Effect p len dst imm)) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg dst, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbR32Imm8Effect_local, by lift_reads [sbbR32Imm8Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbR32Imm8Effect_components]⟩

theorem sbbR32Imm8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbR32Imm8Effect p len dst imm)) f := by
  lift_fresh [sbbR32Imm8Effect, atFlags]

theorem sbbR64Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbR64Imm8Effect p dst imm)) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg dst, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbR64Imm8Effect_local, by lift_reads [sbbR64Imm8Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbR64Imm8Effect_components]⟩

theorem sbbR64Imm8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbR64Imm8Effect p dst imm)) f := by
  lift_fresh [sbbR64Imm8Effect, atFlags]

theorem sbbR16Imm16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbR16Imm16Effect p len dst imm)) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg dst, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbR16Imm16Effect_local, by lift_reads [sbbR16Imm16Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbR16Imm16Effect_components]⟩

theorem sbbR16Imm16Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbR16Imm16Effect p len dst imm)) f := by
  lift_fresh [sbbR16Imm16Effect, atFlags]

theorem sbbR32Imm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbR32Imm32Effect p len dst imm)) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg dst, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbR32Imm32Effect_local, by lift_reads [sbbR32Imm32Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbR32Imm32Effect_components]⟩

theorem sbbR32Imm32Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbR32Imm32Effect p len dst imm)) f := by
  lift_fresh [sbbR32Imm32Effect, atFlags]

theorem sbbR64Imm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbR64Imm32Effect p dst imm)) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg dst, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbR64Imm32Effect_local, by lift_reads [sbbR64Imm32Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbR64Imm32Effect_components]⟩

theorem sbbR64Imm32Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbR64Imm32Effect p dst imm)) f := by
  lift_fresh [sbbR64Imm32Effect, atFlags]

theorem sbbR8Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbR8Imm8Effect p len dst imm)) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg dst, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbR8Imm8Effect_local, by lift_reads [sbbR8Imm8Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbR8Imm8Effect_components]⟩

theorem sbbR8Imm8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbR8Imm8Effect p len dst imm)) f := by
  lift_fresh [sbbR8Imm8Effect, atFlags]

theorem sbbR8Imm8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbR8Imm8NoRexEffect p len dst imm)) ([.gpr (byteRegGpr dst), .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbR8Imm8NoRexEffect_local, by lift_reads [sbbR8Imm8NoRexEffect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbR8Imm8NoRexEffect_components]⟩

theorem sbbR8Imm8NoRexEffect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbR8Imm8NoRexEffect p len dst imm)) f := by
  lift_fresh [sbbR8Imm8NoRexEffect, atFlags]

theorem sbbAlImm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbAlImm8Effect p imm)) ([.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg 0, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbAlImm8Effect_local, by lift_reads [sbbAlImm8Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbAlImm8Effect_components]⟩

theorem sbbAlImm8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbAlImm8Effect p imm)) f := by
  lift_fresh [sbbAlImm8Effect, atFlags]

theorem sbbAxImm16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbAxImm16Effect p imm)) ([.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg 0, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbAxImm16Effect_local, by lift_reads [sbbAxImm16Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbAxImm16Effect_components]⟩

theorem sbbAxImm16Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbAxImm16Effect p imm)) f := by
  lift_fresh [sbbAxImm16Effect, atFlags]

theorem sbbEaxImm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbEaxImm32Effect p imm)) ([.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg 0, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbEaxImm32Effect_local, by lift_reads [sbbEaxImm32Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbEaxImm32Effect_components]⟩

theorem sbbEaxImm32Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbEaxImm32Effect p imm)) f := by
  lift_fresh [sbbEaxImm32Effect, atFlags]

theorem sbbRaxImm32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbRaxImm32Effect p imm)) ([.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) [.CF]
      [.reg 0, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbRaxImm32Effect_local, by lift_reads [sbbRaxImm32Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbRaxImm32Effect_components]⟩

theorem sbbRaxImm32Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbRaxImm32Effect p imm)) f := by
  lift_fresh [sbbRaxImm32Effect, atFlags]

theorem sbbR16M16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbR16M16Effect p len dst am)) (([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.reg dst, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbR16M16Effect_local, by lift_reads [sbbR16M16Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbR16M16Effect_components]⟩

theorem sbbR16M16Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbR16M16Effect p len dst am)) f := by
  lift_fresh [sbbR16M16Effect, atFlags]

theorem sbbR32M32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbR32M32Effect p len dst am)) (([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.reg dst, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbR32M32Effect_local, by lift_reads [sbbR32M32Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbR32M32Effect_components]⟩

theorem sbbR32M32Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbR32M32Effect p len dst am)) f := by
  lift_fresh [sbbR32M32Effect, atFlags]

theorem sbbR64M64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbR64M64Effect p dst am)) (([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.reg dst, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbR64M64Effect_local, by lift_reads [sbbR64M64Effect, atFlags, movLoadLen], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbR64M64Effect_components]⟩

theorem sbbR64M64Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbR64M64Effect p dst am)) f := by
  lift_fresh [sbbR64M64Effect, atFlags, movLoadLen]

theorem sbbR8M8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbR8M8Effect p len dst am)) (([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.reg dst, .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbR8M8Effect_local, by lift_reads [sbbR8M8Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbR8M8Effect_components]⟩

theorem sbbR8M8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbR8M8Effect p len dst am)) f := by
  lift_fresh [sbbR8M8Effect, atFlags]

theorem sbbR8M8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbR8M8NoRexEffect p len dst am)) (([.gpr (byteRegGpr dst), .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbR8M8NoRexEffect_local, by lift_reads [sbbR8M8NoRexEffect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbR8M8NoRexEffect_components]⟩

theorem sbbR8M8NoRexEffect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbR8M8NoRexEffect p len dst am)) f := by
  lift_fresh [sbbR8M8NoRexEffect, atFlags]

theorem sbbMREffect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbMREffect p len 16 src am)) (([.gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbMREffect_local16, by lift_reads [sbbMREffect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbMREffect_components]⟩

theorem sbbMREffect16_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbMREffect p len 16 src am)) f := by
  lift_fresh [sbbMREffect, atFlags]

theorem sbbMREffect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbMREffect p len 32 src am)) (([.gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbMREffect_local32, by lift_reads [sbbMREffect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbMREffect_components]⟩

theorem sbbMREffect32_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbMREffect p len 32 src am)) f := by
  lift_fresh [sbbMREffect, atFlags]

theorem sbbMREffect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbMREffect p len 64 src am)) (([.gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbMREffect_local64, by lift_reads [sbbMREffect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbMREffect_components]⟩

theorem sbbMREffect64_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbMREffect p len 64 src am)) f := by
  lift_fresh [sbbMREffect, atFlags]

theorem sbbMREffect8_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbMREffect p len 8 src am)) (([.gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbMREffect_local8, by lift_reads [sbbMREffect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbMREffect_components]⟩

theorem sbbMREffect8_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbMREffect p len 8 src am)) f := by
  lift_fresh [sbbMREffect, atFlags]

theorem sbbM8R8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbM8R8NoRexEffect p len src am)) (([.gpr (byteRegGpr src), .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbM8R8NoRexEffect_local, by lift_reads [sbbM8R8NoRexEffect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbM8R8NoRexEffect_components]⟩

theorem sbbM8R8NoRexEffect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbM8R8NoRexEffect p len src am)) f := by
  lift_fresh [sbbM8R8NoRexEffect, atFlags]

theorem sbbM8Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbM8Imm8Effect p len am imm)) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbM8Imm8Effect_local, by lift_reads [sbbM8Imm8Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbM8Imm8Effect_components]⟩

theorem sbbM8Imm8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbM8Imm8Effect p len am imm)) f := by
  lift_fresh [sbbM8Imm8Effect, atFlags]

theorem sbbMImm8Effect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbMImm8Effect p len 16 am imm)) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbMImm8Effect_local16, by lift_reads [sbbMImm8Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbMImm8Effect_components]⟩

theorem sbbMImm8Effect16_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbMImm8Effect p len 16 am imm)) f := by
  lift_fresh [sbbMImm8Effect, atFlags]

theorem sbbMImm8Effect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbMImm8Effect p len 32 am imm)) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbMImm8Effect_local32, by lift_reads [sbbMImm8Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbMImm8Effect_components]⟩

theorem sbbMImm8Effect32_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbMImm8Effect p len 32 am imm)) f := by
  lift_fresh [sbbMImm8Effect, atFlags]

theorem sbbMImm8Effect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbMImm8Effect p len 64 am imm)) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbMImm8Effect_local64, by lift_reads [sbbMImm8Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbMImm8Effect_components]⟩

theorem sbbMImm8Effect64_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbMImm8Effect p len 64 am imm)) f := by
  lift_fresh [sbbMImm8Effect, atFlags]

theorem sbbM16Imm16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbM16Imm16Effect p len am imm)) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbM16Imm16Effect_local, by lift_reads [sbbM16Imm16Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbM16Imm16Effect_components]⟩

theorem sbbM16Imm16Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbM16Imm16Effect p len am imm)) f := by
  lift_fresh [sbbM16Imm16Effect, atFlags]

theorem sbbMImm32Effect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbMImm32Effect p len 32 am imm)) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbMImm32Effect_local32, by lift_reads [sbbMImm32Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbMImm32Effect_components]⟩

theorem sbbMImm32Effect32_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbMImm32Effect p len 32 am imm)) f := by
  lift_fresh [sbbMImm32Effect, atFlags]

theorem sbbMImm32Effect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) :
    EffectFootprint (σ := σ) p (atFlags StatusFlags.CF (sbbMImm32Effect p len 64 am imm)) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) [.CF]
      [.flags, .rip] :=
  ⟨LocalWith.atFlags carry_congr fun _ => sbbMImm32Effect_local64, by lift_reads [sbbMImm32Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, sbbMImm32Effect_components]⟩

theorem sbbMImm32Effect64_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) :
    ∀ f ∈ ([.CF, .PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [.CF] (atFlags StatusFlags.CF (sbbMImm32Effect p len 64 am imm)) f := by
  lift_fresh [sbbMImm32Effect, atFlags]

end X86Proofs.Lift
