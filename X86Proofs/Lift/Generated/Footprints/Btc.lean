import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Bt.Operation
import X86Proofs.Instructions.Btc.Generated.Imm8.Triple
import X86Proofs.Instructions.Btc.Generated.MImm8.Triple
import X86Proofs.Instructions.Btc.Generated.RR.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem btcR16R16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (btcR16R16Effect p len dst src) ([.gpr dst, .gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal btcR16R16Effect_local, by lift_reads [btcR16R16Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btcR16R16Effect_components]⟩

theorem btcR16R16Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := σ) [] (btcR16R16Effect p len dst src) f := by
  lift_fresh [btcR16R16Effect, btFlags]

theorem btcR32R32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (btcR32R32Effect p len dst src) ([.gpr dst, .gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal btcR32R32Effect_local, by lift_reads [btcR32R32Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btcR32R32Effect_components]⟩

theorem btcR32R32Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := σ) [] (btcR32R32Effect p len dst src) f := by
  lift_fresh [btcR32R32Effect, btFlags]

theorem btcR64R64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (btcR64R64Effect p len dst src) ([.gpr dst, .gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal btcR64R64Effect_local, by lift_reads [btcR64R64Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btcR64R64Effect_components]⟩

theorem btcR64R64Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := σ) [] (btcR64R64Effect p len dst src) f := by
  lift_fresh [btcR64R64Effect, btFlags]

theorem btcR16Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (btcR16Imm8Effect p len dst imm) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal btcR16Imm8Effect_local, by lift_reads [btcR16Imm8Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btcR16Imm8Effect_components]⟩

theorem btcR16Imm8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := σ) [] (btcR16Imm8Effect p len dst imm) f := by
  lift_fresh [btcR16Imm8Effect, btFlags]

theorem btcR32Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (btcR32Imm8Effect p len dst imm) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal btcR32Imm8Effect_local, by lift_reads [btcR32Imm8Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btcR32Imm8Effect_components]⟩

theorem btcR32Imm8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := σ) [] (btcR32Imm8Effect p len dst imm) f := by
  lift_fresh [btcR32Imm8Effect, btFlags]

theorem btcR64Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (btcR64Imm8Effect p len dst imm) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal btcR64Imm8Effect_local, by lift_reads [btcR64Imm8Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btcR64Imm8Effect_components]⟩

theorem btcR64Imm8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := σ) [] (btcR64Imm8Effect p len dst imm) f := by
  lift_fresh [btcR64Imm8Effect, btFlags]

theorem btcM16Imm8Effect_footprint (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := Ram) p (btcM16Imm8Effect p len am imm) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal btcM16Imm8Effect_local, by lift_reads [btcM16Imm8Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btcM16Imm8Effect_components]⟩

theorem btcM16Imm8Effect_fresh (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := Ram) [] (btcM16Imm8Effect p len am imm) f := by
  lift_fresh [btcM16Imm8Effect, btFlags]

theorem btcM32Imm8Effect_footprint (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := Ram) p (btcM32Imm8Effect p len am imm) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal btcM32Imm8Effect_local, by lift_reads [btcM32Imm8Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btcM32Imm8Effect_components]⟩

theorem btcM32Imm8Effect_fresh (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := Ram) [] (btcM32Imm8Effect p len am imm) f := by
  lift_fresh [btcM32Imm8Effect, btFlags]

theorem btcM64Imm8Effect_footprint (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := Ram) p (btcM64Imm8Effect p len am imm) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal btcM64Imm8Effect_local, by lift_reads [btcM64Imm8Effect, btFlags], by lift_closed, by lift_params,
    by lift_components [btcM64Imm8Effect_components]⟩

theorem btcM64Imm8Effect_fresh (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) :
    ∀ f ∈ ([.CF] : List StatusFlag),
      FlagFresh (σ := Ram) [] (btcM64Imm8Effect p len am imm) f := by
  lift_fresh [btcM64Imm8Effect, btFlags]

end X86Proofs.Lift
