import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Dec.Generated.M.Triple
import X86Proofs.Instructions.Dec.Generated.M8.Triple
import X86Proofs.Instructions.Dec.Generated.M8Lock.Triple
import X86Proofs.Instructions.Dec.Generated.MLock.Triple
import X86Proofs.Instructions.Dec.Generated.R.Triple
import X86Proofs.Instructions.Dec.Generated.R8.Triple
import X86Proofs.Instructions.Dec.Operation

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem decR16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (decR16Effect p len dst) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal decR16Effect_local, by lift_reads [decR16Effect, decSpec], by lift_closed, by lift_params,
    by lift_components [decR16Effect_components]⟩

theorem decR16Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    ∀ f ∈ ([.PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (decR16Effect p len dst) f := by
  lift_fresh [decR16Effect, decSpec]

theorem decR32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (decR32Effect p len dst) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal decR32Effect_local, by lift_reads [decR32Effect, decSpec], by lift_closed, by lift_params,
    by lift_components [decR32Effect_components]⟩

theorem decR32Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    ∀ f ∈ ([.PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (decR32Effect p len dst) f := by
  lift_fresh [decR32Effect, decSpec]

theorem decR64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (decR64Effect p dst) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal decR64Effect_local, by lift_reads [decR64Effect, decSpec], by lift_closed, by lift_params,
    by lift_components [decR64Effect_components]⟩

theorem decR64Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) :
    ∀ f ∈ ([.PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (decR64Effect p dst) f := by
  lift_fresh [decR64Effect, decSpec]

theorem decR8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (decR8Effect p len dst) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal decR8Effect_local, by lift_reads [decR8Effect, decSpec], by lift_closed, by lift_params,
    by lift_components [decR8Effect_components]⟩

theorem decR8Effect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    ∀ f ∈ ([.PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (decR8Effect p len dst) f := by
  lift_fresh [decR8Effect, decSpec]

theorem decR8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) :
    EffectFootprint (σ := σ) p (decR8NoRexEffect p len dst) ([.gpr (byteRegGpr dst), .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) []
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨.ofLocal decR8NoRexEffect_local, by lift_reads [decR8NoRexEffect, decSpec], by lift_closed, by lift_params,
    by lift_components [decR8NoRexEffect_components]⟩

theorem decR8NoRexEffect_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) :
    ∀ f ∈ ([.PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (decR8NoRexEffect p len dst) f := by
  lift_fresh [decR8NoRexEffect, decSpec]

theorem decMEffect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (decMEffect p len 16 am) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal decMEffect_local16, by lift_reads [decMEffect, decSpec], by lift_closed, by lift_params,
    by lift_components [decMEffect_components]⟩

theorem decMEffect16_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    ∀ f ∈ ([.PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (decMEffect p len 16 am) f := by
  lift_fresh [decMEffect, decSpec]

theorem decMEffect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (decMEffect p len 32 am) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal decMEffect_local32, by lift_reads [decMEffect, decSpec], by lift_closed, by lift_params,
    by lift_components [decMEffect_components]⟩

theorem decMEffect32_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    ∀ f ∈ ([.PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (decMEffect p len 32 am) f := by
  lift_fresh [decMEffect, decSpec]

theorem decMEffect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (decMEffect p len 64 am) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal decMEffect_local64, by lift_reads [decMEffect, decSpec], by lift_closed, by lift_params,
    by lift_components [decMEffect_components]⟩

theorem decMEffect64_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    ∀ f ∈ ([.PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (decMEffect p len 64 am) f := by
  lift_fresh [decMEffect, decSpec]

theorem decMEffect8_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (decMEffect p len 8 am) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal decMEffect_local8, by lift_reads [decMEffect, decSpec], by lift_closed, by lift_params,
    by lift_components [decMEffect_components]⟩

theorem decMEffect8_fresh {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    ∀ f ∈ ([.PF, .AF, .ZF, .SF, .OF] : List StatusFlag),
      FlagFresh (σ := σ) [] (decMEffect p len 8 am) f := by
  lift_fresh [decMEffect, decSpec]

end X86Proofs.Lift
