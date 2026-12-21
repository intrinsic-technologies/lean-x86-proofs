import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Movsx.Generated.RM16.Triple
import X86Proofs.Instructions.Movsx.Generated.RM8.Triple
import X86Proofs.Instructions.Movsx.Generated.RR16.Triple
import X86Proofs.Instructions.Movsx.Generated.RR8.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem movsxR16R8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movsxR16R8Effect p len dst src) ([.gpr src, .gpr dst]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movsxR16R8Effect_local, by lift_reads [movsxR16R8Effect], by lift_closed, by lift_params,
    by lift_components [movsxR16R8Effect_components]⟩

theorem movsxR16R8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 3) :
    EffectFootprint (σ := σ) p (movsxR16R8NoRexEffect p len dst src) ([.gpr (byteRegGpr src), .gpr dst]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movsxR16R8NoRexEffect_local, by lift_reads [movsxR16R8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [movsxR16R8NoRexEffect_components]⟩

theorem movsxR32R8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movsxR32R8Effect p len dst src) ([.gpr src]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movsxR32R8Effect_local, by lift_reads [movsxR32R8Effect], by lift_closed, by lift_params,
    by lift_components [movsxR32R8Effect_components]⟩

theorem movsxR32R8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 3) :
    EffectFootprint (σ := σ) p (movsxR32R8NoRexEffect p len dst src) ([.gpr (byteRegGpr src)]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movsxR32R8NoRexEffect_local, by lift_reads [movsxR32R8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [movsxR32R8NoRexEffect_components]⟩

theorem movsxR64R8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movsxR64R8Effect p len dst src) ([.gpr src]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movsxR64R8Effect_local, by lift_reads [movsxR64R8Effect], by lift_closed, by lift_params,
    by lift_components [movsxR64R8Effect_components]⟩

theorem movsxR16M8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movsxR16M8Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movsxR16M8Effect_local, by lift_reads [movsxR16M8Effect], by lift_closed, by lift_params,
    by lift_components [movsxR16M8Effect_components]⟩

theorem movsxR32M8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movsxR32M8Effect p len dst am) (addrRegs am) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movsxR32M8Effect_local, by lift_reads [movsxR32M8Effect], by lift_closed, by lift_params,
    by lift_components [movsxR32M8Effect_components]⟩

theorem movsxR64M8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movsxR64M8Effect p len dst am) (addrRegs am) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movsxR64M8Effect_local, by lift_reads [movsxR64M8Effect], by lift_closed, by lift_params,
    by lift_components [movsxR64M8Effect_components]⟩

theorem movsxR16R16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movsxR16R16Effect p len dst src) ([.gpr src, .gpr dst]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movsxR16R16Effect_local, by lift_reads [movsxR16R16Effect], by lift_closed, by lift_params,
    by lift_components [movsxR16R16Effect_components]⟩

theorem movsxR32R16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movsxR32R16Effect p len dst src) ([.gpr src]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movsxR32R16Effect_local, by lift_reads [movsxR32R16Effect], by lift_closed, by lift_params,
    by lift_components [movsxR32R16Effect_components]⟩

theorem movsxR64R16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movsxR64R16Effect p len dst src) ([.gpr src]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movsxR64R16Effect_local, by lift_reads [movsxR64R16Effect], by lift_closed, by lift_params,
    by lift_components [movsxR64R16Effect_components]⟩

theorem movsxR16M16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movsxR16M16Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movsxR16M16Effect_local, by lift_reads [movsxR16M16Effect], by lift_closed, by lift_params,
    by lift_components [movsxR16M16Effect_components]⟩

theorem movsxR32M16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movsxR32M16Effect p len dst am) (addrRegs am) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movsxR32M16Effect_local, by lift_reads [movsxR32M16Effect], by lift_closed, by lift_params,
    by lift_components [movsxR32M16Effect_components]⟩

theorem movsxR64M16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movsxR64M16Effect p len dst am) (addrRegs am) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movsxR64M16Effect_local, by lift_reads [movsxR64M16Effect], by lift_closed, by lift_params,
    by lift_components [movsxR64M16Effect_components]⟩

end X86Proofs.Lift
