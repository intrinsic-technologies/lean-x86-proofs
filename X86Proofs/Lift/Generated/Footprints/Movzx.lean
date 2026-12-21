import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Movzx.Generated.RM16.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.Movzx.Generated.RR16.Triple
import X86Proofs.Instructions.Movzx.Generated.RR8.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem movzxR16R8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movzxR16R8Effect p len dst src) ([.gpr src, .gpr dst]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movzxR16R8Effect_local, by lift_reads [movzxR16R8Effect], by lift_closed, by lift_params,
    by lift_components [movzxR16R8Effect_components]⟩

theorem movzxR16R8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 3) :
    EffectFootprint (σ := σ) p (movzxR16R8NoRexEffect p len dst src) ([.gpr (byteRegGpr src), .gpr dst]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movzxR16R8NoRexEffect_local, by lift_reads [movzxR16R8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [movzxR16R8NoRexEffect_components]⟩

theorem movzxR32R8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movzxR32R8Effect p len dst src) ([.gpr src]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movzxR32R8Effect_local, by lift_reads [movzxR32R8Effect], by lift_closed, by lift_params,
    by lift_components [movzxR32R8Effect_components]⟩

theorem movzxR32R8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 3) :
    EffectFootprint (σ := σ) p (movzxR32R8NoRexEffect p len dst src) ([.gpr (byteRegGpr src)]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movzxR32R8NoRexEffect_local, by lift_reads [movzxR32R8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [movzxR32R8NoRexEffect_components]⟩

theorem movzxR16M8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movzxR16M8Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movzxR16M8Effect_local, by lift_reads [movzxR16M8Effect], by lift_closed, by lift_params,
    by lift_components [movzxR16M8Effect_components]⟩

theorem movzxR32M8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movzxR32M8Effect p len dst am) (addrRegs am) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movzxR32M8Effect_local, by lift_reads [movzxR32M8Effect], by lift_closed, by lift_params,
    by lift_components [movzxR32M8Effect_components]⟩

theorem movzxR16R16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movzxR16R16Effect p len dst src) ([.gpr src, .gpr dst]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movzxR16R16Effect_local, by lift_reads [movzxR16R16Effect], by lift_closed, by lift_params,
    by lift_components [movzxR16R16Effect_components]⟩

theorem movzxR32R16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movzxR32R16Effect p len dst src) ([.gpr src]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movzxR32R16Effect_local, by lift_reads [movzxR32R16Effect], by lift_closed, by lift_params,
    by lift_components [movzxR32R16Effect_components]⟩

theorem movzxR16M16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movzxR16M16Effect p len dst am) (([.gpr dst] : List Reg) ++ addrRegs am) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movzxR16M16Effect_local, by lift_reads [movzxR16M16Effect], by lift_closed, by lift_params,
    by lift_components [movzxR16M16Effect_components]⟩

theorem movzxR32M16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movzxR32M16Effect p len dst am) (addrRegs am) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movzxR32M16Effect_local, by lift_reads [movzxR32M16Effect], by lift_closed, by lift_params,
    by lift_components [movzxR32M16Effect_components]⟩

end X86Proofs.Lift
