import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Neg.Generated.M.Triple
import X86Proofs.Instructions.Neg.Generated.M8.Triple
import X86Proofs.Instructions.Neg.Generated.M8Lock.Triple
import X86Proofs.Instructions.Neg.Generated.MLock.Triple
import X86Proofs.Instructions.Neg.Generated.R.Triple
import X86Proofs.Instructions.Neg.Generated.R8.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem negR16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (negR16Effect p len dst) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal negR16Effect_local, by lift_reads [negR16Effect], by lift_closed, by lift_params,
    by lift_components [negR16Effect_components]⟩

theorem negR32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (negR32Effect p len dst) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal negR32Effect_local, by lift_reads [negR32Effect], by lift_closed, by lift_params,
    by lift_components [negR32Effect_components]⟩

theorem negR64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (negR64Effect p dst) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal negR64Effect_local, by lift_reads [negR64Effect], by lift_closed, by lift_params,
    by lift_components [negR64Effect_components]⟩

theorem negR8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (negR8Effect p len dst) ([.gpr dst]) []
      [.reg dst, .flags, .rip] :=
  ⟨.ofLocal negR8Effect_local, by lift_reads [negR8Effect], by lift_closed, by lift_params,
    by lift_components [negR8Effect_components]⟩

theorem negR8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) :
    EffectFootprint (σ := σ) p (negR8NoRexEffect p len dst) ([.gpr (byteRegGpr dst)]) []
      [.reg (byteRegGpr dst), .flags, .rip] :=
  ⟨.ofLocal negR8NoRexEffect_local, by lift_reads [negR8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [negR8NoRexEffect_components]⟩

theorem negMEffect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (negMEffect p len 16 am) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal negMEffect_local16, by lift_reads [negMEffect], by lift_closed, by lift_params,
    by lift_components [negMEffect_components]⟩

theorem negMEffect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (negMEffect p len 32 am) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal negMEffect_local32, by lift_reads [negMEffect], by lift_closed, by lift_params,
    by lift_components [negMEffect_components]⟩

theorem negMEffect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (negMEffect p len 64 am) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal negMEffect_local64, by lift_reads [negMEffect], by lift_closed, by lift_params,
    by lift_components [negMEffect_components]⟩

theorem negMEffect8_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (negMEffect p len 8 am) (addrRegs am) []
      [.flags, .rip] :=
  ⟨.ofLocal negMEffect_local8, by lift_reads [negMEffect], by lift_closed, by lift_params,
    by lift_components [negMEffect_components]⟩

end X86Proofs.Lift
