import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Not.Generated.M.Triple
import X86Proofs.Instructions.Not.Generated.M8.Triple
import X86Proofs.Instructions.Not.Generated.M8Lock.Triple
import X86Proofs.Instructions.Not.Generated.MLock.Triple
import X86Proofs.Instructions.Not.Generated.R.Triple
import X86Proofs.Instructions.Not.Generated.R8.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem notR16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (notR16Effect p len dst) ([.gpr dst]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal notR16Effect_local, by lift_reads [notR16Effect], by lift_closed, by lift_params,
    by lift_components [notR16Effect_components]⟩

theorem notR32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (notR32Effect p len dst) ([.gpr dst]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal notR32Effect_local, by lift_reads [notR32Effect], by lift_closed, by lift_params,
    by lift_components [notR32Effect_components]⟩

theorem notR64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (notR64Effect p dst) ([.gpr dst]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal notR64Effect_local, by lift_reads [notR64Effect], by lift_closed, by lift_params,
    by lift_components [notR64Effect_components]⟩

theorem notR8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (notR8Effect p len dst) ([.gpr dst]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal notR8Effect_local, by lift_reads [notR8Effect], by lift_closed, by lift_params,
    by lift_components [notR8Effect_components]⟩

theorem notR8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) :
    EffectFootprint (σ := σ) p (notR8NoRexEffect p len dst) ([.gpr (byteRegGpr dst)]) []
      [.reg (byteRegGpr dst), .rip] :=
  ⟨.ofLocal notR8NoRexEffect_local, by lift_reads [notR8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [notR8NoRexEffect_components]⟩

theorem notMEffect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (notMEffect p len 16 am) (addrRegs am) []
      [.rip] :=
  ⟨.ofLocal notMEffect_local16, by lift_reads [notMEffect], by lift_closed, by lift_params,
    by lift_components [notMEffect_components]⟩

theorem notMEffect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (notMEffect p len 32 am) (addrRegs am) []
      [.rip] :=
  ⟨.ofLocal notMEffect_local32, by lift_reads [notMEffect], by lift_closed, by lift_params,
    by lift_components [notMEffect_components]⟩

theorem notMEffect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (notMEffect p len 64 am) (addrRegs am) []
      [.rip] :=
  ⟨.ofLocal notMEffect_local64, by lift_reads [notMEffect], by lift_closed, by lift_params,
    by lift_components [notMEffect_components]⟩

theorem notMEffect8_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (notMEffect p len 8 am) (addrRegs am) []
      [.rip] :=
  ⟨.ofLocal notMEffect_local8, by lift_reads [notMEffect], by lift_closed, by lift_params,
    by lift_components [notMEffect_components]⟩

end X86Proofs.Lift
