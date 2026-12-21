import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Xchg.Generated.Acc.Triple
import X86Proofs.Instructions.Xchg.Generated.M8R8.Triple
import X86Proofs.Instructions.Xchg.Generated.M8R8Lock.Triple
import X86Proofs.Instructions.Xchg.Generated.MR.Triple
import X86Proofs.Instructions.Xchg.Generated.MRLock.Triple
import X86Proofs.Instructions.Xchg.Generated.R8.Triple
import X86Proofs.Instructions.Xchg.Generated.RR.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem xchgR16R16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (xchgR16R16Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.reg src, .reg dst, .rip] :=
  ⟨.ofLocal xchgR16R16Effect_local, by lift_reads [xchgR16R16Effect], by lift_closed, by lift_params,
    by lift_components [xchgR16R16Effect_components]⟩

theorem xchgR32R32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (xchgR32R32Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.reg src, .reg dst, .rip] :=
  ⟨.ofLocal xchgR32R32Effect_local, by lift_reads [xchgR32R32Effect], by lift_closed, by lift_params,
    by lift_components [xchgR32R32Effect_components]⟩

theorem xchgR64R64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (xchgR64R64Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.reg src, .reg dst, .rip] :=
  ⟨.ofLocal xchgR64R64Effect_local, by lift_reads [xchgR64R64Effect], by lift_closed, by lift_params,
    by lift_components [xchgR64R64Effect_components]⟩

theorem xchgR8R8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (xchgR8R8Effect p len dst src) ([.gpr dst, .gpr src]) []
      [.reg src, .reg dst, .rip] :=
  ⟨.ofLocal xchgR8R8Effect_local, by lift_reads [xchgR8R8Effect], by lift_closed, by lift_params,
    by lift_components [xchgR8R8Effect_components]⟩

theorem xchgR8R8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) :
    EffectFootprint (σ := σ) p (xchgR8R8NoRexEffect p len dst src) ([.gpr (byteRegGpr dst), .gpr (byteRegGpr src)]) []
      [.reg (byteRegGpr src), .reg (byteRegGpr dst), .rip] :=
  ⟨.ofLocal xchgR8R8NoRexEffect_local, by lift_reads [xchgR8R8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [xchgR8R8NoRexEffect_components]⟩

theorem xchgR16AxEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (r : BitVec 5) :
    EffectFootprint (σ := σ) p (xchgR16AxEffect p len r) ([.gpr r, .gpr 0]) []
      [.reg 0, .reg r, .rip] :=
  ⟨.ofLocal xchgR16AxEffect_local, by lift_reads [xchgR16AxEffect], by lift_closed, by lift_params,
    by lift_components [xchgR16AxEffect_components]⟩

theorem xchgR32EaxEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (r : BitVec 5) :
    EffectFootprint (σ := σ) p (xchgR32EaxEffect p len r) ([.gpr r, .gpr 0]) []
      [.reg 0, .reg r, .rip] :=
  ⟨.ofLocal xchgR32EaxEffect_local, by lift_reads [xchgR32EaxEffect], by lift_closed, by lift_params,
    by lift_components [xchgR32EaxEffect_components]⟩

theorem xchgR64RaxEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (r : BitVec 5) :
    EffectFootprint (σ := σ) p (xchgR64RaxEffect p len r) ([.gpr r, .gpr 0]) []
      [.reg 0, .reg r, .rip] :=
  ⟨.ofLocal xchgR64RaxEffect_local, by lift_reads [xchgR64RaxEffect], by lift_closed, by lift_params,
    by lift_components [xchgR64RaxEffect_components]⟩

theorem xchgMREffect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (xchgMREffect p len 16 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.reg src, .rip] :=
  ⟨.ofLocal xchgMREffect_local16, by lift_reads [xchgMREffect], by lift_closed, by lift_params,
    by lift_components [xchgMREffect_components]⟩

theorem xchgMREffect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (xchgMREffect p len 32 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.reg src, .rip] :=
  ⟨.ofLocal xchgMREffect_local32, by lift_reads [xchgMREffect], by lift_closed, by lift_params,
    by lift_components [xchgMREffect_components]⟩

theorem xchgMREffect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (xchgMREffect p len 64 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.reg src, .rip] :=
  ⟨.ofLocal xchgMREffect_local64, by lift_reads [xchgMREffect], by lift_closed, by lift_params,
    by lift_components [xchgMREffect_components]⟩

theorem xchgMREffect8_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (xchgMREffect p len 8 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.reg src, .rip] :=
  ⟨.ofLocal xchgMREffect_local8, by lift_reads [xchgMREffect], by lift_closed, by lift_params,
    by lift_components [xchgMREffect_components]⟩

theorem xchgM8R8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) :
    EffectFootprint (σ := σ) p (xchgM8R8NoRexEffect p len src am) (([.gpr (byteRegGpr src)] : List Reg) ++ addrRegs am) []
      [.reg (byteRegGpr src), .rip] :=
  ⟨.ofLocal xchgM8R8NoRexEffect_local, by lift_reads [xchgM8R8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [xchgM8R8NoRexEffect_components]⟩

end X86Proofs.Lift
