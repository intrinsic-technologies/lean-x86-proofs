import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Cmpxchg.Generated.M8R8.Triple
import X86Proofs.Instructions.Cmpxchg.Generated.M8R8Lock.Triple
import X86Proofs.Instructions.Cmpxchg.Generated.MR.Triple
import X86Proofs.Instructions.Cmpxchg.Generated.MRLock.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem cmpxchgMRAtEffect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (cmpxchgMRAtEffect p len 16 src am) (([.gpr src, .gpr 0] : List Reg) ++ addrRegs am) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal cmpxchgMRAtEffect_local16, by lift_reads [cmpxchgMRAtEffect, cmpxchgMREffect], by lift_closed, by lift_params,
    by lift_components [cmpxchgMRAtEffect_components]⟩

theorem cmpxchgMRAtEffect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (cmpxchgMRAtEffect p len 32 src am) (([.gpr src, .gpr 0] : List Reg) ++ addrRegs am) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal cmpxchgMRAtEffect_local32, by lift_reads [cmpxchgMRAtEffect, cmpxchgMREffect], by lift_closed, by lift_params,
    by lift_components [cmpxchgMRAtEffect_components]⟩

theorem cmpxchgMRAtEffect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (cmpxchgMRAtEffect p len 64 src am) (([.gpr src, .gpr 0] : List Reg) ++ addrRegs am) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal cmpxchgMRAtEffect_local64, by lift_reads [cmpxchgMRAtEffect, cmpxchgMREffect], by lift_closed, by lift_params,
    by lift_components [cmpxchgMRAtEffect_components]⟩

theorem cmpxchgMRAtEffect8_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (cmpxchgMRAtEffect p len 8 src am) (([.gpr src, .gpr 0] : List Reg) ++ addrRegs am) []
      [.reg 0, .flags, .rip] :=
  ⟨.ofLocal cmpxchgMRAtEffect_local8, by lift_reads [cmpxchgMRAtEffect, cmpxchgMREffect], by lift_closed, by lift_params,
    by lift_components [cmpxchgMRAtEffect_components]⟩

end X86Proofs.Lift
