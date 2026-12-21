import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Xadd.Generated.M8R8.Triple
import X86Proofs.Instructions.Xadd.Generated.M8R8Lock.Triple
import X86Proofs.Instructions.Xadd.Generated.MR.Triple
import X86Proofs.Instructions.Xadd.Generated.MRLock.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem xaddMREffect16_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (xaddMREffect p len 16 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.reg src, .flags, .rip] :=
  ⟨.ofLocal xaddMREffect_local16, by lift_reads [xaddMREffect], by lift_closed, by lift_params,
    by lift_components [xaddMREffect_components]⟩

theorem xaddMREffect32_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (xaddMREffect p len 32 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.reg src, .flags, .rip] :=
  ⟨.ofLocal xaddMREffect_local32, by lift_reads [xaddMREffect], by lift_closed, by lift_params,
    by lift_components [xaddMREffect_components]⟩

theorem xaddMREffect64_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (xaddMREffect p len 64 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.reg src, .flags, .rip] :=
  ⟨.ofLocal xaddMREffect_local64, by lift_reads [xaddMREffect], by lift_closed, by lift_params,
    by lift_components [xaddMREffect_components]⟩

theorem xaddMREffect8_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (xaddMREffect p len 8 src am) (([.gpr src] : List Reg) ++ addrRegs am) []
      [.reg src, .flags, .rip] :=
  ⟨.ofLocal xaddMREffect_local8, by lift_reads [xaddMREffect], by lift_closed, by lift_params,
    by lift_components [xaddMREffect_components]⟩

theorem xaddM8R8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) :
    EffectFootprint (σ := σ) p (xaddM8R8NoRexEffect p len src am) (([.gpr (byteRegGpr src)] : List Reg) ++ addrRegs am) []
      [.reg (byteRegGpr src), .flags, .rip] :=
  ⟨.ofLocal xaddM8R8NoRexEffect_local, by lift_reads [xaddM8R8NoRexEffect], by lift_closed, by lift_params,
    by lift_components [xaddM8R8NoRexEffect_components]⟩

end X86Proofs.Lift
