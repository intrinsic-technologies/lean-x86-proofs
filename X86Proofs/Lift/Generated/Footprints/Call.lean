import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Call.Triple
import X86Proofs.Program.ReadWrite.Stack

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem callEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (target : BitVec 64) (ret : BitVec 64) :
    EffectFootprint (σ := σ) p (callEffect (fun _ => target) ret) ([.gpr 4]) []
      [.reg 4, .rip] :=
  ⟨.ofLocal (by effect_local [callEffect, pushEffect, pushAddr, stackPtr]), by lift_reads [callEffect, pushEffect], by lift_closed, by lift_params,
    by lift_components [pushEffect_components]⟩

theorem retEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) :
    EffectFootprint (σ := σ) p (retEffect) ([.gpr 4]) []
      [.reg 4, .rip] :=
  ⟨.ofLocal retEffect_local, by lift_reads [retEffect], by lift_closed, by lift_params,
    by lift_components [retEffect_components]⟩

theorem callRegEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (r : BitVec 5) (ret : BitVec 64) :
    EffectFootprint (σ := σ) p (callEffect (fun s => (Operand.reg r : Operand 64).read s) ret) ([.gpr 4, .gpr r]) []
      [.reg 4, .rip] :=
  ⟨.ofLocal (by effect_local [callEffect, pushEffect, pushAddr, stackPtr]), by lift_reads [callEffect, pushEffect], by lift_closed, by lift_params,
    by lift_components [pushEffect_components]⟩

theorem callMemEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (am : AddrMode) :
    EffectFootprint (σ := σ) p (callEffect (callMemPtr p am) (p + BitVec.ofNat 64 (callMemLen am))) (([.gpr 4] : List Reg) ++ addrRegs am) []
      [.reg 4, .rip] :=
  ⟨.ofLocal (by effect_local [callEffect, pushEffect, pushAddr, stackPtr, callMemPtr]), by lift_reads [callEffect, pushEffect, callMemPtr, callMemLen], by lift_closed, by lift_params,
    by lift_components [pushEffect_components]⟩

theorem callMemRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (am : AddrMode) :
    EffectFootprint (σ := σ) p (callEffect (callMemRexPtr p am) (p + BitVec.ofNat 64 (callMemRexLen am))) (([.gpr 4] : List Reg) ++ addrRegs am) []
      [.reg 4, .rip] :=
  ⟨.ofLocal (by effect_local [callEffect, pushEffect, pushAddr, stackPtr, callMemRexPtr]), by lift_reads [callEffect, pushEffect, callMemRexPtr, callMemRexLen], by lift_closed, by lift_params,
    by lift_components [pushEffect_components]⟩

end X86Proofs.Lift
