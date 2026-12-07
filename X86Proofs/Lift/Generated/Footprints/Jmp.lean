import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Jmp.Generated.M.Triple
import X86Proofs.Instructions.Jmp.Generated.R.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem jmpR64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (r : BitVec 5) :
    EffectFootprint (σ := σ) p (jmpR64Effect r) ([.gpr r]) []
      [.rip] :=
  ⟨.ofLocal (by effect_local [jmpR64Effect]), by lift_reads [jmpR64Effect], by lift_closed, by lift_params,
    by lift_components [jmpR64Effect_components]⟩

theorem jmpM64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) :
    EffectFootprint (σ := σ) p (jmpM64Effect p len am) (addrRegs am) []
      [.rip] :=
  ⟨.ofLocal (by effect_local [jmpM64Effect]), by lift_reads [jmpM64Effect], by lift_closed, by lift_params,
    by lift_components [jmpM64Effect_components]⟩

end X86Proofs.Lift
