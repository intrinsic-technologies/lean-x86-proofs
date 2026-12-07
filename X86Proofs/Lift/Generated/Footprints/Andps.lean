import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Andps.Generated.DataLoad.Triple
import X86Proofs.Instructions.Andps.Generated.XM.Triple
import X86Proofs.Instructions.Andps.Generated.XX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem andpsXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (andpsXmmXmmEffect p len dst src) ([.xmm dst, .xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal andpsXmmXmmEffect_local, by lift_reads [andpsXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [andpsXmmXmmEffect_components]⟩

theorem andpsXmmM128Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (andpsXmmM128Effect p len dst am) (([.xmm dst] : List Reg) ++ addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal andpsXmmM128Effect_local, by lift_reads [andpsXmmM128Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [andpsXmmM128Effect_components]⟩

end X86Proofs.Lift
