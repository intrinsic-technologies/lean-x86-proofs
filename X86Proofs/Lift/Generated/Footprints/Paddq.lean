import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Paddq.Generated.DataLoad.Triple
import X86Proofs.Instructions.Paddq.Generated.XM.Triple
import X86Proofs.Instructions.Paddq.Generated.XX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem paddqXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (paddqXmmXmmEffect p len dst src) ([.xmm dst, .xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal paddqXmmXmmEffect_local, by lift_reads [paddqXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [paddqXmmXmmEffect_components]⟩

theorem paddqXmmM128Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (paddqXmmM128Effect p len dst am) (([.xmm dst] : List Reg) ++ addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal paddqXmmM128Effect_local, by lift_reads [paddqXmmM128Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [paddqXmmM128Effect_components]⟩

end X86Proofs.Lift
