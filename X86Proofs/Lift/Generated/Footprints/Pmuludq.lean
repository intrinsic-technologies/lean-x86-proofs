import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Pmuludq.Generated.XM.Triple
import X86Proofs.Instructions.Pmuludq.Generated.XX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem pmuludqXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (pmuludqXmmXmmEffect p len dst src) ([.xmm dst, .xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal pmuludqXmmXmmEffect_local, by lift_reads [pmuludqXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [pmuludqXmmXmmEffect_components]⟩

theorem pmuludqXmmM128Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (pmuludqXmmM128Effect p len dst am) (([.xmm dst] : List Reg) ++ addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal pmuludqXmmM128Effect_local, by lift_reads [pmuludqXmmM128Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [pmuludqXmmM128Effect_components]⟩

end X86Proofs.Lift
