import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Pcmpgtb.Generated.XM.Triple
import X86Proofs.Instructions.Pcmpgtb.Generated.XX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem pcmpgtbXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (pcmpgtbXmmXmmEffect p len dst src) ([.xmm dst, .xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal pcmpgtbXmmXmmEffect_local, by lift_reads [pcmpgtbXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [pcmpgtbXmmXmmEffect_components]⟩

theorem pcmpgtbXmmM128Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (pcmpgtbXmmM128Effect p len dst am) (([.xmm dst] : List Reg) ++ addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal pcmpgtbXmmM128Effect_local, by lift_reads [pcmpgtbXmmM128Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [pcmpgtbXmmM128Effect_components]⟩

end X86Proofs.Lift
