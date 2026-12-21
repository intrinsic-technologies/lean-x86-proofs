import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Pcmpeqw.Generated.XM.Triple
import X86Proofs.Instructions.Pcmpeqw.Generated.XX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem pcmpeqwXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (pcmpeqwXmmXmmEffect p len dst src) ([.xmm dst, .xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal pcmpeqwXmmXmmEffect_local, by lift_reads [pcmpeqwXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [pcmpeqwXmmXmmEffect_components]⟩

theorem pcmpeqwXmmM128Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (pcmpeqwXmmM128Effect p len dst am) (([.xmm dst] : List Reg) ++ addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal pcmpeqwXmmM128Effect_local, by lift_reads [pcmpeqwXmmM128Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [pcmpeqwXmmM128Effect_components]⟩

end X86Proofs.Lift
