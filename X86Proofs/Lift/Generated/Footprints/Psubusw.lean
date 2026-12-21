import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Psubusw.Generated.XM.Triple
import X86Proofs.Instructions.Psubusw.Generated.XX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem psubuswXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (psubuswXmmXmmEffect p len dst src) ([.xmm dst, .xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal psubuswXmmXmmEffect_local, by lift_reads [psubuswXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [psubuswXmmXmmEffect_components]⟩

theorem psubuswXmmM128Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (psubuswXmmM128Effect p len dst am) (([.xmm dst] : List Reg) ++ addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal psubuswXmmM128Effect_local, by lift_reads [psubuswXmmM128Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [psubuswXmmM128Effect_components]⟩

end X86Proofs.Lift
