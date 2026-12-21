import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Pmulhw.Generated.XM.Triple
import X86Proofs.Instructions.Pmulhw.Generated.XX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem pmulhwXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (pmulhwXmmXmmEffect p len dst src) ([.xmm dst, .xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal pmulhwXmmXmmEffect_local, by lift_reads [pmulhwXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [pmulhwXmmXmmEffect_components]⟩

theorem pmulhwXmmM128Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (pmulhwXmmM128Effect p len dst am) (([.xmm dst] : List Reg) ++ addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal pmulhwXmmM128Effect_local, by lift_reads [pmulhwXmmM128Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [pmulhwXmmM128Effect_components]⟩

end X86Proofs.Lift
