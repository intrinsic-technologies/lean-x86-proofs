import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Psubw.Generated.XM.Triple
import X86Proofs.Instructions.Psubw.Generated.XX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem psubwXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (psubwXmmXmmEffect p len dst src) ([.xmm dst, .xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal psubwXmmXmmEffect_local, by lift_reads [psubwXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [psubwXmmXmmEffect_components]⟩

theorem psubwXmmM128Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (psubwXmmM128Effect p len dst am) (([.xmm dst] : List Reg) ++ addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal psubwXmmM128Effect_local, by lift_reads [psubwXmmM128Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [psubwXmmM128Effect_components]⟩

end X86Proofs.Lift
