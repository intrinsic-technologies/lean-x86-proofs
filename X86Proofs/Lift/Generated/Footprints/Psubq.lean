import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Psubq.Generated.DataLoad.Triple
import X86Proofs.Instructions.Psubq.Generated.XM.Triple
import X86Proofs.Instructions.Psubq.Generated.XX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem psubqXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (psubqXmmXmmEffect p len dst src) ([.xmm dst, .xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal psubqXmmXmmEffect_local, by lift_reads [psubqXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [psubqXmmXmmEffect_components]⟩

theorem psubqXmmM128Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (psubqXmmM128Effect p len dst am) (([.xmm dst] : List Reg) ++ addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal psubqXmmM128Effect_local, by lift_reads [psubqXmmM128Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [psubqXmmM128Effect_components]⟩

end X86Proofs.Lift
