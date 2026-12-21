import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Psubsb.Generated.XM.Triple
import X86Proofs.Instructions.Psubsb.Generated.XX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem psubsbXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (psubsbXmmXmmEffect p len dst src) ([.xmm dst, .xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal psubsbXmmXmmEffect_local, by lift_reads [psubsbXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [psubsbXmmXmmEffect_components]⟩

theorem psubsbXmmM128Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (psubsbXmmM128Effect p len dst am) (([.xmm dst] : List Reg) ++ addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal psubsbXmmM128Effect_local, by lift_reads [psubsbXmmM128Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [psubsbXmmM128Effect_components]⟩

end X86Proofs.Lift
