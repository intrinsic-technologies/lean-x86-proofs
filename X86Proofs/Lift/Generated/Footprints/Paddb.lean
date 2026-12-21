import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Paddb.Generated.XM.Triple
import X86Proofs.Instructions.Paddb.Generated.XX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem paddbXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (paddbXmmXmmEffect p len dst src) ([.xmm dst, .xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal paddbXmmXmmEffect_local, by lift_reads [paddbXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [paddbXmmXmmEffect_components]⟩

theorem paddbXmmM128Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (paddbXmmM128Effect p len dst am) (([.xmm dst] : List Reg) ++ addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal paddbXmmM128Effect_local, by lift_reads [paddbXmmM128Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [paddbXmmM128Effect_components]⟩

end X86Proofs.Lift
