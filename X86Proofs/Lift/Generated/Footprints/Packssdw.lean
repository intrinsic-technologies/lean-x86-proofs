import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Packssdw.Generated.XM.Triple
import X86Proofs.Instructions.Packssdw.Generated.XX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem packssdwXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (packssdwXmmXmmEffect p len dst src) ([.xmm dst, .xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal packssdwXmmXmmEffect_local, by lift_reads [packssdwXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [packssdwXmmXmmEffect_components]⟩

theorem packssdwXmmM128Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (packssdwXmmM128Effect p len dst am) (([.xmm dst] : List Reg) ++ addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal packssdwXmmM128Effect_local, by lift_reads [packssdwXmmM128Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [packssdwXmmM128Effect_components]⟩

end X86Proofs.Lift
