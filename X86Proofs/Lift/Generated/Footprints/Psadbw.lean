import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Psadbw.Generated.XM.Triple
import X86Proofs.Instructions.Psadbw.Generated.XX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem psadbwXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (psadbwXmmXmmEffect p len dst src) ([.xmm dst, .xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal psadbwXmmXmmEffect_local, by lift_reads [psadbwXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [psadbwXmmXmmEffect_components]⟩

theorem psadbwXmmM128Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (psadbwXmmM128Effect p len dst am) (([.xmm dst] : List Reg) ++ addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal psadbwXmmM128Effect_local, by lift_reads [psadbwXmmM128Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [psadbwXmmM128Effect_components]⟩

end X86Proofs.Lift
