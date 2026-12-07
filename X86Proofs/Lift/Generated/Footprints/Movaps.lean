import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Movaps.Generated.XM.Triple
import X86Proofs.Instructions.Movaps.Generated.XX.Triple
import X86Proofs.Instructions.Movaps.Generated.XXRev.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem movapsXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movapsXmmXmmEffect p len dst src) ([.xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movapsXmmXmmEffect_local, by lift_reads [movapsXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movapsXmmXmmEffect_components]⟩

theorem movapsXmmXmmRevEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movapsXmmXmmRevEffect p len dst src) ([.xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movapsXmmXmmRevEffect_local, by lift_reads [movapsXmmXmmRevEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movapsXmmXmmRevEffect_components]⟩

theorem movapsXmmM128Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movapsXmmM128Effect p len dst am) (addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movapsXmmM128Effect_local, by lift_reads [movapsXmmM128Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movapsXmmM128Effect_components]⟩

end X86Proofs.Lift
