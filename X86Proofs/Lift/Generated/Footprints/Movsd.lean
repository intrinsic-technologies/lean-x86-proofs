import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Movsd.Generated.MX.Triple
import X86Proofs.Instructions.Movsd.Generated.XM.Triple
import X86Proofs.Instructions.Movsd.Generated.XX.Triple
import X86Proofs.Instructions.Movsd.Generated.XXRev.Triple
import X86Proofs.Lift.Sse
import X86Proofs.Program.ReadWrite.Store

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem movsdXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movsdXmmXmmEffect p len dst src) ([.xmm dst, .xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movsdXmmXmmEffect_local, by lift_reads [movsdXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movsdXmmXmmEffect_components]⟩

theorem movsdXmmXmmRevEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movsdXmmXmmRevEffect p len dst src) ([.xmm dst, .xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movsdXmmXmmRevEffect_local, by lift_reads [movsdXmmXmmRevEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movsdXmmXmmRevEffect_components]⟩

theorem movsdXmmM64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movsdXmmM64Effect p len dst am) (addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movsdXmmM64Effect_local, by lift_reads [movsdXmmM64Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movsdXmmM64Effect_components]⟩

theorem movsdM64XmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movsdM64XmmEffect p len src am) (([.xmm src] : List Reg) ++ addrRegs am) []
      [.rip] :=
  ⟨.ofLocal movsdM64XmmEffect_local, by lift_reads [movsdM64XmmEffect, storeEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movsdM64XmmEffect_components]⟩

end X86Proofs.Lift
