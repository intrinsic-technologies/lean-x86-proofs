import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Movq.Generated.MX.Triple
import X86Proofs.Instructions.Movq.Generated.MX7E.Triple
import X86Proofs.Instructions.Movq.Generated.RX.Triple
import X86Proofs.Instructions.Movq.Generated.XM.Triple
import X86Proofs.Instructions.Movq.Generated.XM6E.Triple
import X86Proofs.Instructions.Movq.Generated.XR.Triple
import X86Proofs.Instructions.Movq.Generated.XX.Triple
import X86Proofs.Instructions.Movq.Generated.XXRev.Triple
import X86Proofs.Lift.Sse
import X86Proofs.Program.ReadWrite.Store

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem movqXmmR64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movqXmmR64Effect p len dst src) ([.gpr src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movqXmmR64Effect_local, by lift_reads [movqXmmR64Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movqXmmR64Effect_components]⟩

theorem movqR64XmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movqR64XmmEffect p len dst src) ([.xmm src]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movqR64XmmEffect_local, by lift_reads [movqR64XmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movqR64XmmEffect_components]⟩

theorem movqXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movqXmmXmmEffect p len dst src) ([.xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movqXmmXmmEffect_local, by lift_reads [movqXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movqXmmXmmEffect_components]⟩

theorem movqXmmXmmRevEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movqXmmXmmRevEffect p len dst src) ([.xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movqXmmXmmRevEffect_local, by lift_reads [movqXmmXmmRevEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movqXmmXmmRevEffect_components]⟩

theorem movqXmmM64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movqXmmM64Effect p len dst am) (addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movqXmmM64Effect_local, by lift_reads [movqXmmM64Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movqXmmM64Effect_components]⟩

theorem movqXmmM64RexwEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movqXmmM64RexwEffect p len dst am) (addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movqXmmM64RexwEffect_local, by lift_reads [movqXmmM64RexwEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movqXmmM64RexwEffect_components]⟩

theorem movqM64XmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movqM64XmmEffect p len src am) (([.xmm src] : List Reg) ++ addrRegs am) []
      [.rip] :=
  ⟨.ofLocal movqM64XmmEffect_local, by lift_reads [movqM64XmmEffect, storeEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movqM64XmmEffect_components]⟩

theorem movqM64XmmRexwEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movqM64XmmRexwEffect p len src am) (([.xmm src] : List Reg) ++ addrRegs am) []
      [.rip] :=
  ⟨.ofLocal movqM64XmmRexwEffect_local, by lift_reads [movqM64XmmRexwEffect, storeEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movqM64XmmRexwEffect_components]⟩

end X86Proofs.Lift
