import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Movlpd.Generated.MX.Triple
import X86Proofs.Instructions.Movlpd.Generated.XM.Triple
import X86Proofs.Lift.Sse
import X86Proofs.Program.ReadWrite.Store

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem movlpdXmmM64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movlpdXmmM64Effect p len dst am) (([.xmm dst] : List Reg) ++ addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movlpdXmmM64Effect_local, by lift_reads [movlpdXmmM64Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movlpdXmmM64Effect_components]⟩

theorem movlpdM64XmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movlpdM64XmmEffect p len src am) (([.xmm src] : List Reg) ++ addrRegs am) []
      [.rip] :=
  ⟨.ofLocal movlpdM64XmmEffect_local, by lift_reads [movlpdM64XmmEffect, storeEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movlpdM64XmmEffect_components]⟩

end X86Proofs.Lift
