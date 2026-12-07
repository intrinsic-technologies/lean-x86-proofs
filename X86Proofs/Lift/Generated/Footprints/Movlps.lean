import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Movlps.Generated.MX.Triple
import X86Proofs.Instructions.Movlps.Generated.XM.Triple
import X86Proofs.Lift.Sse
import X86Proofs.Program.ReadWrite.Store

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem movlpsXmmM64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movlpsXmmM64Effect p len dst am) (([.xmm dst] : List Reg) ++ addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movlpsXmmM64Effect_local, by lift_reads [movlpsXmmM64Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movlpsXmmM64Effect_components]⟩

theorem movlpsM64XmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movlpsM64XmmEffect p len src am) (([.xmm src] : List Reg) ++ addrRegs am) []
      [.rip] :=
  ⟨.ofLocal movlpsM64XmmEffect_local, by lift_reads [movlpsM64XmmEffect, storeEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movlpsM64XmmEffect_components]⟩

end X86Proofs.Lift
