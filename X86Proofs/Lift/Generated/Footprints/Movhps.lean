import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Movhps.Generated.MX.Triple
import X86Proofs.Instructions.Movhps.Generated.XM.Triple
import X86Proofs.Lift.Sse
import X86Proofs.Program.ReadWrite.Store

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem movhpsXmmM64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movhpsXmmM64Effect p len dst am) (([.xmm dst] : List Reg) ++ addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movhpsXmmM64Effect_local, by lift_reads [movhpsXmmM64Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movhpsXmmM64Effect_components]⟩

theorem movhpsM64XmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movhpsM64XmmEffect p len src am) (([.xmm src] : List Reg) ++ addrRegs am) []
      [.rip] :=
  ⟨.ofLocal movhpsM64XmmEffect_local, by lift_reads [movhpsM64XmmEffect, storeEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movhpsM64XmmEffect_components]⟩

end X86Proofs.Lift
