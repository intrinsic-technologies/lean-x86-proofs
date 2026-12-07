import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Movhpd.Generated.MX.Triple
import X86Proofs.Instructions.Movhpd.Generated.XM.Triple
import X86Proofs.Lift.Sse
import X86Proofs.Program.ReadWrite.Store

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem movhpdXmmM64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movhpdXmmM64Effect p len dst am) (([.xmm dst] : List Reg) ++ addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movhpdXmmM64Effect_local, by lift_reads [movhpdXmmM64Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movhpdXmmM64Effect_components]⟩

theorem movhpdM64XmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movhpdM64XmmEffect p len src am) (([.xmm src] : List Reg) ++ addrRegs am) []
      [.rip] :=
  ⟨.ofLocal movhpdM64XmmEffect_local, by lift_reads [movhpdM64XmmEffect, storeEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movhpdM64XmmEffect_components]⟩

end X86Proofs.Lift
