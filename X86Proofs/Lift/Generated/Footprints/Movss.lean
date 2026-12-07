import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Movss.Generated.MX.Triple
import X86Proofs.Instructions.Movss.Generated.XM.Triple
import X86Proofs.Instructions.Movss.Generated.XX.Triple
import X86Proofs.Instructions.Movss.Generated.XXRev.Triple
import X86Proofs.Lift.Sse
import X86Proofs.Program.ReadWrite.Store

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem movssXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movssXmmXmmEffect p len dst src) ([.xmm dst, .xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movssXmmXmmEffect_local, by lift_reads [movssXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movssXmmXmmEffect_components]⟩

theorem movssXmmXmmRevEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movssXmmXmmRevEffect p len dst src) ([.xmm dst, .xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movssXmmXmmRevEffect_local, by lift_reads [movssXmmXmmRevEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movssXmmXmmRevEffect_components]⟩

theorem movssXmmM32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movssXmmM32Effect p len dst am) (addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movssXmmM32Effect_local, by lift_reads [movssXmmM32Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movssXmmM32Effect_components]⟩

theorem movssM32XmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movssM32XmmEffect p len src am) (([.xmm src] : List Reg) ++ addrRegs am) []
      [.rip] :=
  ⟨.ofLocal movssM32XmmEffect_local, by lift_reads [movssM32XmmEffect, storeEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movssM32XmmEffect_components]⟩

end X86Proofs.Lift
