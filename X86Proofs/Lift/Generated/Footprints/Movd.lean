import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Movd.Generated.MX.Triple
import X86Proofs.Instructions.Movd.Generated.RX.Triple
import X86Proofs.Instructions.Movd.Generated.XM.Triple
import X86Proofs.Instructions.Movd.Generated.XR.Triple
import X86Proofs.Lift.Sse
import X86Proofs.Program.ReadWrite.Store

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem movdXmmR32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movdXmmR32Effect p len dst src) ([.gpr src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movdXmmR32Effect_local, by lift_reads [movdXmmR32Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movdXmmR32Effect_components]⟩

theorem movdR32XmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movdR32XmmEffect p len dst src) ([.xmm src]) []
      [.reg dst, .rip] :=
  ⟨.ofLocal movdR32XmmEffect_local, by lift_reads [movdR32XmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movdR32XmmEffect_components]⟩

theorem movdXmmM32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movdXmmM32Effect p len dst am) (addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movdXmmM32Effect_local, by lift_reads [movdXmmM32Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movdXmmM32Effect_components]⟩

theorem movdM32XmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movdM32XmmEffect p len src am) (([.xmm src] : List Reg) ++ addrRegs am) []
      [.rip] :=
  ⟨.ofLocal movdM32XmmEffect_local, by lift_reads [movdM32XmmEffect, storeEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movdM32XmmEffect_components]⟩

end X86Proofs.Lift
