import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Comiss.Generated.XM.Triple
import X86Proofs.Instructions.Comiss.Generated.XX.Triple
import X86Proofs.Lift.Float
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem comissXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (comissXmmXmmEffect p len dst src) ([.xmm dst, .xmm src, .mxcsr]) []
      [.mxcsr, .flags, .rip] :=
  ⟨.ofLocal comissXmmXmmEffect_local, by lift_reads [comissXmmXmmEffect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get], by lift_closed, by lift_params,
    by lift_components [comissXmmXmmEffect_components]⟩

theorem comissXmmM32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (comissXmmM32Effect p len dst am) (([.xmm dst, .mxcsr] : List Reg) ++ addrRegs am) []
      [.mxcsr, .flags, .rip] :=
  ⟨.ofLocal comissXmmM32Effect_local, by lift_reads [comissXmmM32Effect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get], by lift_closed, by lift_params,
    by lift_components [comissXmmM32Effect_components]⟩

end X86Proofs.Lift
