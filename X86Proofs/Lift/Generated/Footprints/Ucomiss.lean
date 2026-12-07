import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Ucomiss.Generated.XM.Triple
import X86Proofs.Instructions.Ucomiss.Generated.XX.Triple
import X86Proofs.Lift.Float
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem ucomissXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (ucomissXmmXmmEffect p len dst src) ([.xmm dst, .xmm src, .mxcsr]) []
      [.mxcsr, .flags, .rip] :=
  ⟨.ofLocal ucomissXmmXmmEffect_local, by lift_reads [ucomissXmmXmmEffect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get], by lift_closed, by lift_params,
    by lift_components [ucomissXmmXmmEffect_components]⟩

theorem ucomissXmmM32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (ucomissXmmM32Effect p len dst am) (([.xmm dst, .mxcsr] : List Reg) ++ addrRegs am) []
      [.mxcsr, .flags, .rip] :=
  ⟨.ofLocal ucomissXmmM32Effect_local, by lift_reads [ucomissXmmM32Effect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get], by lift_closed, by lift_params,
    by lift_components [ucomissXmmM32Effect_components]⟩

end X86Proofs.Lift
