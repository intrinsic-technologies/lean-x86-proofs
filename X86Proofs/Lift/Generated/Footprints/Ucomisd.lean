import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Ucomisd.Generated.XM.Triple
import X86Proofs.Instructions.Ucomisd.Generated.XX.Triple
import X86Proofs.Lift.Float
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem ucomisdXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (ucomisdXmmXmmEffect p len dst src) ([.xmm dst, .xmm src, .mxcsr]) []
      [.mxcsr, .flags, .rip] :=
  ⟨.ofLocal ucomisdXmmXmmEffect_local, by lift_reads [ucomisdXmmXmmEffect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get], by lift_closed, by lift_params,
    by lift_components [ucomisdXmmXmmEffect_components]⟩

theorem ucomisdXmmM64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (ucomisdXmmM64Effect p len dst am) (([.xmm dst, .mxcsr] : List Reg) ++ addrRegs am) []
      [.mxcsr, .flags, .rip] :=
  ⟨.ofLocal ucomisdXmmM64Effect_local, by lift_reads [ucomisdXmmM64Effect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get], by lift_closed, by lift_params,
    by lift_components [ucomisdXmmM64Effect_components]⟩

end X86Proofs.Lift
