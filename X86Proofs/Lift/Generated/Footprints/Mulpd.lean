import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Mulpd.Generated.XM.Triple
import X86Proofs.Instructions.Mulpd.Generated.XX.Triple
import X86Proofs.Lift.Float
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem mulpdXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (mulpdXmmXmmEffect p len dst src) ([.xmm dst, .xmm src, .mxcsr]) []
      [.mxcsr, .xmm dst, .rip] :=
  ⟨.ofLocal mulpdXmmXmmEffect_local, by lift_reads [mulpdXmmXmmEffect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get], by lift_closed, by lift_params,
    by lift_components [mulpdXmmXmmEffect_components]⟩

theorem mulpdXmmM128Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (mulpdXmmM128Effect p len dst am) (([.xmm dst, .mxcsr] : List Reg) ++ addrRegs am) []
      [.mxcsr, .xmm dst, .rip] :=
  ⟨.ofLocal mulpdXmmM128Effect_local, by lift_reads [mulpdXmmM128Effect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get], by lift_closed, by lift_params,
    by lift_components [mulpdXmmM128Effect_components]⟩

end X86Proofs.Lift
