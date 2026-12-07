import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Sqrtpd.Generated.XM.Triple
import X86Proofs.Instructions.Sqrtpd.Generated.XX.Triple
import X86Proofs.Lift.Float
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem sqrtpdXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (sqrtpdXmmXmmEffect p len dst src) ([.xmm src, .mxcsr]) []
      [.mxcsr, .xmm dst, .rip] :=
  ⟨.ofLocal sqrtpdXmmXmmEffect_local, by lift_reads [sqrtpdXmmXmmEffect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get], by lift_closed, by lift_params,
    by lift_components [sqrtpdXmmXmmEffect_components]⟩

theorem sqrtpdXmmM128Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (sqrtpdXmmM128Effect p len dst am) (([.mxcsr] : List Reg) ++ addrRegs am) []
      [.mxcsr, .xmm dst, .rip] :=
  ⟨.ofLocal sqrtpdXmmM128Effect_local, by lift_reads [sqrtpdXmmM128Effect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get], by lift_closed, by lift_params,
    by lift_components [sqrtpdXmmM128Effect_components]⟩

end X86Proofs.Lift
