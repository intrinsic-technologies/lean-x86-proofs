import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Cvtsi2sd.Generated.XM32.Triple
import X86Proofs.Instructions.Cvtsi2sd.Generated.XM64.Triple
import X86Proofs.Instructions.Cvtsi2sd.Generated.XR32.Triple
import X86Proofs.Instructions.Cvtsi2sd.Generated.XR64.Triple
import X86Proofs.Lift.Float
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem cvtsi2sdXmmR32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (cvtsi2sdXmmR32Effect p len dst src) ([.xmm dst, .gpr src, .mxcsr]) []
      [.mxcsr, .xmm dst, .rip] :=
  ⟨.ofLocal cvtsi2sdXmmR32Effect_local, by lift_reads [cvtsi2sdXmmR32Effect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get], by lift_closed, by lift_params,
    by lift_components [cvtsi2sdXmmR32Effect_components]⟩

theorem cvtsi2sdXmmM32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (cvtsi2sdXmmM32Effect p len dst am) (([.xmm dst, .mxcsr] : List Reg) ++ addrRegs am) []
      [.mxcsr, .xmm dst, .rip] :=
  ⟨.ofLocal cvtsi2sdXmmM32Effect_local, by lift_reads [cvtsi2sdXmmM32Effect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get], by lift_closed, by lift_params,
    by lift_components [cvtsi2sdXmmM32Effect_components]⟩

theorem cvtsi2sdXmmR64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (cvtsi2sdXmmR64Effect p len dst src) ([.xmm dst, .gpr src, .mxcsr]) []
      [.mxcsr, .xmm dst, .rip] :=
  ⟨.ofLocal cvtsi2sdXmmR64Effect_local, by lift_reads [cvtsi2sdXmmR64Effect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get], by lift_closed, by lift_params,
    by lift_components [cvtsi2sdXmmR64Effect_components]⟩

theorem cvtsi2sdXmmM64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (cvtsi2sdXmmM64Effect p len dst am) (([.xmm dst, .mxcsr] : List Reg) ++ addrRegs am) []
      [.mxcsr, .xmm dst, .rip] :=
  ⟨.ofLocal cvtsi2sdXmmM64Effect_local, by lift_reads [cvtsi2sdXmmM64Effect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get], by lift_closed, by lift_params,
    by lift_components [cvtsi2sdXmmM64Effect_components]⟩

end X86Proofs.Lift
