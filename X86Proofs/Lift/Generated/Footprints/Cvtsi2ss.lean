import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Cvtsi2ss.Generated.XM32.Triple
import X86Proofs.Instructions.Cvtsi2ss.Generated.XM64.Triple
import X86Proofs.Instructions.Cvtsi2ss.Generated.XR32.Triple
import X86Proofs.Instructions.Cvtsi2ss.Generated.XR64.Triple
import X86Proofs.Lift.Float
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem cvtsi2ssXmmR32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (cvtsi2ssXmmR32Effect p len dst src) ([.xmm dst, .gpr src, .mxcsr]) []
      [.mxcsr, .xmm dst, .rip] :=
  ⟨.ofLocal cvtsi2ssXmmR32Effect_local, by lift_reads [cvtsi2ssXmmR32Effect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get], by lift_closed, by lift_params,
    by lift_components [cvtsi2ssXmmR32Effect_components]⟩

theorem cvtsi2ssXmmM32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (cvtsi2ssXmmM32Effect p len dst am) (([.xmm dst, .mxcsr] : List Reg) ++ addrRegs am) []
      [.mxcsr, .xmm dst, .rip] :=
  ⟨.ofLocal cvtsi2ssXmmM32Effect_local, by lift_reads [cvtsi2ssXmmM32Effect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get], by lift_closed, by lift_params,
    by lift_components [cvtsi2ssXmmM32Effect_components]⟩

theorem cvtsi2ssXmmR64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (cvtsi2ssXmmR64Effect p len dst src) ([.xmm dst, .gpr src, .mxcsr]) []
      [.mxcsr, .xmm dst, .rip] :=
  ⟨.ofLocal cvtsi2ssXmmR64Effect_local, by lift_reads [cvtsi2ssXmmR64Effect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get], by lift_closed, by lift_params,
    by lift_components [cvtsi2ssXmmR64Effect_components]⟩

theorem cvtsi2ssXmmM64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (cvtsi2ssXmmM64Effect p len dst am) (([.xmm dst, .mxcsr] : List Reg) ++ addrRegs am) []
      [.mxcsr, .xmm dst, .rip] :=
  ⟨.ofLocal cvtsi2ssXmmM64Effect_local, by lift_reads [cvtsi2ssXmmM64Effect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get], by lift_closed, by lift_params,
    by lift_components [cvtsi2ssXmmM64Effect_components]⟩

end X86Proofs.Lift
