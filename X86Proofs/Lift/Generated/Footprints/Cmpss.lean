import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Cmpss.Generated.XMI.Triple
import X86Proofs.Instructions.Cmpss.Generated.XXI.Triple
import X86Proofs.Lift.Float
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem cmpssXmmXmmImm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (cmpssXmmXmmImm8Effect p len dst src imm) ([.xmm dst, .xmm src, .mxcsr]) []
      [.mxcsr, .xmm dst, .rip] :=
  ⟨.ofLocal cmpssXmmXmmImm8Effect_local, by lift_reads [cmpssXmmXmmImm8Effect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get], by lift_closed, by lift_params,
    by lift_components [cmpssXmmXmmImm8Effect_components]⟩

theorem cmpssXmmM32Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (cmpssXmmM32Imm8Effect p len dst am imm) (([.xmm dst, .mxcsr] : List Reg) ++ addrRegs am) []
      [.mxcsr, .xmm dst, .rip] :=
  ⟨.ofLocal cmpssXmmM32Imm8Effect_local, by lift_reads [cmpssXmmM32Imm8Effect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get], by lift_closed, by lift_params,
    by lift_components [cmpssXmmM32Imm8Effect_components]⟩

end X86Proofs.Lift
