import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Cmpsd.Generated.XMI.Triple
import X86Proofs.Instructions.Cmpsd.Generated.XXI.Triple
import X86Proofs.Lift.Float
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem cmpsdXmmXmmImm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (cmpsdXmmXmmImm8Effect p len dst src imm) ([.xmm dst, .xmm src, .mxcsr]) []
      [.mxcsr, .xmm dst, .rip] :=
  ⟨.ofLocal cmpsdXmmXmmImm8Effect_local, by lift_reads [cmpsdXmmXmmImm8Effect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get], by lift_closed, by lift_params,
    by lift_components [cmpsdXmmXmmImm8Effect_components]⟩

theorem cmpsdXmmM64Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (cmpsdXmmM64Imm8Effect p len dst am imm) (([.xmm dst, .mxcsr] : List Reg) ++ addrRegs am) []
      [.mxcsr, .xmm dst, .rip] :=
  ⟨.ofLocal cmpsdXmmM64Imm8Effect_local, by lift_reads [cmpsdXmmM64Imm8Effect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get], by lift_closed, by lift_params,
    by lift_components [cmpsdXmmM64Imm8Effect_components]⟩

end X86Proofs.Lift
