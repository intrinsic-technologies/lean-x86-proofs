import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Cmppd.Generated.XMI.Triple
import X86Proofs.Instructions.Cmppd.Generated.XXI.Triple
import X86Proofs.Lift.Float
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem cmppdXmmXmmImm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (cmppdXmmXmmImm8Effect p len dst src imm) ([.xmm dst, .xmm src, .mxcsr]) []
      [.mxcsr, .xmm dst, .rip] :=
  ⟨.ofLocal cmppdXmmXmmImm8Effect_local, by lift_reads [cmppdXmmXmmImm8Effect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get], by lift_closed, by lift_params,
    by lift_components [cmppdXmmXmmImm8Effect_components]⟩

theorem cmppdXmmM128Imm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (cmppdXmmM128Imm8Effect p len dst am imm) (([.xmm dst, .mxcsr] : List Reg) ++ addrRegs am) []
      [.mxcsr, .xmm dst, .rip] :=
  ⟨.ofLocal cmppdXmmM128Imm8Effect_local, by lift_reads [cmppdXmmM128Imm8Effect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get], by lift_closed, by lift_params,
    by lift_components [cmppdXmmM128Imm8Effect_components]⟩

end X86Proofs.Lift
