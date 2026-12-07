import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Cmpss.Generated.XMI.Triple
import X86Proofs.Instructions.Cmpss.Generated.XXI.Triple
import X86Proofs.Lift.Float
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by cmpssXmmXmmImm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (cmpssXmmXmmImm8Effect p len dst src imm t) t' = _ := by lift_value [cmpssXmmXmmImm8Effect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get, reduceCtorEq]

@[cfg_eval] theorem_by cmpssXmmXmmImm8Effect_mxcsr {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg .mxcsr).value (cmpssXmmXmmImm8Effect p len dst src imm t) t' = _ := by lift_value [cmpssXmmXmmImm8Effect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get, reduceCtorEq]

@[cfg_eval] theorem_by cmpssXmmM32Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (cmpssXmmM32Imm8Effect p len dst am imm t) t' = _ := by lift_value [cmpssXmmM32Imm8Effect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get, reduceCtorEq]

@[cfg_eval] theorem_by cmpssXmmM32Imm8Effect_mxcsr {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg .mxcsr).value (cmpssXmmM32Imm8Effect p len dst am imm t) t' = _ := by lift_value [cmpssXmmM32Imm8Effect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get, reduceCtorEq]

end X86Proofs.Lift
