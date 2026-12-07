import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Cvttpd2dq.Generated.XM.Triple
import X86Proofs.Instructions.Cvttpd2dq.Generated.XX.Triple
import X86Proofs.Lift.Float
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by cvttpd2dqXmmXmmEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (cvttpd2dqXmmXmmEffect p len dst src t) t' = _ := by lift_value [cvttpd2dqXmmXmmEffect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get, reduceCtorEq]

@[cfg_eval] theorem_by cvttpd2dqXmmXmmEffect_mxcsr {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg .mxcsr).value (cvttpd2dqXmmXmmEffect p len dst src t) t' = _ := by lift_value [cvttpd2dqXmmXmmEffect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get, reduceCtorEq]

@[cfg_eval] theorem_by cvttpd2dqXmmM128Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (cvttpd2dqXmmM128Effect p len dst am t) t' = _ := by lift_value [cvttpd2dqXmmM128Effect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get, reduceCtorEq]

@[cfg_eval] theorem_by cvttpd2dqXmmM128Effect_mxcsr {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg .mxcsr).value (cvttpd2dqXmmM128Effect p len dst am t) t' = _ := by lift_value [cvttpd2dqXmmM128Effect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get, reduceCtorEq]

end X86Proofs.Lift
