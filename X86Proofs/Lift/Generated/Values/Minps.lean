import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Minps.Generated.XM.Triple
import X86Proofs.Instructions.Minps.Generated.XX.Triple
import X86Proofs.Lift.Float
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by minpsXmmXmmEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (minpsXmmXmmEffect p len dst src t) t' = _ := by lift_value [minpsXmmXmmEffect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get, reduceCtorEq]

@[cfg_eval] theorem_by minpsXmmXmmEffect_mxcsr {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg .mxcsr).value (minpsXmmXmmEffect p len dst src t) t' = _ := by lift_value [minpsXmmXmmEffect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get, reduceCtorEq]

@[cfg_eval] theorem_by minpsXmmM128Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (minpsXmmM128Effect p len dst am t) t' = _ := by lift_value [minpsXmmM128Effect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get, reduceCtorEq]

@[cfg_eval] theorem_by minpsXmmM128Effect_mxcsr {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg .mxcsr).value (minpsXmmM128Effect p len dst am t) t' = _ := by lift_value [minpsXmmM128Effect, Operand.read_xmm128_get, Operand.read_xmm64_get, Operand.read_xmm32_get, mxcsr_get, reduceCtorEq]

end X86Proofs.Lift
