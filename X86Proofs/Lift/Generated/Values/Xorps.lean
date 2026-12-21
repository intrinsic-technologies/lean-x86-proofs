import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Xorps.Generated.DataLoad.Triple
import X86Proofs.Instructions.Xorps.Triple
import X86Proofs.Instructions.XorpsLoad.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by xorpsXmmXmmEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (xorpsXmmXmmEffect p len dst src t) t' = _ := by lift_value [xorpsXmmXmmEffect, Operand.read_xmm128_get]

@[cfg_eval high] theorem_by xorpsXmmXmmEffect_self_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (xorpsXmmXmmEffect p len dst dst t) t' = _ := by lift_value [xorpsXmmXmmEffect, Operand.read_xmm128_get, BitVec.xor_self]

@[cfg_eval] theorem_by xorpsXmmM128Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (xorpsXmmM128Effect p len dst am t) t' = _ := by lift_value [xorpsXmmM128Effect, Operand.read_xmm128_get]

end X86Proofs.Lift
