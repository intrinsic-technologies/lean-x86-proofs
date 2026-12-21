import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Paddd.Generated.XM.Triple
import X86Proofs.Instructions.Paddd.Generated.XX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by padddXmmXmmEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (padddXmmXmmEffect p len dst src t) t' = _ := by lift_value [padddXmmXmmEffect, Operand.read_xmm128_get]

@[cfg_eval] theorem_by padddXmmM128Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (padddXmmM128Effect p len dst am t) t' = _ := by lift_value [padddXmmM128Effect, Operand.read_xmm128_get]

end X86Proofs.Lift
