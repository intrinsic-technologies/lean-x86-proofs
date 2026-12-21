import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Pcmpeqb.Generated.XM.Triple
import X86Proofs.Instructions.Pcmpeqb.Generated.XX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by pcmpeqbXmmXmmEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (pcmpeqbXmmXmmEffect p len dst src t) t' = _ := by lift_value [pcmpeqbXmmXmmEffect, Operand.read_xmm128_get]

@[cfg_eval] theorem_by pcmpeqbXmmM128Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (pcmpeqbXmmM128Effect p len dst am t) t' = _ := by lift_value [pcmpeqbXmmM128Effect, Operand.read_xmm128_get]

end X86Proofs.Lift
