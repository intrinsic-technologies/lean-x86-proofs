import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Psubusb.Generated.XM.Triple
import X86Proofs.Instructions.Psubusb.Generated.XX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by psubusbXmmXmmEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (psubusbXmmXmmEffect p len dst src t) t' = _ := by lift_value [psubusbXmmXmmEffect, Operand.read_xmm128_get]

@[cfg_eval] theorem_by psubusbXmmM128Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (psubusbXmmM128Effect p len dst am t) t' = _ := by lift_value [psubusbXmmM128Effect, Operand.read_xmm128_get]

end X86Proofs.Lift
