import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Movmskpd.Generated.RX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by movmskpdR32XmmEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (movmskpdR32XmmEffect p len dst src t) t' = _ := by lift_value [movmskpdR32XmmEffect, Operand.read_xmm128_get]

end X86Proofs.Lift
