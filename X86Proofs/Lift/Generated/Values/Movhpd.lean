import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Movhpd.Generated.MX.Triple
import X86Proofs.Instructions.Movhpd.Generated.XM.Triple
import X86Proofs.Lift.Sse
import X86Proofs.Program.ReadWrite.Store

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by movhpdXmmM64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (movhpdXmmM64Effect p len dst am t) t' = _ := by lift_value [movhpdXmmM64Effect, Operand.read_xmm128_get]

@[cfg_eval ↓] theorem_by movhpdM64XmmEffect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (movhpdM64XmmEffect p len src am t).writes).external = _ := by lift_value [movhpdM64XmmEffect, storeEffect, Operand.read_xmm128_get]

end X86Proofs.Lift
