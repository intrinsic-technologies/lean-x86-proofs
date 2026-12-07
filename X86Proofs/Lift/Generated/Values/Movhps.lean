import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Movhps.Generated.MX.Triple
import X86Proofs.Instructions.Movhps.Generated.XM.Triple
import X86Proofs.Lift.Sse
import X86Proofs.Program.ReadWrite.Store

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by movhpsXmmM64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (movhpsXmmM64Effect p len dst am t) t' = _ := by lift_value [movhpsXmmM64Effect, Operand.read_xmm128_get]

@[cfg_eval ↓] theorem_by movhpsM64XmmEffect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (movhpsM64XmmEffect p len src am t).writes).external = _ := by lift_value [movhpsM64XmmEffect, storeEffect, Operand.read_xmm128_get]

end X86Proofs.Lift
