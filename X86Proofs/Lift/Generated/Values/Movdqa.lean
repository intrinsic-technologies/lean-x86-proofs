import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Movdqa.Generated.MX.Triple
import X86Proofs.Instructions.Movdqa.Generated.XM.Triple
import X86Proofs.Instructions.Movdqa.Generated.XX.Triple
import X86Proofs.Instructions.Movdqa.Generated.XXRev.Triple
import X86Proofs.Lift.Sse
import X86Proofs.Program.ReadWrite.Store

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by movdqaXmmXmmEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (movdqaXmmXmmEffect p len dst src t) t' = _ := by lift_value [movdqaXmmXmmEffect, Operand.read_xmm128_get]

@[cfg_eval] theorem_by movdqaXmmXmmRevEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (movdqaXmmXmmRevEffect p len dst src t) t' = _ := by lift_value [movdqaXmmXmmRevEffect, Operand.read_xmm128_get]

@[cfg_eval] theorem_by movdqaXmmM128Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (movdqaXmmM128Effect p len dst am t) t' = _ := by lift_value [movdqaXmmM128Effect, Operand.read_xmm128_get]

@[cfg_eval ↓] theorem_by movdqaM128XmmEffect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (movdqaM128XmmEffect p len src am t).writes).external = _ := by lift_value [movdqaM128XmmEffect, storeEffect, Operand.read_xmm128_get]

end X86Proofs.Lift
