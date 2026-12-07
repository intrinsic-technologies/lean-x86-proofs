import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Movdqu.Generated.MX.Triple
import X86Proofs.Instructions.Movdqu.Generated.XM.Triple
import X86Proofs.Instructions.Movdqu.Generated.XX.Triple
import X86Proofs.Instructions.Movdqu.Generated.XXRev.Triple
import X86Proofs.Lift.Sse
import X86Proofs.Program.ReadWrite.Store

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by movdquXmmXmmEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (movdquXmmXmmEffect p len dst src t) t' = _ := by lift_value [movdquXmmXmmEffect, Operand.read_xmm128_get]

@[cfg_eval] theorem_by movdquXmmXmmRevEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (movdquXmmXmmRevEffect p len dst src t) t' = _ := by lift_value [movdquXmmXmmRevEffect, Operand.read_xmm128_get]

@[cfg_eval] theorem_by movdquXmmM128Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (movdquXmmM128Effect p len dst am t) t' = _ := by lift_value [movdquXmmM128Effect, Operand.read_xmm128_get]

@[cfg_eval ↓] theorem_by movdquM128XmmEffect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (movdquM128XmmEffect p len src am t).writes).external = _ := by lift_value [movdquM128XmmEffect, storeEffect, Operand.read_xmm128_get]

end X86Proofs.Lift
