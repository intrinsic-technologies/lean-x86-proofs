import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Movss.Generated.MX.Triple
import X86Proofs.Instructions.Movss.Generated.XM.Triple
import X86Proofs.Instructions.Movss.Generated.XX.Triple
import X86Proofs.Instructions.Movss.Generated.XXRev.Triple
import X86Proofs.Lift.Sse
import X86Proofs.Program.ReadWrite.Store

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by movssXmmXmmEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (movssXmmXmmEffect p len dst src t) t' = _ := by lift_value [movssXmmXmmEffect, Operand.read_xmm128_get]

@[cfg_eval] theorem_by movssXmmXmmRevEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (movssXmmXmmRevEffect p len dst src t) t' = _ := by lift_value [movssXmmXmmRevEffect, Operand.read_xmm128_get]

@[cfg_eval] theorem_by movssXmmM32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (movssXmmM32Effect p len dst am t) t' = _ := by lift_value [movssXmmM32Effect, Operand.read_xmm128_get]

@[cfg_eval ↓] theorem_by movssM32XmmEffect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (movssM32XmmEffect p len src am t).writes).external = _ := by lift_value [movssM32XmmEffect, storeEffect, Operand.read_xmm128_get]

end X86Proofs.Lift
