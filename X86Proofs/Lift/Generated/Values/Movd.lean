import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Movd.Generated.MX.Triple
import X86Proofs.Instructions.Movd.Generated.RX.Triple
import X86Proofs.Instructions.Movd.Generated.XM.Triple
import X86Proofs.Instructions.Movd.Generated.XR.Triple
import X86Proofs.Lift.Sse
import X86Proofs.Program.ReadWrite.Store

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by movdXmmR32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (movdXmmR32Effect p len dst src t) t' = _ := by lift_value [movdXmmR32Effect, Operand.read_xmm128_get]

@[cfg_eval] theorem_by movdR32XmmEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (movdR32XmmEffect p len dst src t) t' = _ := by lift_value [movdR32XmmEffect, Operand.read_xmm128_get]

@[cfg_eval] theorem_by movdXmmM32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (movdXmmM32Effect p len dst am t) t' = _ := by lift_value [movdXmmM32Effect, Operand.read_xmm128_get]

@[cfg_eval ↓] theorem_by movdM32XmmEffect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (movdM32XmmEffect p len src am t).writes).external = _ := by lift_value [movdM32XmmEffect, storeEffect, Operand.read_xmm128_get]

end X86Proofs.Lift
