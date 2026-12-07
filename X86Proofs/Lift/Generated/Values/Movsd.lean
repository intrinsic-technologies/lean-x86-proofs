import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Movsd.Generated.MX.Triple
import X86Proofs.Instructions.Movsd.Generated.XM.Triple
import X86Proofs.Instructions.Movsd.Generated.XX.Triple
import X86Proofs.Instructions.Movsd.Generated.XXRev.Triple
import X86Proofs.Lift.Sse
import X86Proofs.Program.ReadWrite.Store

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by movsdXmmXmmEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (movsdXmmXmmEffect p len dst src t) t' = _ := by lift_value [movsdXmmXmmEffect, Operand.read_xmm128_get]

@[cfg_eval] theorem_by movsdXmmXmmRevEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (movsdXmmXmmRevEffect p len dst src t) t' = _ := by lift_value [movsdXmmXmmRevEffect, Operand.read_xmm128_get]

@[cfg_eval] theorem_by movsdXmmM64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (movsdXmmM64Effect p len dst am t) t' = _ := by lift_value [movsdXmmM64Effect, Operand.read_xmm128_get]

@[cfg_eval ↓] theorem_by movsdM64XmmEffect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (movsdM64XmmEffect p len src am t).writes).external = _ := by lift_value [movsdM64XmmEffect, storeEffect, Operand.read_xmm128_get]

end X86Proofs.Lift
