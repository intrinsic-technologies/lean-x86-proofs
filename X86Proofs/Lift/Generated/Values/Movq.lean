import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Movq.Generated.MX.Triple
import X86Proofs.Instructions.Movq.Generated.MX7E.Triple
import X86Proofs.Instructions.Movq.Generated.RX.Triple
import X86Proofs.Instructions.Movq.Generated.XM.Triple
import X86Proofs.Instructions.Movq.Generated.XM6E.Triple
import X86Proofs.Instructions.Movq.Generated.XR.Triple
import X86Proofs.Instructions.Movq.Generated.XX.Triple
import X86Proofs.Instructions.Movq.Generated.XXRev.Triple
import X86Proofs.Lift.Sse
import X86Proofs.Program.ReadWrite.Store

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by movqXmmR64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (movqXmmR64Effect p len dst src t) t' = _ := by lift_value [movqXmmR64Effect, Operand.read_xmm128_get]

@[cfg_eval] theorem_by movqR64XmmEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (movqR64XmmEffect p len dst src t) t' = _ := by lift_value [movqR64XmmEffect, Operand.read_xmm128_get]

@[cfg_eval] theorem_by movqXmmXmmEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (movqXmmXmmEffect p len dst src t) t' = _ := by lift_value [movqXmmXmmEffect, Operand.read_xmm128_get]

@[cfg_eval] theorem_by movqXmmXmmRevEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (movqXmmXmmRevEffect p len dst src t) t' = _ := by lift_value [movqXmmXmmRevEffect, Operand.read_xmm128_get]

@[cfg_eval] theorem_by movqXmmM64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (movqXmmM64Effect p len dst am t) t' = _ := by lift_value [movqXmmM64Effect, Operand.read_xmm128_get]

@[cfg_eval] theorem_by movqXmmM64RexwEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (movqXmmM64RexwEffect p len dst am t) t' = _ := by lift_value [movqXmmM64RexwEffect, Operand.read_xmm128_get]

@[cfg_eval ↓] theorem_by movqM64XmmEffect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (movqM64XmmEffect p len src am t).writes).external = _ := by lift_value [movqM64XmmEffect, storeEffect, Operand.read_xmm128_get]

@[cfg_eval ↓] theorem_by movqM64XmmRexwEffect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (movqM64XmmRexwEffect p len src am t).writes).external = _ := by lift_value [movqM64XmmRexwEffect, storeEffect, Operand.read_xmm128_get]

end X86Proofs.Lift
