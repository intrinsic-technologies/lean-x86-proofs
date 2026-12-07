import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Movupd.Generated.MX.Triple
import X86Proofs.Instructions.Movupd.Generated.XM.Triple
import X86Proofs.Instructions.Movupd.Generated.XX.Triple
import X86Proofs.Instructions.Movupd.Generated.XXRev.Triple
import X86Proofs.Lift.Sse
import X86Proofs.Program.ReadWrite.Store

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by movupdXmmXmmEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (movupdXmmXmmEffect p len dst src t) t' = _ := by lift_value [movupdXmmXmmEffect, Operand.read_xmm128_get]

@[cfg_eval] theorem_by movupdXmmXmmRevEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (movupdXmmXmmRevEffect p len dst src t) t' = _ := by lift_value [movupdXmmXmmRevEffect, Operand.read_xmm128_get]

@[cfg_eval] theorem_by movupdXmmM128Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (movupdXmmM128Effect p len dst am t) t' = _ := by lift_value [movupdXmmM128Effect, Operand.read_xmm128_get]

@[cfg_eval ↓] theorem_by movupdM128XmmEffect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (movupdM128XmmEffect p len src am t).writes).external = _ := by lift_value [movupdM128XmmEffect, storeEffect, Operand.read_xmm128_get]

end X86Proofs.Lift
