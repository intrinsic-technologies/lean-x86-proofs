import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Movapd.Generated.MX.Triple
import X86Proofs.Instructions.Movapd.Generated.XM.Triple
import X86Proofs.Instructions.Movapd.Generated.XX.Triple
import X86Proofs.Instructions.Movapd.Generated.XXRev.Triple
import X86Proofs.Lift.Sse
import X86Proofs.Program.ReadWrite.Store

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by movapdXmmXmmEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (movapdXmmXmmEffect p len dst src t) t' = _ := by lift_value [movapdXmmXmmEffect, Operand.read_xmm128_get]

@[cfg_eval] theorem_by movapdXmmXmmRevEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (movapdXmmXmmRevEffect p len dst src t) t' = _ := by lift_value [movapdXmmXmmRevEffect, Operand.read_xmm128_get]

@[cfg_eval] theorem_by movapdXmmM128Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (movapdXmmM128Effect p len dst am t) t' = _ := by lift_value [movapdXmmM128Effect, Operand.read_xmm128_get]

@[cfg_eval ↓] theorem_by movapdM128XmmEffect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (movapdM128XmmEffect p len src am t).writes).external = _ := by lift_value [movapdM128XmmEffect, storeEffect, Operand.read_xmm128_get]

end X86Proofs.Lift
