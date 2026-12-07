import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Movups.Generated.MX.Triple
import X86Proofs.Instructions.Movups.Generated.XM.Triple
import X86Proofs.Instructions.Movups.Generated.XX.Triple
import X86Proofs.Instructions.Movups.Generated.XXRev.Triple
import X86Proofs.Instructions.Movups.Triple
import X86Proofs.Lift.Sse
import X86Proofs.Program.ReadWrite.Store

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by movupsXmmXmmEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (movupsXmmXmmEffect p len dst src t) t' = _ := by lift_value [movupsXmmXmmEffect, Operand.read_xmm128_get]

@[cfg_eval] theorem_by movupsXmmXmmRevEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (movupsXmmXmmRevEffect p len dst src t) t' = _ := by lift_value [movupsXmmXmmRevEffect, Operand.read_xmm128_get]

@[cfg_eval ↓] theorem_by movupsM128XmmEffect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (movupsM128XmmEffect p len src am t).writes).external = _ := by lift_value [movupsM128XmmEffect, storeEffect, Operand.read_xmm128_get]

@[cfg_eval] theorem_by movupsXmmM128Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (movupsXmmM128Effect p len dst am t) t' = _ := by lift_value [movupsXmmM128Effect, Operand.read_xmm128_get]

end X86Proofs.Lift
