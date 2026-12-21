import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Psrlq.Generated.Imm8.Triple
import X86Proofs.Instructions.Psrlq.Generated.XM.Triple
import X86Proofs.Instructions.Psrlq.Generated.XX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by psrlqXmmXmmEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (psrlqXmmXmmEffect p len dst src t) t' = _ := by lift_value [psrlqXmmXmmEffect, Operand.read_xmm128_get]

@[cfg_eval] theorem_by psrlqXmmM128Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (psrlqXmmM128Effect p len dst am t) t' = _ := by lift_value [psrlqXmmM128Effect, Operand.read_xmm128_get]

@[cfg_eval] theorem_by psrlqXmmImm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (psrlqXmmImm8Effect p len dst imm t) t' = _ := by lift_value [psrlqXmmImm8Effect, Operand.read_xmm128_get]

end X86Proofs.Lift
