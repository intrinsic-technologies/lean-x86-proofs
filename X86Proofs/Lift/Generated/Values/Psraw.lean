import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Psraw.Generated.Imm8.Triple
import X86Proofs.Instructions.Psraw.Generated.XM.Triple
import X86Proofs.Instructions.Psraw.Generated.XX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by psrawXmmXmmEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (psrawXmmXmmEffect p len dst src t) t' = _ := by lift_value [psrawXmmXmmEffect, Operand.read_xmm128_get]

@[cfg_eval] theorem_by psrawXmmM128Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (psrawXmmM128Effect p len dst am t) t' = _ := by lift_value [psrawXmmM128Effect, Operand.read_xmm128_get]

@[cfg_eval] theorem_by psrawXmmImm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (psrawXmmImm8Effect p len dst imm t) t' = _ := by lift_value [psrawXmmImm8Effect, Operand.read_xmm128_get]

end X86Proofs.Lift
