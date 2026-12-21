import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Psllq.Generated.Imm8.Triple
import X86Proofs.Instructions.Psllq.Generated.XM.Triple
import X86Proofs.Instructions.Psllq.Generated.XX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by psllqXmmXmmEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (psllqXmmXmmEffect p len dst src t) t' = _ := by lift_value [psllqXmmXmmEffect, Operand.read_xmm128_get]

@[cfg_eval] theorem_by psllqXmmM128Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (psllqXmmM128Effect p len dst am t) t' = _ := by lift_value [psllqXmmM128Effect, Operand.read_xmm128_get]

@[cfg_eval] theorem_by psllqXmmImm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (psllqXmmImm8Effect p len dst imm t) t' = _ := by lift_value [psllqXmmImm8Effect, Operand.read_xmm128_get]

end X86Proofs.Lift
