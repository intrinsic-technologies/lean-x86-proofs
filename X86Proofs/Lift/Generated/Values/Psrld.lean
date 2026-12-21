import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Psrld.Generated.Imm8.Triple
import X86Proofs.Instructions.Psrld.Generated.XM.Triple
import X86Proofs.Instructions.Psrld.Generated.XX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by psrldXmmXmmEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (psrldXmmXmmEffect p len dst src t) t' = _ := by lift_value [psrldXmmXmmEffect, Operand.read_xmm128_get]

@[cfg_eval] theorem_by psrldXmmM128Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (psrldXmmM128Effect p len dst am t) t' = _ := by lift_value [psrldXmmM128Effect, Operand.read_xmm128_get]

@[cfg_eval] theorem_by psrldXmmImm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.xmm dst)).value (psrldXmmImm8Effect p len dst imm t) t' = _ := by lift_value [psrldXmmImm8Effect, Operand.read_xmm128_get]

end X86Proofs.Lift
