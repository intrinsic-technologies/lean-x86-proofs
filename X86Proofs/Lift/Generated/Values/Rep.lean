import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Movs.RepTriple
import X86Proofs.Lift.Lemma.Rep
import X86Proofs.Lift.Rep

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by repMovsqEffect_rsi (p : BitVec 64) (t t' : RamState) :
    (EffectPart.reg (.gpr 6)).value (repMovsqEffect p t) t' = _ := by lift_value [repMovsqEffect, Nat.one_mul]

@[cfg_eval] theorem_by repMovsqEffect_rdi (p : BitVec 64) (t t' : RamState) :
    (EffectPart.reg (.gpr 7)).value (repMovsqEffect p t) t' = _ := by lift_value [repMovsqEffect, Nat.one_mul]

@[cfg_eval] theorem_by repMovsqEffect_rcx (p : BitVec 64) (t t' : RamState) :
    (EffectPart.reg (.gpr 1)).value (repMovsqEffect p t) t' = _ := by lift_value [repMovsqEffect, Nat.one_mul]

end X86Proofs.Lift
