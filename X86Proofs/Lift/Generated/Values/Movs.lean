import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Movs.Generated.Rep.Triple
import X86Proofs.Instructions.Movs.Triple
import X86Proofs.Lift.Lemma.Rep
import X86Proofs.Lift.Rep

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by repMovsbEffect_rsi (p : BitVec 64) (t t' : RamState) :
    (EffectPart.reg (.gpr 6)).value (repMovsbEffect p t) t' = _ := by lift_value [repMovsbEffect, Nat.one_mul]

@[cfg_eval] theorem_by repMovsbEffect_rdi (p : BitVec 64) (t t' : RamState) :
    (EffectPart.reg (.gpr 7)).value (repMovsbEffect p t) t' = _ := by lift_value [repMovsbEffect, Nat.one_mul]

@[cfg_eval] theorem_by repMovsbEffect_rcx (p : BitVec 64) (t t' : RamState) :
    (EffectPart.reg (.gpr 1)).value (repMovsbEffect p t) t' = _ := by lift_value [repMovsbEffect, Nat.one_mul]

@[cfg_eval] theorem_by repMovsdEffect_rsi (p : BitVec 64) (t t' : RamState) :
    (EffectPart.reg (.gpr 6)).value (repMovsdEffect p t) t' = _ := by lift_value [repMovsdEffect, Nat.one_mul]

@[cfg_eval] theorem_by repMovsdEffect_rdi (p : BitVec 64) (t t' : RamState) :
    (EffectPart.reg (.gpr 7)).value (repMovsdEffect p t) t' = _ := by lift_value [repMovsdEffect, Nat.one_mul]

@[cfg_eval] theorem_by repMovsdEffect_rcx (p : BitVec 64) (t t' : RamState) :
    (EffectPart.reg (.gpr 1)).value (repMovsdEffect p t) t' = _ := by lift_value [repMovsdEffect, Nat.one_mul]

@[cfg_eval] theorem_by movsbEffect_rsi (p : BitVec 64) (t t' : RamState) :
    (EffectPart.reg (.gpr 6)).value (movsbEffect p t) t' = _ := by lift_value [movsbEffect]

@[cfg_eval] theorem_by movsbEffect_rdi (p : BitVec 64) (t t' : RamState) :
    (EffectPart.reg (.gpr 7)).value (movsbEffect p t) t' = _ := by lift_value [movsbEffect]

end X86Proofs.Lift
