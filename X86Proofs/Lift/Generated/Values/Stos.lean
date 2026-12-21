import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Stos.Generated.Rep.Triple
import X86Proofs.Lift.Lemma.Rep
import X86Proofs.Lift.Rep

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by repStosbEffect_rdi (p : BitVec 64) (t t' : RamState) :
    (EffectPart.reg (.gpr 7)).value (repStosbEffect p t) t' = _ := by lift_value [repStosbEffect, Nat.one_mul]

@[cfg_eval] theorem_by repStosbEffect_rcx (p : BitVec 64) (t t' : RamState) :
    (EffectPart.reg (.gpr 1)).value (repStosbEffect p t) t' = _ := by lift_value [repStosbEffect, Nat.one_mul]

@[cfg_eval] theorem_by repStoswEffect_rdi (p : BitVec 64) (t t' : RamState) :
    (EffectPart.reg (.gpr 7)).value (repStoswEffect p t) t' = _ := by lift_value [repStoswEffect, Nat.one_mul]

@[cfg_eval] theorem_by repStoswEffect_rcx (p : BitVec 64) (t t' : RamState) :
    (EffectPart.reg (.gpr 1)).value (repStoswEffect p t) t' = _ := by lift_value [repStoswEffect, Nat.one_mul]

@[cfg_eval] theorem_by repStosdEffect_rdi (p : BitVec 64) (t t' : RamState) :
    (EffectPart.reg (.gpr 7)).value (repStosdEffect p t) t' = _ := by lift_value [repStosdEffect, Nat.one_mul]

@[cfg_eval] theorem_by repStosdEffect_rcx (p : BitVec 64) (t t' : RamState) :
    (EffectPart.reg (.gpr 1)).value (repStosdEffect p t) t' = _ := by lift_value [repStosdEffect, Nat.one_mul]

@[cfg_eval] theorem_by repStosqEffect_rdi (p : BitVec 64) (t t' : RamState) :
    (EffectPart.reg (.gpr 7)).value (repStosqEffect p t) t' = _ := by lift_value [repStosqEffect, Nat.one_mul]

@[cfg_eval] theorem_by repStosqEffect_rcx (p : BitVec 64) (t t' : RamState) :
    (EffectPart.reg (.gpr 1)).value (repStosqEffect p t) t' = _ := by lift_value [repStosqEffect, Nat.one_mul]

end X86Proofs.Lift
