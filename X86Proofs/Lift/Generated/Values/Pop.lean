import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Pop.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by popR64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (popR64Effect p len dst t) t' = _ := by lift_value [popR64Effect]

@[cfg_eval] theorem_by popR64Effect_rsp {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 4)).value (popR64Effect p len dst t) t' = _ := by lift_value [popR64Effect]

@[cfg_eval] theorem_by popR64Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (PopPre p) (popR64Effect p len dst) R) args mem = _ := by lift_value [Op.eval_exec_load (e := popR64Effect p len dst) (by lift_no_mem [popR64Effect_components])]

end X86Proofs.Lift
