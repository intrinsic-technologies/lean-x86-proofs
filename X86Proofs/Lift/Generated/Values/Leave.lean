import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Leave.Generated.Frame.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by leaveEffect_rsp {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 4)).value (leaveEffect p len t) t' = _ := by lift_value [leaveEffect]

@[cfg_eval] theorem_by leaveEffect_rbp {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 5)).value (leaveEffect p len t) t' = _ := by lift_value [leaveEffect]

@[cfg_eval] theorem_by leaveEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LeavePre p) (leaveEffect p len) R) args mem = _ := by lift_value [Op.eval_exec_load (e := leaveEffect p len) (by lift_no_mem [leaveEffect_components])]

end X86Proofs.Lift
