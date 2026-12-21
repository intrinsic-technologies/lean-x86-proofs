import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Cld.Generated.Flags.Triple
import X86Proofs.Instructions.Cld.Operation

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by cldEffect_df {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg .df).value (cldEffect p len t) t' = _ := by lift_value [cldEffect, cldSpec]

@[cfg_eval] theorem cldEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (cldEffect p len) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [cldEffect_components])

end X86Proofs.Lift
