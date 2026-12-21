import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Std.Generated.Flags.Triple
import X86Proofs.Instructions.Std.Operation

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by stdEffect_df {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg .df).value (stdEffect p len t) t' = _ := by lift_value [stdEffect, stdSpec]

@[cfg_eval] theorem stdEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (stdEffect p len) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [stdEffect_components])

end X86Proofs.Lift
