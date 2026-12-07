import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Nop.Triple
import X86Proofs.Program.Effect

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem nopEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (fun _ => nopEffect p len) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [nopEffect, Effect.components])

end X86Proofs.Lift
