import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Bswap.Generated.R.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by bswapR32Effect_r {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (r : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr r)).value (bswapR32Effect p len r t) t' = _ := by lift_value [bswapR32Effect]

@[cfg_eval] theorem bswapR32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (r : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (bswapR32Effect p len r) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [bswapR32Effect_components])

@[cfg_eval] theorem_by bswapR64Effect_r {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (r : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr r)).value (bswapR64Effect p len r t) t' = _ := by lift_value [bswapR64Effect]

@[cfg_eval] theorem bswapR64Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (r : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (bswapR64Effect p len r) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [bswapR64Effect_components])

end X86Proofs.Lift
