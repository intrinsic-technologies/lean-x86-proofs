import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Lea.Generated.RM.Triple
import X86Proofs.Instructions.Lea.Operation
import X86Proofs.Instructions.Lea.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by leaR64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (leaR64Effect p dst am t) t' = _ := by lift_value [leaR64Effect, leaLen]

@[cfg_eval] theorem leaR64Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (leaR64Effect p dst am) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [leaR64Effect_components])

@[cfg_eval] theorem_by leaR16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (leaR16Effect p len dst am t) t' = _ := by lift_value [leaR16Effect, leaSpec]

@[cfg_eval] theorem leaR16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (leaR16Effect p len dst am) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [leaR16Effect_components])

@[cfg_eval] theorem_by leaR32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (leaR32Effect p len dst am t) t' = _ := by lift_value [leaR32Effect, leaSpec]

@[cfg_eval] theorem leaR32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (leaR32Effect p len dst am) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [leaR32Effect_components])

end X86Proofs.Lift
