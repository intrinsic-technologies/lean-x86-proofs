import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Jmp.Generated.M.Triple
import X86Proofs.Instructions.Jmp.Generated.R.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval ↓] theorem_by jmpR64Effect_target {σ : Type} [PhysicalMemory σ] (r : BitVec 5) (t t' : X86.State σ) :
    EffectPart.target.value (jmpR64Effect r t) t' = _ := by lift_value [jmpR64Effect]

@[cfg_eval ↓] theorem_by jmpR64Effect_rip {σ : Type} [PhysicalMemory σ] (r : BitVec 5) (t : X86.State σ) :
    (jmpR64Effect r t).rip = _ := by lift_value [jmpR64Effect]

@[cfg_eval] theorem_by jmpR64Effect_exec (code : CodeMap) (p : BitVec 64) (r : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (JmpRegPre p r) (jmpR64Effect r) R) args mem = _ := by lift_value [Op.eval_exec_jmpReg (e := jmpR64Effect r) (by lift_no_mem [jmpR64Effect_components])]

@[cfg_eval ↓] theorem_by jmpM64Effect_target {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    EffectPart.target.value (jmpM64Effect p len am t) t' = _ := by lift_value [jmpM64Effect]

@[cfg_eval ↓] theorem_by jmpM64Effect_rip {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (jmpM64Effect p len am t).rip = _ := by lift_value [jmpM64Effect]

@[cfg_eval ↓] theorem_by jmpM64Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (JmpMemPre p len am) (jmpM64Effect p len am) R) args mem = _ := by lift_value [jmpM64Effect, Op.eval_exec_jmpMem]

end X86Proofs.Lift
