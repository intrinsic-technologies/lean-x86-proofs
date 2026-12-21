import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Push.Generated.Imm32.Triple
import X86Proofs.Instructions.Push.Generated.Imm8.Triple
import X86Proofs.Instructions.Push.Generated.M.Triple
import X86Proofs.Instructions.Push.Triple
import X86Proofs.Program.ReadWrite.Stack

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by pushR64Effect_rsp {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 4)).value (pushR64Effect p len src t) t' = _ := by lift_value [pushR64Effect, pushEffect]

@[cfg_eval] theorem_by pushR64Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (PushPre p len) (pushR64Effect p len src) R) args mem = _ := by lift_value [pushR64Effect, Op.eval_exec_push]

@[cfg_eval] theorem_by pushImm8Effect_rsp {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 4)).value (pushImm8Effect p len imm t) t' = _ := by lift_value [pushImm8Effect, pushEffect]

@[cfg_eval] theorem_by pushImm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (PushPre p len) (pushImm8Effect p len imm) R) args mem = _ := by lift_value [pushImm8Effect, Op.eval_exec_push]

@[cfg_eval] theorem_by pushImm32Effect_rsp {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 4)).value (pushImm32Effect p len imm t) t' = _ := by lift_value [pushImm32Effect, pushEffect]

@[cfg_eval] theorem_by pushImm32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (PushPre p len) (pushImm32Effect p len imm) R) args mem = _ := by lift_value [pushImm32Effect, Op.eval_exec_push]

@[cfg_eval] theorem_by pushM64Effect_rsp {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 4)).value (pushM64Effect p len am t) t' = _ := by lift_value [pushM64Effect, pushEffect]

@[cfg_eval ↓] theorem_by pushM64Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (PushMemPre p len am) (pushM64Effect p len am) R) args mem = _ := by lift_value [Op.eval_exec_pushMem]

end X86Proofs.Lift
