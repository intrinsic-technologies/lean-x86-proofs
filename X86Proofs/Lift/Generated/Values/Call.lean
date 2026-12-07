import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Call.Triple
import X86Proofs.Program.ReadWrite.Stack

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by callEffect_rsp {σ : Type} [PhysicalMemory σ] (target : BitVec 64) (ret : BitVec 64) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 4)).value (callEffect (fun _ => target) ret t) t' = _ := by lift_value [callEffect, pushEffect]

@[cfg_eval] theorem_by callEffect_exec (code : CodeMap) (p : BitVec 64) (target : BitVec 64) (ret : BitVec 64) (len : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (PushPre p len) (callEffect (fun _ => target) ret) R) args mem = _ := by lift_value [Op.eval_exec_push]

@[cfg_eval] theorem_by retEffect_rsp {σ : Type} [PhysicalMemory σ]  (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 4)).value (retEffect t) t' = _ := by lift_value [retEffect]

@[cfg_eval] theorem_by retEffect_target {σ : Type} [PhysicalMemory σ]  (t t' : X86.State σ) :
    EffectPart.target.value (retEffect t) t' = _ := by lift_value [retEffect]

@[cfg_eval] theorem_by retEffect_exec (code : CodeMap) (p : BitVec 64) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (RetPre p) (retEffect) R) args mem = _ := by lift_value [Op.eval_exec_ret (e := retEffect) (by lift_no_mem [retEffect_components])]

@[cfg_eval ↓] theorem_by callRegEffect_rsp {σ : Type} [PhysicalMemory σ] (r : BitVec 5) (ret : BitVec 64) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 4)).value (callEffect (fun s => (Operand.reg r : Operand 64).read s) ret t) t' = _ := by lift_value [callEffect, pushEffect]

@[cfg_eval ↓] theorem_by callRegEffect_target {σ : Type} [PhysicalMemory σ] (r : BitVec 5) (ret : BitVec 64) (t t' : X86.State σ) :
    EffectPart.target.value (callEffect (fun s => (Operand.reg r : Operand 64).read s) ret t) t' = _ := by lift_value [callEffect, pushEffect]

@[cfg_eval ↓] theorem_by callRegEffect_rip {σ : Type} [PhysicalMemory σ] (r : BitVec 5) (ret : BitVec 64) (t : X86.State σ) :
    (callEffect (fun s => (Operand.reg r : Operand 64).read s) ret t).rip = _ := by lift_value [callEffect, pushEffect]

@[cfg_eval] theorem_by callRegEffect_exec (code : CodeMap) (p : BitVec 64) (r : BitVec 5) (ret : BitVec 64) (len : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (CallPre p len (fun s => (Operand.reg r : Operand 64).read s)) (callEffect (fun s => (Operand.reg r : Operand 64).read s) ret) R) args mem = _ := by lift_value [Op.eval_exec_call]

@[cfg_eval ↓] theorem_by callMemEffect_rsp {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 4)).value (callEffect (callMemPtr p am) (p + BitVec.ofNat 64 (callMemLen am)) t) t' = _ := by lift_value [callEffect, pushEffect, callMemPtr, callMemLen]

@[cfg_eval ↓] theorem_by callMemEffect_target {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (am : AddrMode) (t t' : X86.State σ) :
    EffectPart.target.value (callEffect (callMemPtr p am) (p + BitVec.ofNat 64 (callMemLen am)) t) t' = _ := by lift_value [callEffect, pushEffect, callMemPtr, callMemLen]

@[cfg_eval ↓] theorem_by callMemEffect_rip {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (am : AddrMode) (t : X86.State σ) :
    (callEffect (callMemPtr p am) (p + BitVec.ofNat 64 (callMemLen am)) t).rip = _ := by lift_value [callEffect, pushEffect, callMemPtr, callMemLen]

@[cfg_eval ↓] theorem_by callMemEffect_exec (code : CodeMap) (p : BitVec 64) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (CallMemPre p am) (callEffect (callMemPtr p am) (p + BitVec.ofNat 64 (callMemLen am))) R) args mem = _ := by lift_value [callEffect, pushEffect, callMemPtr, callMemLen, Op.eval_exec_callMem]

@[cfg_eval ↓] theorem_by callMemRexEffect_rsp {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 4)).value (callEffect (callMemRexPtr p am) (p + BitVec.ofNat 64 (callMemRexLen am)) t) t' = _ := by lift_value [callEffect, pushEffect, callMemRexPtr, callMemRexLen]

@[cfg_eval ↓] theorem_by callMemRexEffect_target {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (am : AddrMode) (t t' : X86.State σ) :
    EffectPart.target.value (callEffect (callMemRexPtr p am) (p + BitVec.ofNat 64 (callMemRexLen am)) t) t' = _ := by lift_value [callEffect, pushEffect, callMemRexPtr, callMemRexLen]

@[cfg_eval ↓] theorem_by callMemRexEffect_rip {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (am : AddrMode) (t : X86.State σ) :
    (callEffect (callMemRexPtr p am) (p + BitVec.ofNat 64 (callMemRexLen am)) t).rip = _ := by lift_value [callEffect, pushEffect, callMemRexPtr, callMemRexLen]

@[cfg_eval ↓] theorem_by callMemRexEffect_exec (code : CodeMap) (p : BitVec 64) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (CallMemRexPre p am) (callEffect (callMemRexPtr p am) (p + BitVec.ofNat 64 (callMemRexLen am))) R) args mem = _ := by lift_value [callEffect, pushEffect, callMemRexPtr, callMemRexLen, Op.eval_exec_callMemRex]

end X86Proofs.Lift
