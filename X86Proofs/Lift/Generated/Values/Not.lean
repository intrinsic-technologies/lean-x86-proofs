import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Not.Generated.M.Triple
import X86Proofs.Instructions.Not.Generated.R.Triple
import X86Proofs.Instructions.Not.Generated.R8.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by notR16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (notR16Effect p len dst t) t' = _ := by lift_value [notR16Effect]

@[cfg_eval] theorem notR16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (notR16Effect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [notR16Effect_components])

@[cfg_eval] theorem_by notR32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (notR32Effect p len dst t) t' = _ := by lift_value [notR32Effect]

@[cfg_eval] theorem notR32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (notR32Effect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [notR32Effect_components])

@[cfg_eval] theorem_by notR64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (notR64Effect p dst t) t' = _ := by lift_value [notR64Effect]

@[cfg_eval] theorem notR64Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (notR64Effect p dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [notR64Effect_components])

@[cfg_eval] theorem_by notR8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (notR8Effect p len dst t) t' = _ := by lift_value [notR8Effect]

@[cfg_eval] theorem notR8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (notR8Effect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [notR8Effect_components])

@[cfg_eval] theorem_by notR8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (notR8NoRexEffect p len 0 t) t' = _ := by lift_value [notR8NoRexEffect, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by notR8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (notR8NoRexEffect p len 1 t) t' = _ := by lift_value [notR8NoRexEffect, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by notR8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (notR8NoRexEffect p len 2 t) t' = _ := by lift_value [notR8NoRexEffect, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by notR8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (notR8NoRexEffect p len 3 t) t' = _ := by lift_value [notR8NoRexEffect, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by notR8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (notR8NoRexEffect p len 4 t) t' = _ := by lift_value [notR8NoRexEffect, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by notR8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (notR8NoRexEffect p len 5 t) t' = _ := by lift_value [notR8NoRexEffect, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by notR8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (notR8NoRexEffect p len 6 t) t' = _ := by lift_value [notR8NoRexEffect, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by notR8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (notR8NoRexEffect p len 7 t) t' = _ := by lift_value [notR8NoRexEffect, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem notR8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (notR8NoRexEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [notR8NoRexEffect_components])

@[cfg_eval ↓] theorem_by notMEffect16_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (notMEffect p len 16 am t).writes).external = _ := by lift_value [notMEffect]

@[cfg_eval ↓] theorem_by notMEffect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (notMEffect p len 16 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [notMEffect]
  · simp only [notMEffect_components]; rfl

@[cfg_eval ↓] theorem_by notMEffect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (notMEffect p len 32 am t).writes).external = _ := by lift_value [notMEffect]

@[cfg_eval ↓] theorem_by notMEffect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (notMEffect p len 32 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [notMEffect]
  · simp only [notMEffect_components]; rfl

@[cfg_eval ↓] theorem_by notMEffect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (notMEffect p len 64 am t).writes).external = _ := by lift_value [notMEffect]

@[cfg_eval ↓] theorem_by notMEffect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (notMEffect p len 64 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [notMEffect]
  · simp only [notMEffect_components]; rfl

@[cfg_eval ↓] theorem_by notMEffect8_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (notMEffect p len 8 am t).writes).external = _ := by lift_value [notMEffect]

@[cfg_eval ↓] theorem_by notMEffect8_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (notMEffect p len 8 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [notMEffect]
  · simp only [notMEffect_components]; rfl

end X86Proofs.Lift
