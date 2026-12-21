import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Xadd.Generated.M8R8.Triple
import X86Proofs.Instructions.Xadd.Generated.MR.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by xaddMREffect16_src {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr src)).value (xaddMREffect p len 16 src am t) t' = _ := by lift_value [xaddMREffect]

@[cfg_eval] theorem_by xaddMREffect16_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xaddMREffect p len 16 src am t) t' = _ := by lift_value [xaddMREffect]

@[cfg_eval] theorem_by xaddMREffect16_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xaddMREffect p len 16 src am t) t' = _ := by lift_value [xaddMREffect]

@[cfg_eval] theorem_by xaddMREffect16_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (xaddMREffect p len 16 src am t) t' = _ := by lift_value [xaddMREffect]

@[cfg_eval] theorem_by xaddMREffect16_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xaddMREffect p len 16 src am t) t' = _ := by lift_value [xaddMREffect]

@[cfg_eval] theorem_by xaddMREffect16_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xaddMREffect p len 16 src am t) t' = _ := by lift_value [xaddMREffect]

@[cfg_eval] theorem_by xaddMREffect16_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xaddMREffect p len 16 src am t) t' = _ := by lift_value [xaddMREffect]

@[cfg_eval ↓] theorem_by xaddMREffect16_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (xaddMREffect p len 16 src am t).writes).external = _ := by lift_value [xaddMREffect]

@[cfg_eval ↓] theorem_by xaddMREffect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (xaddMREffect p len 16 src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [xaddMREffect]
  · simp only [xaddMREffect_components]; rfl

@[cfg_eval] theorem_by xaddMREffect32_src {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr src)).value (xaddMREffect p len 32 src am t) t' = _ := by lift_value [xaddMREffect]

@[cfg_eval] theorem_by xaddMREffect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xaddMREffect p len 32 src am t) t' = _ := by lift_value [xaddMREffect]

@[cfg_eval] theorem_by xaddMREffect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xaddMREffect p len 32 src am t) t' = _ := by lift_value [xaddMREffect]

@[cfg_eval] theorem_by xaddMREffect32_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (xaddMREffect p len 32 src am t) t' = _ := by lift_value [xaddMREffect]

@[cfg_eval] theorem_by xaddMREffect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xaddMREffect p len 32 src am t) t' = _ := by lift_value [xaddMREffect]

@[cfg_eval] theorem_by xaddMREffect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xaddMREffect p len 32 src am t) t' = _ := by lift_value [xaddMREffect]

@[cfg_eval] theorem_by xaddMREffect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xaddMREffect p len 32 src am t) t' = _ := by lift_value [xaddMREffect]

@[cfg_eval ↓] theorem_by xaddMREffect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (xaddMREffect p len 32 src am t).writes).external = _ := by lift_value [xaddMREffect]

@[cfg_eval ↓] theorem_by xaddMREffect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (xaddMREffect p len 32 src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [xaddMREffect]
  · simp only [xaddMREffect_components]; rfl

@[cfg_eval] theorem_by xaddMREffect64_src {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr src)).value (xaddMREffect p len 64 src am t) t' = _ := by lift_value [xaddMREffect]

@[cfg_eval] theorem_by xaddMREffect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xaddMREffect p len 64 src am t) t' = _ := by lift_value [xaddMREffect]

@[cfg_eval] theorem_by xaddMREffect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xaddMREffect p len 64 src am t) t' = _ := by lift_value [xaddMREffect]

@[cfg_eval] theorem_by xaddMREffect64_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (xaddMREffect p len 64 src am t) t' = _ := by lift_value [xaddMREffect]

@[cfg_eval] theorem_by xaddMREffect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xaddMREffect p len 64 src am t) t' = _ := by lift_value [xaddMREffect]

@[cfg_eval] theorem_by xaddMREffect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xaddMREffect p len 64 src am t) t' = _ := by lift_value [xaddMREffect]

@[cfg_eval] theorem_by xaddMREffect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xaddMREffect p len 64 src am t) t' = _ := by lift_value [xaddMREffect]

@[cfg_eval ↓] theorem_by xaddMREffect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (xaddMREffect p len 64 src am t).writes).external = _ := by lift_value [xaddMREffect]

@[cfg_eval ↓] theorem_by xaddMREffect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (xaddMREffect p len 64 src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [xaddMREffect]
  · simp only [xaddMREffect_components]; rfl

@[cfg_eval] theorem_by xaddMREffect8_src {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr src)).value (xaddMREffect p len 8 src am t) t' = _ := by lift_value [xaddMREffect]

@[cfg_eval] theorem_by xaddMREffect8_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xaddMREffect p len 8 src am t) t' = _ := by lift_value [xaddMREffect]

@[cfg_eval] theorem_by xaddMREffect8_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xaddMREffect p len 8 src am t) t' = _ := by lift_value [xaddMREffect]

@[cfg_eval] theorem_by xaddMREffect8_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (xaddMREffect p len 8 src am t) t' = _ := by lift_value [xaddMREffect]

@[cfg_eval] theorem_by xaddMREffect8_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xaddMREffect p len 8 src am t) t' = _ := by lift_value [xaddMREffect]

@[cfg_eval] theorem_by xaddMREffect8_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xaddMREffect p len 8 src am t) t' = _ := by lift_value [xaddMREffect]

@[cfg_eval] theorem_by xaddMREffect8_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xaddMREffect p len 8 src am t) t' = _ := by lift_value [xaddMREffect]

@[cfg_eval ↓] theorem_by xaddMREffect8_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (xaddMREffect p len 8 src am t).writes).external = _ := by lift_value [xaddMREffect]

@[cfg_eval ↓] theorem_by xaddMREffect8_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (xaddMREffect p len 8 src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [xaddMREffect]
  · simp only [xaddMREffect_components]; rfl

@[cfg_eval] theorem_by xaddM8R8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xaddM8R8NoRexEffect p len src am t) t' = _ := by lift_value [xaddM8R8NoRexEffect]

@[cfg_eval] theorem_by xaddM8R8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xaddM8R8NoRexEffect p len src am t) t' = _ := by lift_value [xaddM8R8NoRexEffect]

@[cfg_eval] theorem_by xaddM8R8NoRexEffect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (xaddM8R8NoRexEffect p len src am t) t' = _ := by lift_value [xaddM8R8NoRexEffect]

@[cfg_eval] theorem_by xaddM8R8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xaddM8R8NoRexEffect p len src am t) t' = _ := by lift_value [xaddM8R8NoRexEffect]

@[cfg_eval] theorem_by xaddM8R8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xaddM8R8NoRexEffect p len src am t) t' = _ := by lift_value [xaddM8R8NoRexEffect]

@[cfg_eval] theorem_by xaddM8R8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xaddM8R8NoRexEffect p len src am t) t' = _ := by lift_value [xaddM8R8NoRexEffect]

@[cfg_eval] theorem_by xaddM8R8NoRexEffect_src0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (xaddM8R8NoRexEffect p len 0 am t) t' = _ := by lift_value [xaddM8R8NoRexEffect, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by xaddM8R8NoRexEffect_src1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (xaddM8R8NoRexEffect p len 1 am t) t' = _ := by lift_value [xaddM8R8NoRexEffect, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by xaddM8R8NoRexEffect_src2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (xaddM8R8NoRexEffect p len 2 am t) t' = _ := by lift_value [xaddM8R8NoRexEffect, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by xaddM8R8NoRexEffect_src3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (xaddM8R8NoRexEffect p len 3 am t) t' = _ := by lift_value [xaddM8R8NoRexEffect, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by xaddM8R8NoRexEffect_src4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (xaddM8R8NoRexEffect p len 4 am t) t' = _ := by lift_value [xaddM8R8NoRexEffect, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by xaddM8R8NoRexEffect_src5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (xaddM8R8NoRexEffect p len 5 am t) t' = _ := by lift_value [xaddM8R8NoRexEffect, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by xaddM8R8NoRexEffect_src6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (xaddM8R8NoRexEffect p len 6 am t) t' = _ := by lift_value [xaddM8R8NoRexEffect, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by xaddM8R8NoRexEffect_src7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (xaddM8R8NoRexEffect p len 7 am t) t' = _ := by lift_value [xaddM8R8NoRexEffect, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval ↓] theorem_by xaddM8R8NoRexEffect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (xaddM8R8NoRexEffect p len src am t).writes).external = _ := by lift_value [xaddM8R8NoRexEffect]

@[cfg_eval ↓] theorem_by xaddM8R8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (xaddM8R8NoRexEffect p len src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [xaddM8R8NoRexEffect]
  · simp only [xaddM8R8NoRexEffect_components]; rfl

end X86Proofs.Lift
