import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Sar.Generated.Cl.Triple
import X86Proofs.Instructions.Sar.Generated.M.Triple
import X86Proofs.Instructions.Sar.Generated.MCl.Triple
import X86Proofs.Instructions.Sar.Generated.R.Triple
import X86Proofs.Instructions.Sar.Generated.R8.Triple
import X86Proofs.Instructions.Sar.Generated.R8Cl.Triple
import X86Proofs.Instructions.Sar.Operation

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by sarR16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (sarR16Effect p len dst c t) t' = _ := by lift_value [sarR16Effect, sarFlags]

@[cfg_eval] theorem_by sarR16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (sarR16Effect p len dst c t) t' = _ := by lift_value [sarR16Effect, sarFlags]

@[cfg_eval] theorem_by sarR16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (sarR16Effect p len dst c t) t' = _ := by lift_value [sarR16Effect, sarFlags]

@[cfg_eval] theorem_by sarR16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (sarR16Effect p len dst c t) t' = _ := by lift_value [sarR16Effect, sarFlags]

@[cfg_eval] theorem_by sarR16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (sarR16Effect p len dst c t) t' = _ := by lift_value [sarR16Effect, sarFlags]

@[cfg_eval] theorem_by sarR16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (sarR16Effect p len dst c t) t' = _ := by lift_value [sarR16Effect, sarFlags]

@[cfg_eval] theorem_by sarR16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (sarR16Effect p len dst c t) t' = _ := by lift_value [sarR16Effect, sarFlags]

@[cfg_eval] theorem sarR16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (sarR16Effect p len dst c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [sarR16Effect_components])

@[cfg_eval] theorem_by sarR32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (sarR32Effect p len dst c t) t' = _ := by lift_value [sarR32Effect, sarFlags]

@[cfg_eval] theorem_by sarR32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (sarR32Effect p len dst c t) t' = _ := by lift_value [sarR32Effect, sarFlags]

@[cfg_eval] theorem_by sarR32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (sarR32Effect p len dst c t) t' = _ := by lift_value [sarR32Effect, sarFlags]

@[cfg_eval] theorem_by sarR32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (sarR32Effect p len dst c t) t' = _ := by lift_value [sarR32Effect, sarFlags]

@[cfg_eval] theorem_by sarR32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (sarR32Effect p len dst c t) t' = _ := by lift_value [sarR32Effect, sarFlags]

@[cfg_eval] theorem_by sarR32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (sarR32Effect p len dst c t) t' = _ := by lift_value [sarR32Effect, sarFlags]

@[cfg_eval] theorem_by sarR32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (sarR32Effect p len dst c t) t' = _ := by lift_value [sarR32Effect, sarFlags]

@[cfg_eval] theorem sarR32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (sarR32Effect p len dst c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [sarR32Effect_components])

@[cfg_eval] theorem_by sarR64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (sarR64Effect p len dst c t) t' = _ := by lift_value [sarR64Effect, sarFlags]

@[cfg_eval] theorem_by sarR64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (sarR64Effect p len dst c t) t' = _ := by lift_value [sarR64Effect, sarFlags]

@[cfg_eval] theorem_by sarR64Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (sarR64Effect p len dst c t) t' = _ := by lift_value [sarR64Effect, sarFlags]

@[cfg_eval] theorem_by sarR64Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (sarR64Effect p len dst c t) t' = _ := by lift_value [sarR64Effect, sarFlags]

@[cfg_eval] theorem_by sarR64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (sarR64Effect p len dst c t) t' = _ := by lift_value [sarR64Effect, sarFlags]

@[cfg_eval] theorem_by sarR64Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (sarR64Effect p len dst c t) t' = _ := by lift_value [sarR64Effect, sarFlags]

@[cfg_eval] theorem_by sarR64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (sarR64Effect p len dst c t) t' = _ := by lift_value [sarR64Effect, sarFlags]

@[cfg_eval] theorem sarR64Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (sarR64Effect p len dst c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [sarR64Effect_components])

@[cfg_eval] theorem_by sarR16ClEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (sarR16ClEffect p len dst t) t' = _ := by lift_value [sarR16ClEffect, sarR16Effect, sarFlags]

@[cfg_eval] theorem sarR16ClEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (sarR16ClEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [sarR16ClEffect_components])

@[cfg_eval] theorem_by sarR32ClEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (sarR32ClEffect p len dst t) t' = _ := by lift_value [sarR32ClEffect, sarR32Effect, sarFlags]

@[cfg_eval] theorem sarR32ClEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (sarR32ClEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [sarR32ClEffect_components])

@[cfg_eval] theorem_by sarR64ClEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (sarR64ClEffect p len dst t) t' = _ := by lift_value [sarR64ClEffect, sarR64Effect, sarFlags]

@[cfg_eval] theorem sarR64ClEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (sarR64ClEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [sarR64ClEffect_components])

@[cfg_eval] theorem_by sarR8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (sarR8Effect p len dst c t) t' = _ := by lift_value [sarR8Effect, sarFlags]

@[cfg_eval] theorem_by sarR8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (sarR8Effect p len dst c t) t' = _ := by lift_value [sarR8Effect, sarFlags]

@[cfg_eval] theorem_by sarR8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (sarR8Effect p len dst c t) t' = _ := by lift_value [sarR8Effect, sarFlags]

@[cfg_eval] theorem_by sarR8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (sarR8Effect p len dst c t) t' = _ := by lift_value [sarR8Effect, sarFlags]

@[cfg_eval] theorem_by sarR8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (sarR8Effect p len dst c t) t' = _ := by lift_value [sarR8Effect, sarFlags]

@[cfg_eval] theorem_by sarR8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (sarR8Effect p len dst c t) t' = _ := by lift_value [sarR8Effect, sarFlags]

@[cfg_eval] theorem_by sarR8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (sarR8Effect p len dst c t) t' = _ := by lift_value [sarR8Effect, sarFlags]

@[cfg_eval] theorem sarR8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (sarR8Effect p len dst c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [sarR8Effect_components])

@[cfg_eval] theorem_by sarR8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (sarR8NoRexEffect p len dst c t) t' = _ := by lift_value [sarR8NoRexEffect, sarFlags]

@[cfg_eval] theorem_by sarR8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (sarR8NoRexEffect p len dst c t) t' = _ := by lift_value [sarR8NoRexEffect, sarFlags]

@[cfg_eval] theorem_by sarR8NoRexEffect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (sarR8NoRexEffect p len dst c t) t' = _ := by lift_value [sarR8NoRexEffect, sarFlags]

@[cfg_eval] theorem_by sarR8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (sarR8NoRexEffect p len dst c t) t' = _ := by lift_value [sarR8NoRexEffect, sarFlags]

@[cfg_eval] theorem_by sarR8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (sarR8NoRexEffect p len dst c t) t' = _ := by lift_value [sarR8NoRexEffect, sarFlags]

@[cfg_eval] theorem_by sarR8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (sarR8NoRexEffect p len dst c t) t' = _ := by lift_value [sarR8NoRexEffect, sarFlags]

@[cfg_eval] theorem_by sarR8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (sarR8NoRexEffect p len 0 c t) t' = _ := by lift_value [sarR8NoRexEffect, sarFlags, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by sarR8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (sarR8NoRexEffect p len 1 c t) t' = _ := by lift_value [sarR8NoRexEffect, sarFlags, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by sarR8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (sarR8NoRexEffect p len 2 c t) t' = _ := by lift_value [sarR8NoRexEffect, sarFlags, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by sarR8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (sarR8NoRexEffect p len 3 c t) t' = _ := by lift_value [sarR8NoRexEffect, sarFlags, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by sarR8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (sarR8NoRexEffect p len 4 c t) t' = _ := by lift_value [sarR8NoRexEffect, sarFlags, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by sarR8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (sarR8NoRexEffect p len 5 c t) t' = _ := by lift_value [sarR8NoRexEffect, sarFlags, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by sarR8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (sarR8NoRexEffect p len 6 c t) t' = _ := by lift_value [sarR8NoRexEffect, sarFlags, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by sarR8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (sarR8NoRexEffect p len 7 c t) t' = _ := by lift_value [sarR8NoRexEffect, sarFlags, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem sarR8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (sarR8NoRexEffect p len dst c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [sarR8NoRexEffect_components])

@[cfg_eval] theorem_by sarR8ClEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (sarR8ClEffect p len dst t) t' = _ := by lift_value [sarR8ClEffect, sarR8Effect, sarFlags]

@[cfg_eval] theorem sarR8ClEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (sarR8ClEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [sarR8ClEffect_components])

@[cfg_eval] theorem_by sarR8ClNoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (sarR8ClNoRexEffect p len 0 t) t' = _ := by lift_value [sarR8ClNoRexEffect, sarR8NoRexEffect, sarFlags, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by sarR8ClNoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (sarR8ClNoRexEffect p len 1 t) t' = _ := by lift_value [sarR8ClNoRexEffect, sarR8NoRexEffect, sarFlags, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by sarR8ClNoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (sarR8ClNoRexEffect p len 2 t) t' = _ := by lift_value [sarR8ClNoRexEffect, sarR8NoRexEffect, sarFlags, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by sarR8ClNoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (sarR8ClNoRexEffect p len 3 t) t' = _ := by lift_value [sarR8ClNoRexEffect, sarR8NoRexEffect, sarFlags, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by sarR8ClNoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (sarR8ClNoRexEffect p len 4 t) t' = _ := by lift_value [sarR8ClNoRexEffect, sarR8NoRexEffect, sarFlags, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by sarR8ClNoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (sarR8ClNoRexEffect p len 5 t) t' = _ := by lift_value [sarR8ClNoRexEffect, sarR8NoRexEffect, sarFlags, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by sarR8ClNoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (sarR8ClNoRexEffect p len 6 t) t' = _ := by lift_value [sarR8ClNoRexEffect, sarR8NoRexEffect, sarFlags, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by sarR8ClNoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (sarR8ClNoRexEffect p len 7 t) t' = _ := by lift_value [sarR8ClNoRexEffect, sarR8NoRexEffect, sarFlags, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem sarR8ClNoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (sarR8ClNoRexEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [sarR8ClNoRexEffect_components])

@[cfg_eval] theorem_by sarMEffect16_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (sarMEffect p len 16 am c t) t' = _ := by lift_value [sarMEffect, sarFlags]

@[cfg_eval] theorem_by sarMEffect16_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (sarMEffect p len 16 am c t) t' = _ := by lift_value [sarMEffect, sarFlags]

@[cfg_eval] theorem_by sarMEffect16_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (sarMEffect p len 16 am c t) t' = _ := by lift_value [sarMEffect, sarFlags]

@[cfg_eval] theorem_by sarMEffect16_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (sarMEffect p len 16 am c t) t' = _ := by lift_value [sarMEffect, sarFlags]

@[cfg_eval] theorem_by sarMEffect16_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (sarMEffect p len 16 am c t) t' = _ := by lift_value [sarMEffect, sarFlags]

@[cfg_eval] theorem_by sarMEffect16_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (sarMEffect p len 16 am c t) t' = _ := by lift_value [sarMEffect, sarFlags]

@[cfg_eval ↓] theorem_by sarMEffect16_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t : X86.State σ) :
    (applyWrites t (sarMEffect p len 16 am c t).writes).external = _ := by lift_value [sarMEffect, sarFlags]

@[cfg_eval ↓] theorem_by sarMEffect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (sarMEffect p len 16 am c) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [sarMEffect, sarFlags]
  · simp only [sarMEffect_components]; rfl

@[cfg_eval] theorem_by sarMEffect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (sarMEffect p len 32 am c t) t' = _ := by lift_value [sarMEffect, sarFlags]

@[cfg_eval] theorem_by sarMEffect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (sarMEffect p len 32 am c t) t' = _ := by lift_value [sarMEffect, sarFlags]

@[cfg_eval] theorem_by sarMEffect32_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (sarMEffect p len 32 am c t) t' = _ := by lift_value [sarMEffect, sarFlags]

@[cfg_eval] theorem_by sarMEffect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (sarMEffect p len 32 am c t) t' = _ := by lift_value [sarMEffect, sarFlags]

@[cfg_eval] theorem_by sarMEffect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (sarMEffect p len 32 am c t) t' = _ := by lift_value [sarMEffect, sarFlags]

@[cfg_eval] theorem_by sarMEffect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (sarMEffect p len 32 am c t) t' = _ := by lift_value [sarMEffect, sarFlags]

@[cfg_eval ↓] theorem_by sarMEffect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t : X86.State σ) :
    (applyWrites t (sarMEffect p len 32 am c t).writes).external = _ := by lift_value [sarMEffect, sarFlags]

@[cfg_eval ↓] theorem_by sarMEffect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (sarMEffect p len 32 am c) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [sarMEffect, sarFlags]
  · simp only [sarMEffect_components]; rfl

@[cfg_eval] theorem_by sarMEffect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (sarMEffect p len 64 am c t) t' = _ := by lift_value [sarMEffect, sarFlags]

@[cfg_eval] theorem_by sarMEffect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (sarMEffect p len 64 am c t) t' = _ := by lift_value [sarMEffect, sarFlags]

@[cfg_eval] theorem_by sarMEffect64_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (sarMEffect p len 64 am c t) t' = _ := by lift_value [sarMEffect, sarFlags]

@[cfg_eval] theorem_by sarMEffect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (sarMEffect p len 64 am c t) t' = _ := by lift_value [sarMEffect, sarFlags]

@[cfg_eval] theorem_by sarMEffect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (sarMEffect p len 64 am c t) t' = _ := by lift_value [sarMEffect, sarFlags]

@[cfg_eval] theorem_by sarMEffect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (sarMEffect p len 64 am c t) t' = _ := by lift_value [sarMEffect, sarFlags]

@[cfg_eval ↓] theorem_by sarMEffect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t : X86.State σ) :
    (applyWrites t (sarMEffect p len 64 am c t).writes).external = _ := by lift_value [sarMEffect, sarFlags]

@[cfg_eval ↓] theorem_by sarMEffect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (sarMEffect p len 64 am c) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [sarMEffect, sarFlags]
  · simp only [sarMEffect_components]; rfl

@[cfg_eval ↓] theorem_by sarMClEffect16_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (sarMClEffect p len 16 am t).writes).external = _ := by lift_value [sarMClEffect, sarMEffect, sarFlags]

@[cfg_eval ↓] theorem_by sarMClEffect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (sarMClEffect p len 16 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [sarMClEffect, sarMEffect, sarFlags]
  · simp only [sarMClEffect_components]; rfl

@[cfg_eval ↓] theorem_by sarMClEffect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (sarMClEffect p len 32 am t).writes).external = _ := by lift_value [sarMClEffect, sarMEffect, sarFlags]

@[cfg_eval ↓] theorem_by sarMClEffect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (sarMClEffect p len 32 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [sarMClEffect, sarMEffect, sarFlags]
  · simp only [sarMClEffect_components]; rfl

@[cfg_eval ↓] theorem_by sarMClEffect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (sarMClEffect p len 64 am t).writes).external = _ := by lift_value [sarMClEffect, sarMEffect, sarFlags]

@[cfg_eval ↓] theorem_by sarMClEffect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (sarMClEffect p len 64 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [sarMClEffect, sarMEffect, sarFlags]
  · simp only [sarMClEffect_components]; rfl

@[cfg_eval] theorem_by sarMEffect8_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (sarMEffect p len 8 am c t) t' = _ := by lift_value [sarMEffect, sarFlags]

@[cfg_eval] theorem_by sarMEffect8_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (sarMEffect p len 8 am c t) t' = _ := by lift_value [sarMEffect, sarFlags]

@[cfg_eval] theorem_by sarMEffect8_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (sarMEffect p len 8 am c t) t' = _ := by lift_value [sarMEffect, sarFlags]

@[cfg_eval] theorem_by sarMEffect8_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (sarMEffect p len 8 am c t) t' = _ := by lift_value [sarMEffect, sarFlags]

@[cfg_eval] theorem_by sarMEffect8_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (sarMEffect p len 8 am c t) t' = _ := by lift_value [sarMEffect, sarFlags]

@[cfg_eval] theorem_by sarMEffect8_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (sarMEffect p len 8 am c t) t' = _ := by lift_value [sarMEffect, sarFlags]

@[cfg_eval ↓] theorem_by sarMEffect8_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t : X86.State σ) :
    (applyWrites t (sarMEffect p len 8 am c t).writes).external = _ := by lift_value [sarMEffect, sarFlags]

@[cfg_eval ↓] theorem_by sarMEffect8_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (sarMEffect p len 8 am c) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [sarMEffect, sarFlags]
  · simp only [sarMEffect_components]; rfl

@[cfg_eval ↓] theorem_by sarMClEffect8_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (sarMClEffect p len 8 am t).writes).external = _ := by lift_value [sarMClEffect, sarMEffect, sarFlags]

@[cfg_eval ↓] theorem_by sarMClEffect8_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (sarMClEffect p len 8 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [sarMClEffect, sarMEffect, sarFlags]
  · simp only [sarMClEffect_components]; rfl

end X86Proofs.Lift
