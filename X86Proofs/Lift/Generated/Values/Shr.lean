import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Shr.Generated.Cl.Triple
import X86Proofs.Instructions.Shr.Generated.M.Triple
import X86Proofs.Instructions.Shr.Generated.MCl.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple
import X86Proofs.Instructions.Shr.Generated.R8.Triple
import X86Proofs.Instructions.Shr.Generated.R8Cl.Triple
import X86Proofs.Instructions.Shr.Operation

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by shrR16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (shrR16Effect p len dst c t) t' = _ := by lift_value [shrR16Effect, shrFlags]

@[cfg_eval] theorem_by shrR16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (shrR16Effect p len dst c t) t' = _ := by lift_value [shrR16Effect, shrFlags]

@[cfg_eval] theorem_by shrR16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (shrR16Effect p len dst c t) t' = _ := by lift_value [shrR16Effect, shrFlags]

@[cfg_eval] theorem_by shrR16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (shrR16Effect p len dst c t) t' = _ := by lift_value [shrR16Effect, shrFlags]

@[cfg_eval] theorem_by shrR16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (shrR16Effect p len dst c t) t' = _ := by lift_value [shrR16Effect, shrFlags]

@[cfg_eval] theorem_by shrR16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (shrR16Effect p len dst c t) t' = _ := by lift_value [shrR16Effect, shrFlags]

@[cfg_eval] theorem_by shrR16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (shrR16Effect p len dst c t) t' = _ := by lift_value [shrR16Effect, shrFlags]

@[cfg_eval] theorem shrR16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (shrR16Effect p len dst c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [shrR16Effect_components])

@[cfg_eval] theorem_by shrR32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (shrR32Effect p len dst c t) t' = _ := by lift_value [shrR32Effect, shrFlags]

@[cfg_eval] theorem_by shrR32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (shrR32Effect p len dst c t) t' = _ := by lift_value [shrR32Effect, shrFlags]

@[cfg_eval] theorem_by shrR32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (shrR32Effect p len dst c t) t' = _ := by lift_value [shrR32Effect, shrFlags]

@[cfg_eval] theorem_by shrR32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (shrR32Effect p len dst c t) t' = _ := by lift_value [shrR32Effect, shrFlags]

@[cfg_eval] theorem_by shrR32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (shrR32Effect p len dst c t) t' = _ := by lift_value [shrR32Effect, shrFlags]

@[cfg_eval] theorem_by shrR32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (shrR32Effect p len dst c t) t' = _ := by lift_value [shrR32Effect, shrFlags]

@[cfg_eval] theorem_by shrR32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (shrR32Effect p len dst c t) t' = _ := by lift_value [shrR32Effect, shrFlags]

@[cfg_eval] theorem shrR32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (shrR32Effect p len dst c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [shrR32Effect_components])

@[cfg_eval] theorem_by shrR64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (shrR64Effect p len dst c t) t' = _ := by lift_value [shrR64Effect, shrFlags]

@[cfg_eval] theorem_by shrR64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (shrR64Effect p len dst c t) t' = _ := by lift_value [shrR64Effect, shrFlags]

@[cfg_eval] theorem_by shrR64Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (shrR64Effect p len dst c t) t' = _ := by lift_value [shrR64Effect, shrFlags]

@[cfg_eval] theorem_by shrR64Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (shrR64Effect p len dst c t) t' = _ := by lift_value [shrR64Effect, shrFlags]

@[cfg_eval] theorem_by shrR64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (shrR64Effect p len dst c t) t' = _ := by lift_value [shrR64Effect, shrFlags]

@[cfg_eval] theorem_by shrR64Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (shrR64Effect p len dst c t) t' = _ := by lift_value [shrR64Effect, shrFlags]

@[cfg_eval] theorem_by shrR64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (shrR64Effect p len dst c t) t' = _ := by lift_value [shrR64Effect, shrFlags]

@[cfg_eval] theorem shrR64Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (shrR64Effect p len dst c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [shrR64Effect_components])

@[cfg_eval] theorem_by shrR16ClEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (shrR16ClEffect p len dst t) t' = _ := by lift_value [shrR16ClEffect, shrR16Effect, shrFlags]

@[cfg_eval] theorem shrR16ClEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (shrR16ClEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [shrR16ClEffect_components])

@[cfg_eval] theorem_by shrR32ClEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (shrR32ClEffect p len dst t) t' = _ := by lift_value [shrR32ClEffect, shrR32Effect, shrFlags]

@[cfg_eval] theorem shrR32ClEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (shrR32ClEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [shrR32ClEffect_components])

@[cfg_eval] theorem_by shrR64ClEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (shrR64ClEffect p len dst t) t' = _ := by lift_value [shrR64ClEffect, shrR64Effect, shrFlags]

@[cfg_eval] theorem shrR64ClEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (shrR64ClEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [shrR64ClEffect_components])

@[cfg_eval] theorem_by shrR8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (shrR8Effect p len dst c t) t' = _ := by lift_value [shrR8Effect, shrFlags]

@[cfg_eval] theorem_by shrR8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (shrR8Effect p len dst c t) t' = _ := by lift_value [shrR8Effect, shrFlags]

@[cfg_eval] theorem_by shrR8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (shrR8Effect p len dst c t) t' = _ := by lift_value [shrR8Effect, shrFlags]

@[cfg_eval] theorem_by shrR8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (shrR8Effect p len dst c t) t' = _ := by lift_value [shrR8Effect, shrFlags]

@[cfg_eval] theorem_by shrR8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (shrR8Effect p len dst c t) t' = _ := by lift_value [shrR8Effect, shrFlags]

@[cfg_eval] theorem_by shrR8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (shrR8Effect p len dst c t) t' = _ := by lift_value [shrR8Effect, shrFlags]

@[cfg_eval] theorem_by shrR8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (shrR8Effect p len dst c t) t' = _ := by lift_value [shrR8Effect, shrFlags]

@[cfg_eval] theorem shrR8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (shrR8Effect p len dst c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [shrR8Effect_components])

@[cfg_eval] theorem_by shrR8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (shrR8NoRexEffect p len dst c t) t' = _ := by lift_value [shrR8NoRexEffect, shrFlags]

@[cfg_eval] theorem_by shrR8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (shrR8NoRexEffect p len dst c t) t' = _ := by lift_value [shrR8NoRexEffect, shrFlags]

@[cfg_eval] theorem_by shrR8NoRexEffect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (shrR8NoRexEffect p len dst c t) t' = _ := by lift_value [shrR8NoRexEffect, shrFlags]

@[cfg_eval] theorem_by shrR8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (shrR8NoRexEffect p len dst c t) t' = _ := by lift_value [shrR8NoRexEffect, shrFlags]

@[cfg_eval] theorem_by shrR8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (shrR8NoRexEffect p len dst c t) t' = _ := by lift_value [shrR8NoRexEffect, shrFlags]

@[cfg_eval] theorem_by shrR8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (shrR8NoRexEffect p len dst c t) t' = _ := by lift_value [shrR8NoRexEffect, shrFlags]

@[cfg_eval] theorem_by shrR8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (shrR8NoRexEffect p len 0 c t) t' = _ := by lift_value [shrR8NoRexEffect, shrFlags, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by shrR8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (shrR8NoRexEffect p len 1 c t) t' = _ := by lift_value [shrR8NoRexEffect, shrFlags, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by shrR8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (shrR8NoRexEffect p len 2 c t) t' = _ := by lift_value [shrR8NoRexEffect, shrFlags, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by shrR8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (shrR8NoRexEffect p len 3 c t) t' = _ := by lift_value [shrR8NoRexEffect, shrFlags, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by shrR8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (shrR8NoRexEffect p len 4 c t) t' = _ := by lift_value [shrR8NoRexEffect, shrFlags, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by shrR8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (shrR8NoRexEffect p len 5 c t) t' = _ := by lift_value [shrR8NoRexEffect, shrFlags, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by shrR8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (shrR8NoRexEffect p len 6 c t) t' = _ := by lift_value [shrR8NoRexEffect, shrFlags, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by shrR8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (shrR8NoRexEffect p len 7 c t) t' = _ := by lift_value [shrR8NoRexEffect, shrFlags, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem shrR8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (shrR8NoRexEffect p len dst c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [shrR8NoRexEffect_components])

@[cfg_eval] theorem_by shrR8ClEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (shrR8ClEffect p len dst t) t' = _ := by lift_value [shrR8ClEffect, shrR8Effect, shrFlags]

@[cfg_eval] theorem shrR8ClEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (shrR8ClEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [shrR8ClEffect_components])

@[cfg_eval] theorem_by shrR8ClNoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (shrR8ClNoRexEffect p len 0 t) t' = _ := by lift_value [shrR8ClNoRexEffect, shrR8NoRexEffect, shrFlags, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by shrR8ClNoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (shrR8ClNoRexEffect p len 1 t) t' = _ := by lift_value [shrR8ClNoRexEffect, shrR8NoRexEffect, shrFlags, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by shrR8ClNoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (shrR8ClNoRexEffect p len 2 t) t' = _ := by lift_value [shrR8ClNoRexEffect, shrR8NoRexEffect, shrFlags, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by shrR8ClNoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (shrR8ClNoRexEffect p len 3 t) t' = _ := by lift_value [shrR8ClNoRexEffect, shrR8NoRexEffect, shrFlags, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by shrR8ClNoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (shrR8ClNoRexEffect p len 4 t) t' = _ := by lift_value [shrR8ClNoRexEffect, shrR8NoRexEffect, shrFlags, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by shrR8ClNoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (shrR8ClNoRexEffect p len 5 t) t' = _ := by lift_value [shrR8ClNoRexEffect, shrR8NoRexEffect, shrFlags, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by shrR8ClNoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (shrR8ClNoRexEffect p len 6 t) t' = _ := by lift_value [shrR8ClNoRexEffect, shrR8NoRexEffect, shrFlags, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by shrR8ClNoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (shrR8ClNoRexEffect p len 7 t) t' = _ := by lift_value [shrR8ClNoRexEffect, shrR8NoRexEffect, shrFlags, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem shrR8ClNoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (shrR8ClNoRexEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [shrR8ClNoRexEffect_components])

@[cfg_eval] theorem_by shrMEffect16_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (shrMEffect p len 16 am c t) t' = _ := by lift_value [shrMEffect, shrFlags]

@[cfg_eval] theorem_by shrMEffect16_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (shrMEffect p len 16 am c t) t' = _ := by lift_value [shrMEffect, shrFlags]

@[cfg_eval] theorem_by shrMEffect16_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (shrMEffect p len 16 am c t) t' = _ := by lift_value [shrMEffect, shrFlags]

@[cfg_eval] theorem_by shrMEffect16_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (shrMEffect p len 16 am c t) t' = _ := by lift_value [shrMEffect, shrFlags]

@[cfg_eval] theorem_by shrMEffect16_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (shrMEffect p len 16 am c t) t' = _ := by lift_value [shrMEffect, shrFlags]

@[cfg_eval] theorem_by shrMEffect16_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (shrMEffect p len 16 am c t) t' = _ := by lift_value [shrMEffect, shrFlags]

@[cfg_eval ↓] theorem_by shrMEffect16_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t : X86.State σ) :
    (applyWrites t (shrMEffect p len 16 am c t).writes).external = _ := by lift_value [shrMEffect, shrFlags]

@[cfg_eval ↓] theorem_by shrMEffect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (shrMEffect p len 16 am c) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [shrMEffect, shrFlags]
  · simp only [shrMEffect_components]; rfl

@[cfg_eval] theorem_by shrMEffect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (shrMEffect p len 32 am c t) t' = _ := by lift_value [shrMEffect, shrFlags]

@[cfg_eval] theorem_by shrMEffect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (shrMEffect p len 32 am c t) t' = _ := by lift_value [shrMEffect, shrFlags]

@[cfg_eval] theorem_by shrMEffect32_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (shrMEffect p len 32 am c t) t' = _ := by lift_value [shrMEffect, shrFlags]

@[cfg_eval] theorem_by shrMEffect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (shrMEffect p len 32 am c t) t' = _ := by lift_value [shrMEffect, shrFlags]

@[cfg_eval] theorem_by shrMEffect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (shrMEffect p len 32 am c t) t' = _ := by lift_value [shrMEffect, shrFlags]

@[cfg_eval] theorem_by shrMEffect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (shrMEffect p len 32 am c t) t' = _ := by lift_value [shrMEffect, shrFlags]

@[cfg_eval ↓] theorem_by shrMEffect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t : X86.State σ) :
    (applyWrites t (shrMEffect p len 32 am c t).writes).external = _ := by lift_value [shrMEffect, shrFlags]

@[cfg_eval ↓] theorem_by shrMEffect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (shrMEffect p len 32 am c) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [shrMEffect, shrFlags]
  · simp only [shrMEffect_components]; rfl

@[cfg_eval] theorem_by shrMEffect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (shrMEffect p len 64 am c t) t' = _ := by lift_value [shrMEffect, shrFlags]

@[cfg_eval] theorem_by shrMEffect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (shrMEffect p len 64 am c t) t' = _ := by lift_value [shrMEffect, shrFlags]

@[cfg_eval] theorem_by shrMEffect64_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (shrMEffect p len 64 am c t) t' = _ := by lift_value [shrMEffect, shrFlags]

@[cfg_eval] theorem_by shrMEffect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (shrMEffect p len 64 am c t) t' = _ := by lift_value [shrMEffect, shrFlags]

@[cfg_eval] theorem_by shrMEffect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (shrMEffect p len 64 am c t) t' = _ := by lift_value [shrMEffect, shrFlags]

@[cfg_eval] theorem_by shrMEffect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (shrMEffect p len 64 am c t) t' = _ := by lift_value [shrMEffect, shrFlags]

@[cfg_eval ↓] theorem_by shrMEffect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t : X86.State σ) :
    (applyWrites t (shrMEffect p len 64 am c t).writes).external = _ := by lift_value [shrMEffect, shrFlags]

@[cfg_eval ↓] theorem_by shrMEffect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (shrMEffect p len 64 am c) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [shrMEffect, shrFlags]
  · simp only [shrMEffect_components]; rfl

@[cfg_eval ↓] theorem_by shrMClEffect16_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (shrMClEffect p len 16 am t).writes).external = _ := by lift_value [shrMClEffect, shrMEffect, shrFlags]

@[cfg_eval ↓] theorem_by shrMClEffect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (shrMClEffect p len 16 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [shrMClEffect, shrMEffect, shrFlags]
  · simp only [shrMClEffect_components]; rfl

@[cfg_eval ↓] theorem_by shrMClEffect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (shrMClEffect p len 32 am t).writes).external = _ := by lift_value [shrMClEffect, shrMEffect, shrFlags]

@[cfg_eval ↓] theorem_by shrMClEffect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (shrMClEffect p len 32 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [shrMClEffect, shrMEffect, shrFlags]
  · simp only [shrMClEffect_components]; rfl

@[cfg_eval ↓] theorem_by shrMClEffect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (shrMClEffect p len 64 am t).writes).external = _ := by lift_value [shrMClEffect, shrMEffect, shrFlags]

@[cfg_eval ↓] theorem_by shrMClEffect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (shrMClEffect p len 64 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [shrMClEffect, shrMEffect, shrFlags]
  · simp only [shrMClEffect_components]; rfl

@[cfg_eval] theorem_by shrMEffect8_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (shrMEffect p len 8 am c t) t' = _ := by lift_value [shrMEffect, shrFlags]

@[cfg_eval] theorem_by shrMEffect8_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (shrMEffect p len 8 am c t) t' = _ := by lift_value [shrMEffect, shrFlags]

@[cfg_eval] theorem_by shrMEffect8_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (shrMEffect p len 8 am c t) t' = _ := by lift_value [shrMEffect, shrFlags]

@[cfg_eval] theorem_by shrMEffect8_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (shrMEffect p len 8 am c t) t' = _ := by lift_value [shrMEffect, shrFlags]

@[cfg_eval] theorem_by shrMEffect8_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (shrMEffect p len 8 am c t) t' = _ := by lift_value [shrMEffect, shrFlags]

@[cfg_eval] theorem_by shrMEffect8_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (shrMEffect p len 8 am c t) t' = _ := by lift_value [shrMEffect, shrFlags]

@[cfg_eval ↓] theorem_by shrMEffect8_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t : X86.State σ) :
    (applyWrites t (shrMEffect p len 8 am c t).writes).external = _ := by lift_value [shrMEffect, shrFlags]

@[cfg_eval ↓] theorem_by shrMEffect8_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (shrMEffect p len 8 am c) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [shrMEffect, shrFlags]
  · simp only [shrMEffect_components]; rfl

@[cfg_eval ↓] theorem_by shrMClEffect8_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (shrMClEffect p len 8 am t).writes).external = _ := by lift_value [shrMClEffect, shrMEffect, shrFlags]

@[cfg_eval ↓] theorem_by shrMClEffect8_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (shrMClEffect p len 8 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [shrMClEffect, shrMEffect, shrFlags]
  · simp only [shrMClEffect_components]; rfl

end X86Proofs.Lift
