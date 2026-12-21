import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Sal.Generated.Cl.Triple
import X86Proofs.Instructions.Sal.Generated.M.Triple
import X86Proofs.Instructions.Sal.Generated.MCl.Triple
import X86Proofs.Instructions.Sal.Generated.R.Triple
import X86Proofs.Instructions.Sal.Generated.R8.Triple
import X86Proofs.Instructions.Sal.Generated.R8Cl.Triple
import X86Proofs.Instructions.Shl.Operation

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by salR16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (salR16Effect p len dst c t) t' = _ := by lift_value [salR16Effect, shlFlags]

@[cfg_eval] theorem_by salR16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (salR16Effect p len dst c t) t' = _ := by lift_value [salR16Effect, shlFlags]

@[cfg_eval] theorem_by salR16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (salR16Effect p len dst c t) t' = _ := by lift_value [salR16Effect, shlFlags]

@[cfg_eval] theorem_by salR16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (salR16Effect p len dst c t) t' = _ := by lift_value [salR16Effect, shlFlags]

@[cfg_eval] theorem_by salR16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (salR16Effect p len dst c t) t' = _ := by lift_value [salR16Effect, shlFlags]

@[cfg_eval] theorem_by salR16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (salR16Effect p len dst c t) t' = _ := by lift_value [salR16Effect, shlFlags]

@[cfg_eval] theorem_by salR16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (salR16Effect p len dst c t) t' = _ := by lift_value [salR16Effect, shlFlags]

@[cfg_eval] theorem salR16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (salR16Effect p len dst c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [salR16Effect_components])

@[cfg_eval] theorem_by salR32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (salR32Effect p len dst c t) t' = _ := by lift_value [salR32Effect, shlFlags]

@[cfg_eval] theorem_by salR32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (salR32Effect p len dst c t) t' = _ := by lift_value [salR32Effect, shlFlags]

@[cfg_eval] theorem_by salR32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (salR32Effect p len dst c t) t' = _ := by lift_value [salR32Effect, shlFlags]

@[cfg_eval] theorem_by salR32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (salR32Effect p len dst c t) t' = _ := by lift_value [salR32Effect, shlFlags]

@[cfg_eval] theorem_by salR32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (salR32Effect p len dst c t) t' = _ := by lift_value [salR32Effect, shlFlags]

@[cfg_eval] theorem_by salR32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (salR32Effect p len dst c t) t' = _ := by lift_value [salR32Effect, shlFlags]

@[cfg_eval] theorem_by salR32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (salR32Effect p len dst c t) t' = _ := by lift_value [salR32Effect, shlFlags]

@[cfg_eval] theorem salR32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (salR32Effect p len dst c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [salR32Effect_components])

@[cfg_eval] theorem_by salR64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (salR64Effect p len dst c t) t' = _ := by lift_value [salR64Effect, shlFlags]

@[cfg_eval] theorem_by salR64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (salR64Effect p len dst c t) t' = _ := by lift_value [salR64Effect, shlFlags]

@[cfg_eval] theorem_by salR64Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (salR64Effect p len dst c t) t' = _ := by lift_value [salR64Effect, shlFlags]

@[cfg_eval] theorem_by salR64Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (salR64Effect p len dst c t) t' = _ := by lift_value [salR64Effect, shlFlags]

@[cfg_eval] theorem_by salR64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (salR64Effect p len dst c t) t' = _ := by lift_value [salR64Effect, shlFlags]

@[cfg_eval] theorem_by salR64Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (salR64Effect p len dst c t) t' = _ := by lift_value [salR64Effect, shlFlags]

@[cfg_eval] theorem_by salR64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (salR64Effect p len dst c t) t' = _ := by lift_value [salR64Effect, shlFlags]

@[cfg_eval] theorem salR64Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (salR64Effect p len dst c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [salR64Effect_components])

@[cfg_eval] theorem_by salR16ClEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (salR16ClEffect p len dst t) t' = _ := by lift_value [salR16ClEffect, salR16Effect, shlFlags]

@[cfg_eval] theorem salR16ClEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (salR16ClEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [salR16ClEffect_components])

@[cfg_eval] theorem_by salR32ClEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (salR32ClEffect p len dst t) t' = _ := by lift_value [salR32ClEffect, salR32Effect, shlFlags]

@[cfg_eval] theorem salR32ClEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (salR32ClEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [salR32ClEffect_components])

@[cfg_eval] theorem_by salR64ClEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (salR64ClEffect p len dst t) t' = _ := by lift_value [salR64ClEffect, salR64Effect, shlFlags]

@[cfg_eval] theorem salR64ClEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (salR64ClEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [salR64ClEffect_components])

@[cfg_eval] theorem_by salR8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (salR8Effect p len dst c t) t' = _ := by lift_value [salR8Effect, shlFlags]

@[cfg_eval] theorem_by salR8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (salR8Effect p len dst c t) t' = _ := by lift_value [salR8Effect, shlFlags]

@[cfg_eval] theorem_by salR8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (salR8Effect p len dst c t) t' = _ := by lift_value [salR8Effect, shlFlags]

@[cfg_eval] theorem_by salR8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (salR8Effect p len dst c t) t' = _ := by lift_value [salR8Effect, shlFlags]

@[cfg_eval] theorem_by salR8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (salR8Effect p len dst c t) t' = _ := by lift_value [salR8Effect, shlFlags]

@[cfg_eval] theorem_by salR8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (salR8Effect p len dst c t) t' = _ := by lift_value [salR8Effect, shlFlags]

@[cfg_eval] theorem_by salR8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (salR8Effect p len dst c t) t' = _ := by lift_value [salR8Effect, shlFlags]

@[cfg_eval] theorem salR8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (salR8Effect p len dst c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [salR8Effect_components])

@[cfg_eval] theorem_by salR8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (salR8NoRexEffect p len dst c t) t' = _ := by lift_value [salR8NoRexEffect, shlFlags]

@[cfg_eval] theorem_by salR8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (salR8NoRexEffect p len dst c t) t' = _ := by lift_value [salR8NoRexEffect, shlFlags]

@[cfg_eval] theorem_by salR8NoRexEffect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (salR8NoRexEffect p len dst c t) t' = _ := by lift_value [salR8NoRexEffect, shlFlags]

@[cfg_eval] theorem_by salR8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (salR8NoRexEffect p len dst c t) t' = _ := by lift_value [salR8NoRexEffect, shlFlags]

@[cfg_eval] theorem_by salR8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (salR8NoRexEffect p len dst c t) t' = _ := by lift_value [salR8NoRexEffect, shlFlags]

@[cfg_eval] theorem_by salR8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (salR8NoRexEffect p len dst c t) t' = _ := by lift_value [salR8NoRexEffect, shlFlags]

@[cfg_eval] theorem_by salR8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (salR8NoRexEffect p len 0 c t) t' = _ := by lift_value [salR8NoRexEffect, shlFlags, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by salR8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (salR8NoRexEffect p len 1 c t) t' = _ := by lift_value [salR8NoRexEffect, shlFlags, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by salR8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (salR8NoRexEffect p len 2 c t) t' = _ := by lift_value [salR8NoRexEffect, shlFlags, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by salR8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (salR8NoRexEffect p len 3 c t) t' = _ := by lift_value [salR8NoRexEffect, shlFlags, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by salR8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (salR8NoRexEffect p len 4 c t) t' = _ := by lift_value [salR8NoRexEffect, shlFlags, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by salR8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (salR8NoRexEffect p len 5 c t) t' = _ := by lift_value [salR8NoRexEffect, shlFlags, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by salR8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (salR8NoRexEffect p len 6 c t) t' = _ := by lift_value [salR8NoRexEffect, shlFlags, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by salR8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (salR8NoRexEffect p len 7 c t) t' = _ := by lift_value [salR8NoRexEffect, shlFlags, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem salR8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (salR8NoRexEffect p len dst c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [salR8NoRexEffect_components])

@[cfg_eval] theorem_by salR8ClEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (salR8ClEffect p len dst t) t' = _ := by lift_value [salR8ClEffect, salR8Effect, shlFlags]

@[cfg_eval] theorem salR8ClEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (salR8ClEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [salR8ClEffect_components])

@[cfg_eval] theorem_by salR8ClNoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (salR8ClNoRexEffect p len 0 t) t' = _ := by lift_value [salR8ClNoRexEffect, salR8NoRexEffect, shlFlags, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by salR8ClNoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (salR8ClNoRexEffect p len 1 t) t' = _ := by lift_value [salR8ClNoRexEffect, salR8NoRexEffect, shlFlags, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by salR8ClNoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (salR8ClNoRexEffect p len 2 t) t' = _ := by lift_value [salR8ClNoRexEffect, salR8NoRexEffect, shlFlags, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by salR8ClNoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (salR8ClNoRexEffect p len 3 t) t' = _ := by lift_value [salR8ClNoRexEffect, salR8NoRexEffect, shlFlags, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by salR8ClNoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (salR8ClNoRexEffect p len 4 t) t' = _ := by lift_value [salR8ClNoRexEffect, salR8NoRexEffect, shlFlags, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by salR8ClNoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (salR8ClNoRexEffect p len 5 t) t' = _ := by lift_value [salR8ClNoRexEffect, salR8NoRexEffect, shlFlags, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by salR8ClNoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (salR8ClNoRexEffect p len 6 t) t' = _ := by lift_value [salR8ClNoRexEffect, salR8NoRexEffect, shlFlags, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by salR8ClNoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (salR8ClNoRexEffect p len 7 t) t' = _ := by lift_value [salR8ClNoRexEffect, salR8NoRexEffect, shlFlags, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem salR8ClNoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (salR8ClNoRexEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [salR8ClNoRexEffect_components])

@[cfg_eval] theorem_by salMEffect16_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (salMEffect p len 16 am c t) t' = _ := by lift_value [salMEffect, shlFlags]

@[cfg_eval] theorem_by salMEffect16_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (salMEffect p len 16 am c t) t' = _ := by lift_value [salMEffect, shlFlags]

@[cfg_eval] theorem_by salMEffect16_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (salMEffect p len 16 am c t) t' = _ := by lift_value [salMEffect, shlFlags]

@[cfg_eval] theorem_by salMEffect16_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (salMEffect p len 16 am c t) t' = _ := by lift_value [salMEffect, shlFlags]

@[cfg_eval] theorem_by salMEffect16_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (salMEffect p len 16 am c t) t' = _ := by lift_value [salMEffect, shlFlags]

@[cfg_eval] theorem_by salMEffect16_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (salMEffect p len 16 am c t) t' = _ := by lift_value [salMEffect, shlFlags]

@[cfg_eval ↓] theorem_by salMEffect16_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t : X86.State σ) :
    (applyWrites t (salMEffect p len 16 am c t).writes).external = _ := by lift_value [salMEffect, shlFlags]

@[cfg_eval ↓] theorem_by salMEffect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (salMEffect p len 16 am c) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [salMEffect, shlFlags]
  · simp only [salMEffect_components]; rfl

@[cfg_eval] theorem_by salMEffect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (salMEffect p len 32 am c t) t' = _ := by lift_value [salMEffect, shlFlags]

@[cfg_eval] theorem_by salMEffect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (salMEffect p len 32 am c t) t' = _ := by lift_value [salMEffect, shlFlags]

@[cfg_eval] theorem_by salMEffect32_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (salMEffect p len 32 am c t) t' = _ := by lift_value [salMEffect, shlFlags]

@[cfg_eval] theorem_by salMEffect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (salMEffect p len 32 am c t) t' = _ := by lift_value [salMEffect, shlFlags]

@[cfg_eval] theorem_by salMEffect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (salMEffect p len 32 am c t) t' = _ := by lift_value [salMEffect, shlFlags]

@[cfg_eval] theorem_by salMEffect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (salMEffect p len 32 am c t) t' = _ := by lift_value [salMEffect, shlFlags]

@[cfg_eval ↓] theorem_by salMEffect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t : X86.State σ) :
    (applyWrites t (salMEffect p len 32 am c t).writes).external = _ := by lift_value [salMEffect, shlFlags]

@[cfg_eval ↓] theorem_by salMEffect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (salMEffect p len 32 am c) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [salMEffect, shlFlags]
  · simp only [salMEffect_components]; rfl

@[cfg_eval] theorem_by salMEffect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (salMEffect p len 64 am c t) t' = _ := by lift_value [salMEffect, shlFlags]

@[cfg_eval] theorem_by salMEffect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (salMEffect p len 64 am c t) t' = _ := by lift_value [salMEffect, shlFlags]

@[cfg_eval] theorem_by salMEffect64_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (salMEffect p len 64 am c t) t' = _ := by lift_value [salMEffect, shlFlags]

@[cfg_eval] theorem_by salMEffect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (salMEffect p len 64 am c t) t' = _ := by lift_value [salMEffect, shlFlags]

@[cfg_eval] theorem_by salMEffect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (salMEffect p len 64 am c t) t' = _ := by lift_value [salMEffect, shlFlags]

@[cfg_eval] theorem_by salMEffect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (salMEffect p len 64 am c t) t' = _ := by lift_value [salMEffect, shlFlags]

@[cfg_eval ↓] theorem_by salMEffect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t : X86.State σ) :
    (applyWrites t (salMEffect p len 64 am c t).writes).external = _ := by lift_value [salMEffect, shlFlags]

@[cfg_eval ↓] theorem_by salMEffect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (salMEffect p len 64 am c) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [salMEffect, shlFlags]
  · simp only [salMEffect_components]; rfl

@[cfg_eval ↓] theorem_by salMClEffect16_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (salMClEffect p len 16 am t).writes).external = _ := by lift_value [salMClEffect, salMEffect, shlFlags]

@[cfg_eval ↓] theorem_by salMClEffect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (salMClEffect p len 16 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [salMClEffect, salMEffect, shlFlags]
  · simp only [salMClEffect_components]; rfl

@[cfg_eval ↓] theorem_by salMClEffect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (salMClEffect p len 32 am t).writes).external = _ := by lift_value [salMClEffect, salMEffect, shlFlags]

@[cfg_eval ↓] theorem_by salMClEffect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (salMClEffect p len 32 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [salMClEffect, salMEffect, shlFlags]
  · simp only [salMClEffect_components]; rfl

@[cfg_eval ↓] theorem_by salMClEffect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (salMClEffect p len 64 am t).writes).external = _ := by lift_value [salMClEffect, salMEffect, shlFlags]

@[cfg_eval ↓] theorem_by salMClEffect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (salMClEffect p len 64 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [salMClEffect, salMEffect, shlFlags]
  · simp only [salMClEffect_components]; rfl

@[cfg_eval] theorem_by salMEffect8_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (salMEffect p len 8 am c t) t' = _ := by lift_value [salMEffect, shlFlags]

@[cfg_eval] theorem_by salMEffect8_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (salMEffect p len 8 am c t) t' = _ := by lift_value [salMEffect, shlFlags]

@[cfg_eval] theorem_by salMEffect8_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (salMEffect p len 8 am c t) t' = _ := by lift_value [salMEffect, shlFlags]

@[cfg_eval] theorem_by salMEffect8_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (salMEffect p len 8 am c t) t' = _ := by lift_value [salMEffect, shlFlags]

@[cfg_eval] theorem_by salMEffect8_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (salMEffect p len 8 am c t) t' = _ := by lift_value [salMEffect, shlFlags]

@[cfg_eval] theorem_by salMEffect8_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (salMEffect p len 8 am c t) t' = _ := by lift_value [salMEffect, shlFlags]

@[cfg_eval ↓] theorem_by salMEffect8_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t : X86.State σ) :
    (applyWrites t (salMEffect p len 8 am c t).writes).external = _ := by lift_value [salMEffect, shlFlags]

@[cfg_eval ↓] theorem_by salMEffect8_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (salMEffect p len 8 am c) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [salMEffect, shlFlags]
  · simp only [salMEffect_components]; rfl

@[cfg_eval ↓] theorem_by salMClEffect8_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (salMClEffect p len 8 am t).writes).external = _ := by lift_value [salMClEffect, salMEffect, shlFlags]

@[cfg_eval ↓] theorem_by salMClEffect8_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (salMClEffect p len 8 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [salMClEffect, salMEffect, shlFlags]
  · simp only [salMClEffect_components]; rfl

end X86Proofs.Lift
