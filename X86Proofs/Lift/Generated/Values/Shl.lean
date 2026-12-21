import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Shl.Generated.Cl.Triple
import X86Proofs.Instructions.Shl.Generated.M.Triple
import X86Proofs.Instructions.Shl.Generated.MCl.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple
import X86Proofs.Instructions.Shl.Generated.R8.Triple
import X86Proofs.Instructions.Shl.Generated.R8Cl.Triple
import X86Proofs.Instructions.Shl.Operation

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by shlR16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (shlR16Effect p len dst c t) t' = _ := by lift_value [shlR16Effect, shlFlags]

@[cfg_eval] theorem_by shlR16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (shlR16Effect p len dst c t) t' = _ := by lift_value [shlR16Effect, shlFlags]

@[cfg_eval] theorem_by shlR16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (shlR16Effect p len dst c t) t' = _ := by lift_value [shlR16Effect, shlFlags]

@[cfg_eval] theorem_by shlR16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (shlR16Effect p len dst c t) t' = _ := by lift_value [shlR16Effect, shlFlags]

@[cfg_eval] theorem_by shlR16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (shlR16Effect p len dst c t) t' = _ := by lift_value [shlR16Effect, shlFlags]

@[cfg_eval] theorem_by shlR16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (shlR16Effect p len dst c t) t' = _ := by lift_value [shlR16Effect, shlFlags]

@[cfg_eval] theorem_by shlR16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (shlR16Effect p len dst c t) t' = _ := by lift_value [shlR16Effect, shlFlags]

@[cfg_eval] theorem shlR16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (shlR16Effect p len dst c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [shlR16Effect_components])

@[cfg_eval] theorem_by shlR32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (shlR32Effect p len dst c t) t' = _ := by lift_value [shlR32Effect, shlFlags]

@[cfg_eval] theorem_by shlR32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (shlR32Effect p len dst c t) t' = _ := by lift_value [shlR32Effect, shlFlags]

@[cfg_eval] theorem_by shlR32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (shlR32Effect p len dst c t) t' = _ := by lift_value [shlR32Effect, shlFlags]

@[cfg_eval] theorem_by shlR32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (shlR32Effect p len dst c t) t' = _ := by lift_value [shlR32Effect, shlFlags]

@[cfg_eval] theorem_by shlR32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (shlR32Effect p len dst c t) t' = _ := by lift_value [shlR32Effect, shlFlags]

@[cfg_eval] theorem_by shlR32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (shlR32Effect p len dst c t) t' = _ := by lift_value [shlR32Effect, shlFlags]

@[cfg_eval] theorem_by shlR32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (shlR32Effect p len dst c t) t' = _ := by lift_value [shlR32Effect, shlFlags]

@[cfg_eval] theorem shlR32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (shlR32Effect p len dst c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [shlR32Effect_components])

@[cfg_eval] theorem_by shlR64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (shlR64Effect p len dst c t) t' = _ := by lift_value [shlR64Effect, shlFlags]

@[cfg_eval] theorem_by shlR64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (shlR64Effect p len dst c t) t' = _ := by lift_value [shlR64Effect, shlFlags]

@[cfg_eval] theorem_by shlR64Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (shlR64Effect p len dst c t) t' = _ := by lift_value [shlR64Effect, shlFlags]

@[cfg_eval] theorem_by shlR64Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (shlR64Effect p len dst c t) t' = _ := by lift_value [shlR64Effect, shlFlags]

@[cfg_eval] theorem_by shlR64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (shlR64Effect p len dst c t) t' = _ := by lift_value [shlR64Effect, shlFlags]

@[cfg_eval] theorem_by shlR64Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (shlR64Effect p len dst c t) t' = _ := by lift_value [shlR64Effect, shlFlags]

@[cfg_eval] theorem_by shlR64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (shlR64Effect p len dst c t) t' = _ := by lift_value [shlR64Effect, shlFlags]

@[cfg_eval] theorem shlR64Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (shlR64Effect p len dst c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [shlR64Effect_components])

@[cfg_eval] theorem_by shlR16ClEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (shlR16ClEffect p len dst t) t' = _ := by lift_value [shlR16ClEffect, shlR16Effect, shlFlags]

@[cfg_eval] theorem shlR16ClEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (shlR16ClEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [shlR16ClEffect_components])

@[cfg_eval] theorem_by shlR32ClEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (shlR32ClEffect p len dst t) t' = _ := by lift_value [shlR32ClEffect, shlR32Effect, shlFlags]

@[cfg_eval] theorem shlR32ClEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (shlR32ClEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [shlR32ClEffect_components])

@[cfg_eval] theorem_by shlR64ClEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (shlR64ClEffect p len dst t) t' = _ := by lift_value [shlR64ClEffect, shlR64Effect, shlFlags]

@[cfg_eval] theorem shlR64ClEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (shlR64ClEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [shlR64ClEffect_components])

@[cfg_eval] theorem_by shlR8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (shlR8Effect p len dst c t) t' = _ := by lift_value [shlR8Effect, shlFlags]

@[cfg_eval] theorem_by shlR8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (shlR8Effect p len dst c t) t' = _ := by lift_value [shlR8Effect, shlFlags]

@[cfg_eval] theorem_by shlR8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (shlR8Effect p len dst c t) t' = _ := by lift_value [shlR8Effect, shlFlags]

@[cfg_eval] theorem_by shlR8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (shlR8Effect p len dst c t) t' = _ := by lift_value [shlR8Effect, shlFlags]

@[cfg_eval] theorem_by shlR8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (shlR8Effect p len dst c t) t' = _ := by lift_value [shlR8Effect, shlFlags]

@[cfg_eval] theorem_by shlR8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (shlR8Effect p len dst c t) t' = _ := by lift_value [shlR8Effect, shlFlags]

@[cfg_eval] theorem_by shlR8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (shlR8Effect p len dst c t) t' = _ := by lift_value [shlR8Effect, shlFlags]

@[cfg_eval] theorem shlR8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (shlR8Effect p len dst c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [shlR8Effect_components])

@[cfg_eval] theorem_by shlR8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (shlR8NoRexEffect p len dst c t) t' = _ := by lift_value [shlR8NoRexEffect, shlFlags]

@[cfg_eval] theorem_by shlR8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (shlR8NoRexEffect p len dst c t) t' = _ := by lift_value [shlR8NoRexEffect, shlFlags]

@[cfg_eval] theorem_by shlR8NoRexEffect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (shlR8NoRexEffect p len dst c t) t' = _ := by lift_value [shlR8NoRexEffect, shlFlags]

@[cfg_eval] theorem_by shlR8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (shlR8NoRexEffect p len dst c t) t' = _ := by lift_value [shlR8NoRexEffect, shlFlags]

@[cfg_eval] theorem_by shlR8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (shlR8NoRexEffect p len dst c t) t' = _ := by lift_value [shlR8NoRexEffect, shlFlags]

@[cfg_eval] theorem_by shlR8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (shlR8NoRexEffect p len dst c t) t' = _ := by lift_value [shlR8NoRexEffect, shlFlags]

@[cfg_eval] theorem_by shlR8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (shlR8NoRexEffect p len 0 c t) t' = _ := by lift_value [shlR8NoRexEffect, shlFlags, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by shlR8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (shlR8NoRexEffect p len 1 c t) t' = _ := by lift_value [shlR8NoRexEffect, shlFlags, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by shlR8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (shlR8NoRexEffect p len 2 c t) t' = _ := by lift_value [shlR8NoRexEffect, shlFlags, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by shlR8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (shlR8NoRexEffect p len 3 c t) t' = _ := by lift_value [shlR8NoRexEffect, shlFlags, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by shlR8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (shlR8NoRexEffect p len 4 c t) t' = _ := by lift_value [shlR8NoRexEffect, shlFlags, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by shlR8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (shlR8NoRexEffect p len 5 c t) t' = _ := by lift_value [shlR8NoRexEffect, shlFlags, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by shlR8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (shlR8NoRexEffect p len 6 c t) t' = _ := by lift_value [shlR8NoRexEffect, shlFlags, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by shlR8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (shlR8NoRexEffect p len 7 c t) t' = _ := by lift_value [shlR8NoRexEffect, shlFlags, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem shlR8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (shlR8NoRexEffect p len dst c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [shlR8NoRexEffect_components])

@[cfg_eval] theorem_by shlR8ClEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (shlR8ClEffect p len dst t) t' = _ := by lift_value [shlR8ClEffect, shlR8Effect, shlFlags]

@[cfg_eval] theorem shlR8ClEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (shlR8ClEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [shlR8ClEffect_components])

@[cfg_eval] theorem_by shlR8ClNoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (shlR8ClNoRexEffect p len 0 t) t' = _ := by lift_value [shlR8ClNoRexEffect, shlR8NoRexEffect, shlFlags, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by shlR8ClNoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (shlR8ClNoRexEffect p len 1 t) t' = _ := by lift_value [shlR8ClNoRexEffect, shlR8NoRexEffect, shlFlags, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by shlR8ClNoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (shlR8ClNoRexEffect p len 2 t) t' = _ := by lift_value [shlR8ClNoRexEffect, shlR8NoRexEffect, shlFlags, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by shlR8ClNoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (shlR8ClNoRexEffect p len 3 t) t' = _ := by lift_value [shlR8ClNoRexEffect, shlR8NoRexEffect, shlFlags, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by shlR8ClNoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (shlR8ClNoRexEffect p len 4 t) t' = _ := by lift_value [shlR8ClNoRexEffect, shlR8NoRexEffect, shlFlags, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by shlR8ClNoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (shlR8ClNoRexEffect p len 5 t) t' = _ := by lift_value [shlR8ClNoRexEffect, shlR8NoRexEffect, shlFlags, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by shlR8ClNoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (shlR8ClNoRexEffect p len 6 t) t' = _ := by lift_value [shlR8ClNoRexEffect, shlR8NoRexEffect, shlFlags, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by shlR8ClNoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (shlR8ClNoRexEffect p len 7 t) t' = _ := by lift_value [shlR8ClNoRexEffect, shlR8NoRexEffect, shlFlags, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem shlR8ClNoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (shlR8ClNoRexEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [shlR8ClNoRexEffect_components])

@[cfg_eval] theorem_by shlMEffect16_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (shlMEffect p len 16 am c t) t' = _ := by lift_value [shlMEffect, shlFlags]

@[cfg_eval] theorem_by shlMEffect16_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (shlMEffect p len 16 am c t) t' = _ := by lift_value [shlMEffect, shlFlags]

@[cfg_eval] theorem_by shlMEffect16_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (shlMEffect p len 16 am c t) t' = _ := by lift_value [shlMEffect, shlFlags]

@[cfg_eval] theorem_by shlMEffect16_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (shlMEffect p len 16 am c t) t' = _ := by lift_value [shlMEffect, shlFlags]

@[cfg_eval] theorem_by shlMEffect16_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (shlMEffect p len 16 am c t) t' = _ := by lift_value [shlMEffect, shlFlags]

@[cfg_eval] theorem_by shlMEffect16_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (shlMEffect p len 16 am c t) t' = _ := by lift_value [shlMEffect, shlFlags]

@[cfg_eval ↓] theorem_by shlMEffect16_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t : X86.State σ) :
    (applyWrites t (shlMEffect p len 16 am c t).writes).external = _ := by lift_value [shlMEffect, shlFlags]

@[cfg_eval ↓] theorem_by shlMEffect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (shlMEffect p len 16 am c) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [shlMEffect, shlFlags]
  · simp only [shlMEffect_components]; rfl

@[cfg_eval] theorem_by shlMEffect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (shlMEffect p len 32 am c t) t' = _ := by lift_value [shlMEffect, shlFlags]

@[cfg_eval] theorem_by shlMEffect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (shlMEffect p len 32 am c t) t' = _ := by lift_value [shlMEffect, shlFlags]

@[cfg_eval] theorem_by shlMEffect32_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (shlMEffect p len 32 am c t) t' = _ := by lift_value [shlMEffect, shlFlags]

@[cfg_eval] theorem_by shlMEffect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (shlMEffect p len 32 am c t) t' = _ := by lift_value [shlMEffect, shlFlags]

@[cfg_eval] theorem_by shlMEffect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (shlMEffect p len 32 am c t) t' = _ := by lift_value [shlMEffect, shlFlags]

@[cfg_eval] theorem_by shlMEffect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (shlMEffect p len 32 am c t) t' = _ := by lift_value [shlMEffect, shlFlags]

@[cfg_eval ↓] theorem_by shlMEffect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t : X86.State σ) :
    (applyWrites t (shlMEffect p len 32 am c t).writes).external = _ := by lift_value [shlMEffect, shlFlags]

@[cfg_eval ↓] theorem_by shlMEffect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (shlMEffect p len 32 am c) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [shlMEffect, shlFlags]
  · simp only [shlMEffect_components]; rfl

@[cfg_eval] theorem_by shlMEffect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (shlMEffect p len 64 am c t) t' = _ := by lift_value [shlMEffect, shlFlags]

@[cfg_eval] theorem_by shlMEffect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (shlMEffect p len 64 am c t) t' = _ := by lift_value [shlMEffect, shlFlags]

@[cfg_eval] theorem_by shlMEffect64_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (shlMEffect p len 64 am c t) t' = _ := by lift_value [shlMEffect, shlFlags]

@[cfg_eval] theorem_by shlMEffect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (shlMEffect p len 64 am c t) t' = _ := by lift_value [shlMEffect, shlFlags]

@[cfg_eval] theorem_by shlMEffect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (shlMEffect p len 64 am c t) t' = _ := by lift_value [shlMEffect, shlFlags]

@[cfg_eval] theorem_by shlMEffect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (shlMEffect p len 64 am c t) t' = _ := by lift_value [shlMEffect, shlFlags]

@[cfg_eval ↓] theorem_by shlMEffect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t : X86.State σ) :
    (applyWrites t (shlMEffect p len 64 am c t).writes).external = _ := by lift_value [shlMEffect, shlFlags]

@[cfg_eval ↓] theorem_by shlMEffect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (shlMEffect p len 64 am c) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [shlMEffect, shlFlags]
  · simp only [shlMEffect_components]; rfl

@[cfg_eval ↓] theorem_by shlMClEffect16_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (shlMClEffect p len 16 am t).writes).external = _ := by lift_value [shlMClEffect, shlMEffect, shlFlags]

@[cfg_eval ↓] theorem_by shlMClEffect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (shlMClEffect p len 16 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [shlMClEffect, shlMEffect, shlFlags]
  · simp only [shlMClEffect_components]; rfl

@[cfg_eval ↓] theorem_by shlMClEffect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (shlMClEffect p len 32 am t).writes).external = _ := by lift_value [shlMClEffect, shlMEffect, shlFlags]

@[cfg_eval ↓] theorem_by shlMClEffect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (shlMClEffect p len 32 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [shlMClEffect, shlMEffect, shlFlags]
  · simp only [shlMClEffect_components]; rfl

@[cfg_eval ↓] theorem_by shlMClEffect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (shlMClEffect p len 64 am t).writes).external = _ := by lift_value [shlMClEffect, shlMEffect, shlFlags]

@[cfg_eval ↓] theorem_by shlMClEffect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (shlMClEffect p len 64 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [shlMClEffect, shlMEffect, shlFlags]
  · simp only [shlMClEffect_components]; rfl

@[cfg_eval] theorem_by shlMEffect8_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (shlMEffect p len 8 am c t) t' = _ := by lift_value [shlMEffect, shlFlags]

@[cfg_eval] theorem_by shlMEffect8_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (shlMEffect p len 8 am c t) t' = _ := by lift_value [shlMEffect, shlFlags]

@[cfg_eval] theorem_by shlMEffect8_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (shlMEffect p len 8 am c t) t' = _ := by lift_value [shlMEffect, shlFlags]

@[cfg_eval] theorem_by shlMEffect8_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (shlMEffect p len 8 am c t) t' = _ := by lift_value [shlMEffect, shlFlags]

@[cfg_eval] theorem_by shlMEffect8_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (shlMEffect p len 8 am c t) t' = _ := by lift_value [shlMEffect, shlFlags]

@[cfg_eval] theorem_by shlMEffect8_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (shlMEffect p len 8 am c t) t' = _ := by lift_value [shlMEffect, shlFlags]

@[cfg_eval ↓] theorem_by shlMEffect8_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t : X86.State σ) :
    (applyWrites t (shlMEffect p len 8 am c t).writes).external = _ := by lift_value [shlMEffect, shlFlags]

@[cfg_eval ↓] theorem_by shlMEffect8_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (shlMEffect p len 8 am c) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [shlMEffect, shlFlags]
  · simp only [shlMEffect_components]; rfl

@[cfg_eval ↓] theorem_by shlMClEffect8_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (shlMClEffect p len 8 am t).writes).external = _ := by lift_value [shlMClEffect, shlMEffect, shlFlags]

@[cfg_eval ↓] theorem_by shlMClEffect8_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (shlMClEffect p len 8 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [shlMClEffect, shlMEffect, shlFlags]
  · simp only [shlMClEffect_components]; rfl

end X86Proofs.Lift
