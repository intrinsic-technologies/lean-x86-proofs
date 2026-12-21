import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Rol.Generated.Cl.Triple
import X86Proofs.Instructions.Rol.Generated.M.Triple
import X86Proofs.Instructions.Rol.Generated.MCl.Triple
import X86Proofs.Instructions.Rol.Generated.R.Triple
import X86Proofs.Instructions.Rol.Generated.R8.Triple
import X86Proofs.Instructions.Rol.Generated.R8Cl.Triple
import X86Proofs.Instructions.Rol.Operation

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by rolR16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (rolR16Effect p len dst c t) t' = _ := by lift_value [rolR16Effect, rolFlags]

@[cfg_eval] theorem_by rolR16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (rolR16Effect p len dst c t) t' = _ := by lift_value [rolR16Effect, rolFlags]

@[cfg_eval] theorem_by rolR16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (rolR16Effect p len dst c t) t' = _ := by lift_value [rolR16Effect, rolFlags]

@[cfg_eval] theorem_by rolR16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (rolR16Effect p len dst c t) t' = _ := by lift_value [rolR16Effect, rolFlags]

@[cfg_eval] theorem_by rolR16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (rolR16Effect p len dst c t) t' = _ := by lift_value [rolR16Effect, rolFlags]

@[cfg_eval] theorem_by rolR16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (rolR16Effect p len dst c t) t' = _ := by lift_value [rolR16Effect, rolFlags]

@[cfg_eval] theorem_by rolR16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (rolR16Effect p len dst c t) t' = _ := by lift_value [rolR16Effect, rolFlags]

@[cfg_eval] theorem rolR16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (rolR16Effect p len dst c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [rolR16Effect_components])

@[cfg_eval] theorem_by rolR32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (rolR32Effect p len dst c t) t' = _ := by lift_value [rolR32Effect, rolFlags]

@[cfg_eval] theorem_by rolR32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (rolR32Effect p len dst c t) t' = _ := by lift_value [rolR32Effect, rolFlags]

@[cfg_eval] theorem_by rolR32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (rolR32Effect p len dst c t) t' = _ := by lift_value [rolR32Effect, rolFlags]

@[cfg_eval] theorem_by rolR32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (rolR32Effect p len dst c t) t' = _ := by lift_value [rolR32Effect, rolFlags]

@[cfg_eval] theorem_by rolR32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (rolR32Effect p len dst c t) t' = _ := by lift_value [rolR32Effect, rolFlags]

@[cfg_eval] theorem_by rolR32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (rolR32Effect p len dst c t) t' = _ := by lift_value [rolR32Effect, rolFlags]

@[cfg_eval] theorem_by rolR32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (rolR32Effect p len dst c t) t' = _ := by lift_value [rolR32Effect, rolFlags]

@[cfg_eval] theorem rolR32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (rolR32Effect p len dst c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [rolR32Effect_components])

@[cfg_eval] theorem_by rolR64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (rolR64Effect p len dst c t) t' = _ := by lift_value [rolR64Effect, rolFlags]

@[cfg_eval] theorem_by rolR64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (rolR64Effect p len dst c t) t' = _ := by lift_value [rolR64Effect, rolFlags]

@[cfg_eval] theorem_by rolR64Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (rolR64Effect p len dst c t) t' = _ := by lift_value [rolR64Effect, rolFlags]

@[cfg_eval] theorem_by rolR64Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (rolR64Effect p len dst c t) t' = _ := by lift_value [rolR64Effect, rolFlags]

@[cfg_eval] theorem_by rolR64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (rolR64Effect p len dst c t) t' = _ := by lift_value [rolR64Effect, rolFlags]

@[cfg_eval] theorem_by rolR64Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (rolR64Effect p len dst c t) t' = _ := by lift_value [rolR64Effect, rolFlags]

@[cfg_eval] theorem_by rolR64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (rolR64Effect p len dst c t) t' = _ := by lift_value [rolR64Effect, rolFlags]

@[cfg_eval] theorem rolR64Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (rolR64Effect p len dst c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [rolR64Effect_components])

@[cfg_eval] theorem_by rolR16ClEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (rolR16ClEffect p len dst t) t' = _ := by lift_value [rolR16ClEffect, rolR16Effect, rolFlags]

@[cfg_eval] theorem rolR16ClEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (rolR16ClEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [rolR16ClEffect_components])

@[cfg_eval] theorem_by rolR32ClEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (rolR32ClEffect p len dst t) t' = _ := by lift_value [rolR32ClEffect, rolR32Effect, rolFlags]

@[cfg_eval] theorem rolR32ClEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (rolR32ClEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [rolR32ClEffect_components])

@[cfg_eval] theorem_by rolR64ClEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (rolR64ClEffect p len dst t) t' = _ := by lift_value [rolR64ClEffect, rolR64Effect, rolFlags]

@[cfg_eval] theorem rolR64ClEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (rolR64ClEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [rolR64ClEffect_components])

@[cfg_eval] theorem_by rolR8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (rolR8Effect p len dst c t) t' = _ := by lift_value [rolR8Effect, rolFlags]

@[cfg_eval] theorem_by rolR8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (rolR8Effect p len dst c t) t' = _ := by lift_value [rolR8Effect, rolFlags]

@[cfg_eval] theorem_by rolR8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (rolR8Effect p len dst c t) t' = _ := by lift_value [rolR8Effect, rolFlags]

@[cfg_eval] theorem_by rolR8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (rolR8Effect p len dst c t) t' = _ := by lift_value [rolR8Effect, rolFlags]

@[cfg_eval] theorem_by rolR8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (rolR8Effect p len dst c t) t' = _ := by lift_value [rolR8Effect, rolFlags]

@[cfg_eval] theorem_by rolR8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (rolR8Effect p len dst c t) t' = _ := by lift_value [rolR8Effect, rolFlags]

@[cfg_eval] theorem_by rolR8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (rolR8Effect p len dst c t) t' = _ := by lift_value [rolR8Effect, rolFlags]

@[cfg_eval] theorem rolR8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (rolR8Effect p len dst c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [rolR8Effect_components])

@[cfg_eval] theorem_by rolR8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (rolR8NoRexEffect p len dst c t) t' = _ := by lift_value [rolR8NoRexEffect, rolFlags]

@[cfg_eval] theorem_by rolR8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (rolR8NoRexEffect p len dst c t) t' = _ := by lift_value [rolR8NoRexEffect, rolFlags]

@[cfg_eval] theorem_by rolR8NoRexEffect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (rolR8NoRexEffect p len dst c t) t' = _ := by lift_value [rolR8NoRexEffect, rolFlags]

@[cfg_eval] theorem_by rolR8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (rolR8NoRexEffect p len dst c t) t' = _ := by lift_value [rolR8NoRexEffect, rolFlags]

@[cfg_eval] theorem_by rolR8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (rolR8NoRexEffect p len dst c t) t' = _ := by lift_value [rolR8NoRexEffect, rolFlags]

@[cfg_eval] theorem_by rolR8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (rolR8NoRexEffect p len dst c t) t' = _ := by lift_value [rolR8NoRexEffect, rolFlags]

@[cfg_eval] theorem_by rolR8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (rolR8NoRexEffect p len 0 c t) t' = _ := by lift_value [rolR8NoRexEffect, rolFlags, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by rolR8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (rolR8NoRexEffect p len 1 c t) t' = _ := by lift_value [rolR8NoRexEffect, rolFlags, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by rolR8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (rolR8NoRexEffect p len 2 c t) t' = _ := by lift_value [rolR8NoRexEffect, rolFlags, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by rolR8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (rolR8NoRexEffect p len 3 c t) t' = _ := by lift_value [rolR8NoRexEffect, rolFlags, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by rolR8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (rolR8NoRexEffect p len 4 c t) t' = _ := by lift_value [rolR8NoRexEffect, rolFlags, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by rolR8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (rolR8NoRexEffect p len 5 c t) t' = _ := by lift_value [rolR8NoRexEffect, rolFlags, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by rolR8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (rolR8NoRexEffect p len 6 c t) t' = _ := by lift_value [rolR8NoRexEffect, rolFlags, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by rolR8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (rolR8NoRexEffect p len 7 c t) t' = _ := by lift_value [rolR8NoRexEffect, rolFlags, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem rolR8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (rolR8NoRexEffect p len dst c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [rolR8NoRexEffect_components])

@[cfg_eval] theorem_by rolR8ClEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (rolR8ClEffect p len dst t) t' = _ := by lift_value [rolR8ClEffect, rolR8Effect, rolFlags]

@[cfg_eval] theorem rolR8ClEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (rolR8ClEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [rolR8ClEffect_components])

@[cfg_eval] theorem_by rolR8ClNoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (rolR8ClNoRexEffect p len 0 t) t' = _ := by lift_value [rolR8ClNoRexEffect, rolR8NoRexEffect, rolFlags, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by rolR8ClNoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (rolR8ClNoRexEffect p len 1 t) t' = _ := by lift_value [rolR8ClNoRexEffect, rolR8NoRexEffect, rolFlags, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by rolR8ClNoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (rolR8ClNoRexEffect p len 2 t) t' = _ := by lift_value [rolR8ClNoRexEffect, rolR8NoRexEffect, rolFlags, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by rolR8ClNoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (rolR8ClNoRexEffect p len 3 t) t' = _ := by lift_value [rolR8ClNoRexEffect, rolR8NoRexEffect, rolFlags, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by rolR8ClNoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (rolR8ClNoRexEffect p len 4 t) t' = _ := by lift_value [rolR8ClNoRexEffect, rolR8NoRexEffect, rolFlags, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by rolR8ClNoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (rolR8ClNoRexEffect p len 5 t) t' = _ := by lift_value [rolR8ClNoRexEffect, rolR8NoRexEffect, rolFlags, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by rolR8ClNoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (rolR8ClNoRexEffect p len 6 t) t' = _ := by lift_value [rolR8ClNoRexEffect, rolR8NoRexEffect, rolFlags, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by rolR8ClNoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (rolR8ClNoRexEffect p len 7 t) t' = _ := by lift_value [rolR8ClNoRexEffect, rolR8NoRexEffect, rolFlags, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem rolR8ClNoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (rolR8ClNoRexEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [rolR8ClNoRexEffect_components])

@[cfg_eval] theorem_by rolMEffect16_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (rolMEffect p len 16 am c t) t' = _ := by lift_value [rolMEffect, rolFlags]

@[cfg_eval] theorem_by rolMEffect16_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (rolMEffect p len 16 am c t) t' = _ := by lift_value [rolMEffect, rolFlags]

@[cfg_eval] theorem_by rolMEffect16_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (rolMEffect p len 16 am c t) t' = _ := by lift_value [rolMEffect, rolFlags]

@[cfg_eval] theorem_by rolMEffect16_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (rolMEffect p len 16 am c t) t' = _ := by lift_value [rolMEffect, rolFlags]

@[cfg_eval] theorem_by rolMEffect16_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (rolMEffect p len 16 am c t) t' = _ := by lift_value [rolMEffect, rolFlags]

@[cfg_eval] theorem_by rolMEffect16_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (rolMEffect p len 16 am c t) t' = _ := by lift_value [rolMEffect, rolFlags]

@[cfg_eval ↓] theorem_by rolMEffect16_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t : X86.State σ) :
    (applyWrites t (rolMEffect p len 16 am c t).writes).external = _ := by lift_value [rolMEffect, rolFlags]

@[cfg_eval ↓] theorem_by rolMEffect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (rolMEffect p len 16 am c) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [rolMEffect, rolFlags]
  · simp only [rolMEffect_components]; rfl

@[cfg_eval] theorem_by rolMEffect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (rolMEffect p len 32 am c t) t' = _ := by lift_value [rolMEffect, rolFlags]

@[cfg_eval] theorem_by rolMEffect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (rolMEffect p len 32 am c t) t' = _ := by lift_value [rolMEffect, rolFlags]

@[cfg_eval] theorem_by rolMEffect32_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (rolMEffect p len 32 am c t) t' = _ := by lift_value [rolMEffect, rolFlags]

@[cfg_eval] theorem_by rolMEffect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (rolMEffect p len 32 am c t) t' = _ := by lift_value [rolMEffect, rolFlags]

@[cfg_eval] theorem_by rolMEffect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (rolMEffect p len 32 am c t) t' = _ := by lift_value [rolMEffect, rolFlags]

@[cfg_eval] theorem_by rolMEffect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (rolMEffect p len 32 am c t) t' = _ := by lift_value [rolMEffect, rolFlags]

@[cfg_eval ↓] theorem_by rolMEffect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t : X86.State σ) :
    (applyWrites t (rolMEffect p len 32 am c t).writes).external = _ := by lift_value [rolMEffect, rolFlags]

@[cfg_eval ↓] theorem_by rolMEffect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (rolMEffect p len 32 am c) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [rolMEffect, rolFlags]
  · simp only [rolMEffect_components]; rfl

@[cfg_eval] theorem_by rolMEffect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (rolMEffect p len 64 am c t) t' = _ := by lift_value [rolMEffect, rolFlags]

@[cfg_eval] theorem_by rolMEffect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (rolMEffect p len 64 am c t) t' = _ := by lift_value [rolMEffect, rolFlags]

@[cfg_eval] theorem_by rolMEffect64_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (rolMEffect p len 64 am c t) t' = _ := by lift_value [rolMEffect, rolFlags]

@[cfg_eval] theorem_by rolMEffect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (rolMEffect p len 64 am c t) t' = _ := by lift_value [rolMEffect, rolFlags]

@[cfg_eval] theorem_by rolMEffect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (rolMEffect p len 64 am c t) t' = _ := by lift_value [rolMEffect, rolFlags]

@[cfg_eval] theorem_by rolMEffect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (rolMEffect p len 64 am c t) t' = _ := by lift_value [rolMEffect, rolFlags]

@[cfg_eval ↓] theorem_by rolMEffect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t : X86.State σ) :
    (applyWrites t (rolMEffect p len 64 am c t).writes).external = _ := by lift_value [rolMEffect, rolFlags]

@[cfg_eval ↓] theorem_by rolMEffect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (rolMEffect p len 64 am c) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [rolMEffect, rolFlags]
  · simp only [rolMEffect_components]; rfl

@[cfg_eval ↓] theorem_by rolMClEffect16_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (rolMClEffect p len 16 am t).writes).external = _ := by lift_value [rolMClEffect, rolMEffect, rolFlags]

@[cfg_eval ↓] theorem_by rolMClEffect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (rolMClEffect p len 16 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [rolMClEffect, rolMEffect, rolFlags]
  · simp only [rolMClEffect_components]; rfl

@[cfg_eval ↓] theorem_by rolMClEffect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (rolMClEffect p len 32 am t).writes).external = _ := by lift_value [rolMClEffect, rolMEffect, rolFlags]

@[cfg_eval ↓] theorem_by rolMClEffect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (rolMClEffect p len 32 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [rolMClEffect, rolMEffect, rolFlags]
  · simp only [rolMClEffect_components]; rfl

@[cfg_eval ↓] theorem_by rolMClEffect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (rolMClEffect p len 64 am t).writes).external = _ := by lift_value [rolMClEffect, rolMEffect, rolFlags]

@[cfg_eval ↓] theorem_by rolMClEffect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (rolMClEffect p len 64 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [rolMClEffect, rolMEffect, rolFlags]
  · simp only [rolMClEffect_components]; rfl

@[cfg_eval] theorem_by rolMEffect8_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (rolMEffect p len 8 am c t) t' = _ := by lift_value [rolMEffect, rolFlags]

@[cfg_eval] theorem_by rolMEffect8_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (rolMEffect p len 8 am c t) t' = _ := by lift_value [rolMEffect, rolFlags]

@[cfg_eval] theorem_by rolMEffect8_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (rolMEffect p len 8 am c t) t' = _ := by lift_value [rolMEffect, rolFlags]

@[cfg_eval] theorem_by rolMEffect8_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (rolMEffect p len 8 am c t) t' = _ := by lift_value [rolMEffect, rolFlags]

@[cfg_eval] theorem_by rolMEffect8_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (rolMEffect p len 8 am c t) t' = _ := by lift_value [rolMEffect, rolFlags]

@[cfg_eval] theorem_by rolMEffect8_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (rolMEffect p len 8 am c t) t' = _ := by lift_value [rolMEffect, rolFlags]

@[cfg_eval ↓] theorem_by rolMEffect8_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t : X86.State σ) :
    (applyWrites t (rolMEffect p len 8 am c t).writes).external = _ := by lift_value [rolMEffect, rolFlags]

@[cfg_eval ↓] theorem_by rolMEffect8_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (rolMEffect p len 8 am c) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [rolMEffect, rolFlags]
  · simp only [rolMEffect_components]; rfl

@[cfg_eval ↓] theorem_by rolMClEffect8_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (rolMClEffect p len 8 am t).writes).external = _ := by lift_value [rolMClEffect, rolMEffect, rolFlags]

@[cfg_eval ↓] theorem_by rolMClEffect8_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (rolMClEffect p len 8 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [rolMClEffect, rolMEffect, rolFlags]
  · simp only [rolMClEffect_components]; rfl

end X86Proofs.Lift
