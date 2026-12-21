import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Ror.Generated.Cl.Triple
import X86Proofs.Instructions.Ror.Generated.M.Triple
import X86Proofs.Instructions.Ror.Generated.MCl.Triple
import X86Proofs.Instructions.Ror.Generated.R.Triple
import X86Proofs.Instructions.Ror.Generated.R8.Triple
import X86Proofs.Instructions.Ror.Generated.R8Cl.Triple
import X86Proofs.Instructions.Ror.Operation

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by rorR16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (rorR16Effect p len dst c t) t' = _ := by lift_value [rorR16Effect, rorFlags]

@[cfg_eval] theorem_by rorR16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (rorR16Effect p len dst c t) t' = _ := by lift_value [rorR16Effect, rorFlags]

@[cfg_eval] theorem_by rorR16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (rorR16Effect p len dst c t) t' = _ := by lift_value [rorR16Effect, rorFlags]

@[cfg_eval] theorem_by rorR16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (rorR16Effect p len dst c t) t' = _ := by lift_value [rorR16Effect, rorFlags]

@[cfg_eval] theorem_by rorR16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (rorR16Effect p len dst c t) t' = _ := by lift_value [rorR16Effect, rorFlags]

@[cfg_eval] theorem_by rorR16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (rorR16Effect p len dst c t) t' = _ := by lift_value [rorR16Effect, rorFlags]

@[cfg_eval] theorem_by rorR16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (rorR16Effect p len dst c t) t' = _ := by lift_value [rorR16Effect, rorFlags]

@[cfg_eval] theorem rorR16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (rorR16Effect p len dst c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [rorR16Effect_components])

@[cfg_eval] theorem_by rorR32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (rorR32Effect p len dst c t) t' = _ := by lift_value [rorR32Effect, rorFlags]

@[cfg_eval] theorem_by rorR32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (rorR32Effect p len dst c t) t' = _ := by lift_value [rorR32Effect, rorFlags]

@[cfg_eval] theorem_by rorR32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (rorR32Effect p len dst c t) t' = _ := by lift_value [rorR32Effect, rorFlags]

@[cfg_eval] theorem_by rorR32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (rorR32Effect p len dst c t) t' = _ := by lift_value [rorR32Effect, rorFlags]

@[cfg_eval] theorem_by rorR32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (rorR32Effect p len dst c t) t' = _ := by lift_value [rorR32Effect, rorFlags]

@[cfg_eval] theorem_by rorR32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (rorR32Effect p len dst c t) t' = _ := by lift_value [rorR32Effect, rorFlags]

@[cfg_eval] theorem_by rorR32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (rorR32Effect p len dst c t) t' = _ := by lift_value [rorR32Effect, rorFlags]

@[cfg_eval] theorem rorR32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (rorR32Effect p len dst c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [rorR32Effect_components])

@[cfg_eval] theorem_by rorR64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (rorR64Effect p len dst c t) t' = _ := by lift_value [rorR64Effect, rorFlags]

@[cfg_eval] theorem_by rorR64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (rorR64Effect p len dst c t) t' = _ := by lift_value [rorR64Effect, rorFlags]

@[cfg_eval] theorem_by rorR64Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (rorR64Effect p len dst c t) t' = _ := by lift_value [rorR64Effect, rorFlags]

@[cfg_eval] theorem_by rorR64Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (rorR64Effect p len dst c t) t' = _ := by lift_value [rorR64Effect, rorFlags]

@[cfg_eval] theorem_by rorR64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (rorR64Effect p len dst c t) t' = _ := by lift_value [rorR64Effect, rorFlags]

@[cfg_eval] theorem_by rorR64Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (rorR64Effect p len dst c t) t' = _ := by lift_value [rorR64Effect, rorFlags]

@[cfg_eval] theorem_by rorR64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (rorR64Effect p len dst c t) t' = _ := by lift_value [rorR64Effect, rorFlags]

@[cfg_eval] theorem rorR64Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (rorR64Effect p len dst c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [rorR64Effect_components])

@[cfg_eval] theorem_by rorR16ClEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (rorR16ClEffect p len dst t) t' = _ := by lift_value [rorR16ClEffect, rorR16Effect, rorFlags]

@[cfg_eval] theorem rorR16ClEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (rorR16ClEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [rorR16ClEffect_components])

@[cfg_eval] theorem_by rorR32ClEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (rorR32ClEffect p len dst t) t' = _ := by lift_value [rorR32ClEffect, rorR32Effect, rorFlags]

@[cfg_eval] theorem rorR32ClEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (rorR32ClEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [rorR32ClEffect_components])

@[cfg_eval] theorem_by rorR64ClEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (rorR64ClEffect p len dst t) t' = _ := by lift_value [rorR64ClEffect, rorR64Effect, rorFlags]

@[cfg_eval] theorem rorR64ClEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (rorR64ClEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [rorR64ClEffect_components])

@[cfg_eval] theorem_by rorR8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (rorR8Effect p len dst c t) t' = _ := by lift_value [rorR8Effect, rorFlags]

@[cfg_eval] theorem_by rorR8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (rorR8Effect p len dst c t) t' = _ := by lift_value [rorR8Effect, rorFlags]

@[cfg_eval] theorem_by rorR8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (rorR8Effect p len dst c t) t' = _ := by lift_value [rorR8Effect, rorFlags]

@[cfg_eval] theorem_by rorR8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (rorR8Effect p len dst c t) t' = _ := by lift_value [rorR8Effect, rorFlags]

@[cfg_eval] theorem_by rorR8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (rorR8Effect p len dst c t) t' = _ := by lift_value [rorR8Effect, rorFlags]

@[cfg_eval] theorem_by rorR8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (rorR8Effect p len dst c t) t' = _ := by lift_value [rorR8Effect, rorFlags]

@[cfg_eval] theorem_by rorR8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (rorR8Effect p len dst c t) t' = _ := by lift_value [rorR8Effect, rorFlags]

@[cfg_eval] theorem rorR8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (rorR8Effect p len dst c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [rorR8Effect_components])

@[cfg_eval] theorem_by rorR8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (rorR8NoRexEffect p len dst c t) t' = _ := by lift_value [rorR8NoRexEffect, rorFlags]

@[cfg_eval] theorem_by rorR8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (rorR8NoRexEffect p len dst c t) t' = _ := by lift_value [rorR8NoRexEffect, rorFlags]

@[cfg_eval] theorem_by rorR8NoRexEffect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (rorR8NoRexEffect p len dst c t) t' = _ := by lift_value [rorR8NoRexEffect, rorFlags]

@[cfg_eval] theorem_by rorR8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (rorR8NoRexEffect p len dst c t) t' = _ := by lift_value [rorR8NoRexEffect, rorFlags]

@[cfg_eval] theorem_by rorR8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (rorR8NoRexEffect p len dst c t) t' = _ := by lift_value [rorR8NoRexEffect, rorFlags]

@[cfg_eval] theorem_by rorR8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (rorR8NoRexEffect p len dst c t) t' = _ := by lift_value [rorR8NoRexEffect, rorFlags]

@[cfg_eval] theorem_by rorR8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (rorR8NoRexEffect p len 0 c t) t' = _ := by lift_value [rorR8NoRexEffect, rorFlags, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by rorR8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (rorR8NoRexEffect p len 1 c t) t' = _ := by lift_value [rorR8NoRexEffect, rorFlags, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by rorR8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (rorR8NoRexEffect p len 2 c t) t' = _ := by lift_value [rorR8NoRexEffect, rorFlags, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by rorR8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (rorR8NoRexEffect p len 3 c t) t' = _ := by lift_value [rorR8NoRexEffect, rorFlags, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by rorR8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (rorR8NoRexEffect p len 4 c t) t' = _ := by lift_value [rorR8NoRexEffect, rorFlags, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by rorR8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (rorR8NoRexEffect p len 5 c t) t' = _ := by lift_value [rorR8NoRexEffect, rorFlags, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by rorR8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (rorR8NoRexEffect p len 6 c t) t' = _ := by lift_value [rorR8NoRexEffect, rorFlags, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by rorR8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (rorR8NoRexEffect p len 7 c t) t' = _ := by lift_value [rorR8NoRexEffect, rorFlags, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem rorR8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (rorR8NoRexEffect p len dst c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [rorR8NoRexEffect_components])

@[cfg_eval] theorem_by rorR8ClEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (rorR8ClEffect p len dst t) t' = _ := by lift_value [rorR8ClEffect, rorR8Effect, rorFlags]

@[cfg_eval] theorem rorR8ClEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (rorR8ClEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [rorR8ClEffect_components])

@[cfg_eval] theorem_by rorR8ClNoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (rorR8ClNoRexEffect p len 0 t) t' = _ := by lift_value [rorR8ClNoRexEffect, rorR8NoRexEffect, rorFlags, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by rorR8ClNoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (rorR8ClNoRexEffect p len 1 t) t' = _ := by lift_value [rorR8ClNoRexEffect, rorR8NoRexEffect, rorFlags, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by rorR8ClNoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (rorR8ClNoRexEffect p len 2 t) t' = _ := by lift_value [rorR8ClNoRexEffect, rorR8NoRexEffect, rorFlags, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by rorR8ClNoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (rorR8ClNoRexEffect p len 3 t) t' = _ := by lift_value [rorR8ClNoRexEffect, rorR8NoRexEffect, rorFlags, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by rorR8ClNoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (rorR8ClNoRexEffect p len 4 t) t' = _ := by lift_value [rorR8ClNoRexEffect, rorR8NoRexEffect, rorFlags, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by rorR8ClNoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (rorR8ClNoRexEffect p len 5 t) t' = _ := by lift_value [rorR8ClNoRexEffect, rorR8NoRexEffect, rorFlags, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by rorR8ClNoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (rorR8ClNoRexEffect p len 6 t) t' = _ := by lift_value [rorR8ClNoRexEffect, rorR8NoRexEffect, rorFlags, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by rorR8ClNoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (rorR8ClNoRexEffect p len 7 t) t' = _ := by lift_value [rorR8ClNoRexEffect, rorR8NoRexEffect, rorFlags, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem rorR8ClNoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (rorR8ClNoRexEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [rorR8ClNoRexEffect_components])

@[cfg_eval] theorem_by rorMEffect16_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (rorMEffect p len 16 am c t) t' = _ := by lift_value [rorMEffect, rorFlags]

@[cfg_eval] theorem_by rorMEffect16_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (rorMEffect p len 16 am c t) t' = _ := by lift_value [rorMEffect, rorFlags]

@[cfg_eval] theorem_by rorMEffect16_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (rorMEffect p len 16 am c t) t' = _ := by lift_value [rorMEffect, rorFlags]

@[cfg_eval] theorem_by rorMEffect16_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (rorMEffect p len 16 am c t) t' = _ := by lift_value [rorMEffect, rorFlags]

@[cfg_eval] theorem_by rorMEffect16_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (rorMEffect p len 16 am c t) t' = _ := by lift_value [rorMEffect, rorFlags]

@[cfg_eval] theorem_by rorMEffect16_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (rorMEffect p len 16 am c t) t' = _ := by lift_value [rorMEffect, rorFlags]

@[cfg_eval ↓] theorem_by rorMEffect16_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t : X86.State σ) :
    (applyWrites t (rorMEffect p len 16 am c t).writes).external = _ := by lift_value [rorMEffect, rorFlags]

@[cfg_eval ↓] theorem_by rorMEffect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (rorMEffect p len 16 am c) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [rorMEffect, rorFlags]
  · simp only [rorMEffect_components]; rfl

@[cfg_eval] theorem_by rorMEffect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (rorMEffect p len 32 am c t) t' = _ := by lift_value [rorMEffect, rorFlags]

@[cfg_eval] theorem_by rorMEffect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (rorMEffect p len 32 am c t) t' = _ := by lift_value [rorMEffect, rorFlags]

@[cfg_eval] theorem_by rorMEffect32_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (rorMEffect p len 32 am c t) t' = _ := by lift_value [rorMEffect, rorFlags]

@[cfg_eval] theorem_by rorMEffect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (rorMEffect p len 32 am c t) t' = _ := by lift_value [rorMEffect, rorFlags]

@[cfg_eval] theorem_by rorMEffect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (rorMEffect p len 32 am c t) t' = _ := by lift_value [rorMEffect, rorFlags]

@[cfg_eval] theorem_by rorMEffect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (rorMEffect p len 32 am c t) t' = _ := by lift_value [rorMEffect, rorFlags]

@[cfg_eval ↓] theorem_by rorMEffect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t : X86.State σ) :
    (applyWrites t (rorMEffect p len 32 am c t).writes).external = _ := by lift_value [rorMEffect, rorFlags]

@[cfg_eval ↓] theorem_by rorMEffect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (rorMEffect p len 32 am c) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [rorMEffect, rorFlags]
  · simp only [rorMEffect_components]; rfl

@[cfg_eval] theorem_by rorMEffect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (rorMEffect p len 64 am c t) t' = _ := by lift_value [rorMEffect, rorFlags]

@[cfg_eval] theorem_by rorMEffect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (rorMEffect p len 64 am c t) t' = _ := by lift_value [rorMEffect, rorFlags]

@[cfg_eval] theorem_by rorMEffect64_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (rorMEffect p len 64 am c t) t' = _ := by lift_value [rorMEffect, rorFlags]

@[cfg_eval] theorem_by rorMEffect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (rorMEffect p len 64 am c t) t' = _ := by lift_value [rorMEffect, rorFlags]

@[cfg_eval] theorem_by rorMEffect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (rorMEffect p len 64 am c t) t' = _ := by lift_value [rorMEffect, rorFlags]

@[cfg_eval] theorem_by rorMEffect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (rorMEffect p len 64 am c t) t' = _ := by lift_value [rorMEffect, rorFlags]

@[cfg_eval ↓] theorem_by rorMEffect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t : X86.State σ) :
    (applyWrites t (rorMEffect p len 64 am c t).writes).external = _ := by lift_value [rorMEffect, rorFlags]

@[cfg_eval ↓] theorem_by rorMEffect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (rorMEffect p len 64 am c) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [rorMEffect, rorFlags]
  · simp only [rorMEffect_components]; rfl

@[cfg_eval ↓] theorem_by rorMClEffect16_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (rorMClEffect p len 16 am t).writes).external = _ := by lift_value [rorMClEffect, rorMEffect, rorFlags]

@[cfg_eval ↓] theorem_by rorMClEffect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (rorMClEffect p len 16 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [rorMClEffect, rorMEffect, rorFlags]
  · simp only [rorMClEffect_components]; rfl

@[cfg_eval ↓] theorem_by rorMClEffect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (rorMClEffect p len 32 am t).writes).external = _ := by lift_value [rorMClEffect, rorMEffect, rorFlags]

@[cfg_eval ↓] theorem_by rorMClEffect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (rorMClEffect p len 32 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [rorMClEffect, rorMEffect, rorFlags]
  · simp only [rorMClEffect_components]; rfl

@[cfg_eval ↓] theorem_by rorMClEffect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (rorMClEffect p len 64 am t).writes).external = _ := by lift_value [rorMClEffect, rorMEffect, rorFlags]

@[cfg_eval ↓] theorem_by rorMClEffect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (rorMClEffect p len 64 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [rorMClEffect, rorMEffect, rorFlags]
  · simp only [rorMClEffect_components]; rfl

@[cfg_eval] theorem_by rorMEffect8_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (rorMEffect p len 8 am c t) t' = _ := by lift_value [rorMEffect, rorFlags]

@[cfg_eval] theorem_by rorMEffect8_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (rorMEffect p len 8 am c t) t' = _ := by lift_value [rorMEffect, rorFlags]

@[cfg_eval] theorem_by rorMEffect8_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (rorMEffect p len 8 am c t) t' = _ := by lift_value [rorMEffect, rorFlags]

@[cfg_eval] theorem_by rorMEffect8_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (rorMEffect p len 8 am c t) t' = _ := by lift_value [rorMEffect, rorFlags]

@[cfg_eval] theorem_by rorMEffect8_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (rorMEffect p len 8 am c t) t' = _ := by lift_value [rorMEffect, rorFlags]

@[cfg_eval] theorem_by rorMEffect8_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (rorMEffect p len 8 am c t) t' = _ := by lift_value [rorMEffect, rorFlags]

@[cfg_eval ↓] theorem_by rorMEffect8_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (t : X86.State σ) :
    (applyWrites t (rorMEffect p len 8 am c t).writes).external = _ := by lift_value [rorMEffect, rorFlags]

@[cfg_eval ↓] theorem_by rorMEffect8_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (rorMEffect p len 8 am c) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [rorMEffect, rorFlags]
  · simp only [rorMEffect_components]; rfl

@[cfg_eval ↓] theorem_by rorMClEffect8_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (rorMClEffect p len 8 am t).writes).external = _ := by lift_value [rorMClEffect, rorMEffect, rorFlags]

@[cfg_eval ↓] theorem_by rorMClEffect8_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (rorMClEffect p len 8 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [rorMClEffect, rorMEffect, rorFlags]
  · simp only [rorMClEffect_components]; rfl

end X86Proofs.Lift
