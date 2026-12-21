import X86Proofs.Lift.Eval
import X86Proofs.Instructions.And.Generated.AccImm32.Triple
import X86Proofs.Instructions.And.Generated.AccImm8.Triple
import X86Proofs.Instructions.And.Generated.Imm32.Triple
import X86Proofs.Instructions.And.Generated.Imm8.Triple
import X86Proofs.Instructions.And.Generated.M8Imm8.Triple
import X86Proofs.Instructions.And.Generated.M8R8.Triple
import X86Proofs.Instructions.And.Generated.MImm32.Triple
import X86Proofs.Instructions.And.Generated.MImm8.Triple
import X86Proofs.Instructions.And.Generated.MR.Triple
import X86Proofs.Instructions.And.Generated.R8.Triple
import X86Proofs.Instructions.And.Generated.R8Imm8.Triple
import X86Proofs.Instructions.And.Generated.R8M8.Triple
import X86Proofs.Instructions.And.Generated.RM.Triple
import X86Proofs.Instructions.And.Generated.RR.Triple
import X86Proofs.Instructions.MovLoad.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by andR16R16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (andR16R16Effect p len dst src t) t' = _ := by lift_value [andR16R16Effect]

@[cfg_eval] theorem_by andR16R16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andR16R16Effect p len dst src t) t' = _ := by lift_value [andR16R16Effect]

@[cfg_eval] theorem_by andR16R16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andR16R16Effect p len dst src t) t' = _ := by lift_value [andR16R16Effect]

@[cfg_eval] theorem_by andR16R16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andR16R16Effect p len dst src t) t' = _ := by lift_value [andR16R16Effect]

@[cfg_eval] theorem_by andR16R16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andR16R16Effect p len dst src t) t' = _ := by lift_value [andR16R16Effect]

@[cfg_eval] theorem_by andR16R16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andR16R16Effect p len dst src t) t' = _ := by lift_value [andR16R16Effect]

@[cfg_eval] theorem andR16R16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (andR16R16Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [andR16R16Effect_components])

@[cfg_eval] theorem_by andR32R32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (andR32R32Effect p len dst src t) t' = _ := by lift_value [andR32R32Effect]

@[cfg_eval] theorem_by andR32R32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andR32R32Effect p len dst src t) t' = _ := by lift_value [andR32R32Effect]

@[cfg_eval] theorem_by andR32R32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andR32R32Effect p len dst src t) t' = _ := by lift_value [andR32R32Effect]

@[cfg_eval] theorem_by andR32R32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andR32R32Effect p len dst src t) t' = _ := by lift_value [andR32R32Effect]

@[cfg_eval] theorem_by andR32R32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andR32R32Effect p len dst src t) t' = _ := by lift_value [andR32R32Effect]

@[cfg_eval] theorem_by andR32R32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andR32R32Effect p len dst src t) t' = _ := by lift_value [andR32R32Effect]

@[cfg_eval] theorem andR32R32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (andR32R32Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [andR32R32Effect_components])

@[cfg_eval] theorem_by andR64R64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (andR64R64Effect p dst src t) t' = _ := by lift_value [andR64R64Effect]

@[cfg_eval] theorem_by andR64R64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andR64R64Effect p dst src t) t' = _ := by lift_value [andR64R64Effect]

@[cfg_eval] theorem_by andR64R64Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andR64R64Effect p dst src t) t' = _ := by lift_value [andR64R64Effect]

@[cfg_eval] theorem_by andR64R64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andR64R64Effect p dst src t) t' = _ := by lift_value [andR64R64Effect]

@[cfg_eval] theorem_by andR64R64Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andR64R64Effect p dst src t) t' = _ := by lift_value [andR64R64Effect]

@[cfg_eval] theorem_by andR64R64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andR64R64Effect p dst src t) t' = _ := by lift_value [andR64R64Effect]

@[cfg_eval] theorem andR64R64Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (andR64R64Effect p dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [andR64R64Effect_components])

@[cfg_eval] theorem_by andR8R8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (andR8R8Effect p len dst src t) t' = _ := by lift_value [andR8R8Effect]

@[cfg_eval] theorem_by andR8R8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andR8R8Effect p len dst src t) t' = _ := by lift_value [andR8R8Effect]

@[cfg_eval] theorem_by andR8R8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andR8R8Effect p len dst src t) t' = _ := by lift_value [andR8R8Effect]

@[cfg_eval] theorem_by andR8R8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andR8R8Effect p len dst src t) t' = _ := by lift_value [andR8R8Effect]

@[cfg_eval] theorem_by andR8R8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andR8R8Effect p len dst src t) t' = _ := by lift_value [andR8R8Effect]

@[cfg_eval] theorem_by andR8R8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andR8R8Effect p len dst src t) t' = _ := by lift_value [andR8R8Effect]

@[cfg_eval] theorem andR8R8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (andR8R8Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [andR8R8Effect_components])

@[cfg_eval] theorem_by andR8R8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [andR8R8NoRexEffect]

@[cfg_eval] theorem_by andR8R8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [andR8R8NoRexEffect]

@[cfg_eval] theorem_by andR8R8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [andR8R8NoRexEffect]

@[cfg_eval] theorem_by andR8R8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [andR8R8NoRexEffect]

@[cfg_eval] theorem_by andR8R8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [andR8R8NoRexEffect]

@[cfg_eval] theorem_by andR8R8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (andR8R8NoRexEffect p len 0 src t) t' = _ := by lift_value [andR8R8NoRexEffect, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by andR8R8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (andR8R8NoRexEffect p len 1 src t) t' = _ := by lift_value [andR8R8NoRexEffect, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by andR8R8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (andR8R8NoRexEffect p len 2 src t) t' = _ := by lift_value [andR8R8NoRexEffect, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by andR8R8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (andR8R8NoRexEffect p len 3 src t) t' = _ := by lift_value [andR8R8NoRexEffect, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by andR8R8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (andR8R8NoRexEffect p len 4 src t) t' = _ := by lift_value [andR8R8NoRexEffect, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by andR8R8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (andR8R8NoRexEffect p len 5 src t) t' = _ := by lift_value [andR8R8NoRexEffect, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by andR8R8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (andR8R8NoRexEffect p len 6 src t) t' = _ := by lift_value [andR8R8NoRexEffect, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by andR8R8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (andR8R8NoRexEffect p len 7 src t) t' = _ := by lift_value [andR8R8NoRexEffect, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem andR8R8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (andR8R8NoRexEffect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [andR8R8NoRexEffect_components])

@[cfg_eval] theorem_by andR16Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (andR16Imm8Effect p len dst imm t) t' = _ := by lift_value [andR16Imm8Effect]

@[cfg_eval] theorem_by andR16Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andR16Imm8Effect p len dst imm t) t' = _ := by lift_value [andR16Imm8Effect]

@[cfg_eval] theorem_by andR16Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andR16Imm8Effect p len dst imm t) t' = _ := by lift_value [andR16Imm8Effect]

@[cfg_eval] theorem_by andR16Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andR16Imm8Effect p len dst imm t) t' = _ := by lift_value [andR16Imm8Effect]

@[cfg_eval] theorem_by andR16Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andR16Imm8Effect p len dst imm t) t' = _ := by lift_value [andR16Imm8Effect]

@[cfg_eval] theorem_by andR16Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andR16Imm8Effect p len dst imm t) t' = _ := by lift_value [andR16Imm8Effect]

@[cfg_eval] theorem andR16Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (andR16Imm8Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [andR16Imm8Effect_components])

@[cfg_eval] theorem_by andR32Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (andR32Imm8Effect p len dst imm t) t' = _ := by lift_value [andR32Imm8Effect]

@[cfg_eval] theorem_by andR32Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andR32Imm8Effect p len dst imm t) t' = _ := by lift_value [andR32Imm8Effect]

@[cfg_eval] theorem_by andR32Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andR32Imm8Effect p len dst imm t) t' = _ := by lift_value [andR32Imm8Effect]

@[cfg_eval] theorem_by andR32Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andR32Imm8Effect p len dst imm t) t' = _ := by lift_value [andR32Imm8Effect]

@[cfg_eval] theorem_by andR32Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andR32Imm8Effect p len dst imm t) t' = _ := by lift_value [andR32Imm8Effect]

@[cfg_eval] theorem_by andR32Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andR32Imm8Effect p len dst imm t) t' = _ := by lift_value [andR32Imm8Effect]

@[cfg_eval] theorem andR32Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (andR32Imm8Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [andR32Imm8Effect_components])

@[cfg_eval] theorem_by andR64Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (andR64Imm8Effect p dst imm t) t' = _ := by lift_value [andR64Imm8Effect]

@[cfg_eval] theorem_by andR64Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andR64Imm8Effect p dst imm t) t' = _ := by lift_value [andR64Imm8Effect]

@[cfg_eval] theorem_by andR64Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andR64Imm8Effect p dst imm t) t' = _ := by lift_value [andR64Imm8Effect]

@[cfg_eval] theorem_by andR64Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andR64Imm8Effect p dst imm t) t' = _ := by lift_value [andR64Imm8Effect]

@[cfg_eval] theorem_by andR64Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andR64Imm8Effect p dst imm t) t' = _ := by lift_value [andR64Imm8Effect]

@[cfg_eval] theorem_by andR64Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andR64Imm8Effect p dst imm t) t' = _ := by lift_value [andR64Imm8Effect]

@[cfg_eval] theorem andR64Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (andR64Imm8Effect p dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [andR64Imm8Effect_components])

@[cfg_eval] theorem_by andR16Imm16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (andR16Imm16Effect p len dst imm t) t' = _ := by lift_value [andR16Imm16Effect]

@[cfg_eval] theorem_by andR16Imm16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andR16Imm16Effect p len dst imm t) t' = _ := by lift_value [andR16Imm16Effect]

@[cfg_eval] theorem_by andR16Imm16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andR16Imm16Effect p len dst imm t) t' = _ := by lift_value [andR16Imm16Effect]

@[cfg_eval] theorem_by andR16Imm16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andR16Imm16Effect p len dst imm t) t' = _ := by lift_value [andR16Imm16Effect]

@[cfg_eval] theorem_by andR16Imm16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andR16Imm16Effect p len dst imm t) t' = _ := by lift_value [andR16Imm16Effect]

@[cfg_eval] theorem_by andR16Imm16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andR16Imm16Effect p len dst imm t) t' = _ := by lift_value [andR16Imm16Effect]

@[cfg_eval] theorem andR16Imm16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (andR16Imm16Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [andR16Imm16Effect_components])

@[cfg_eval] theorem_by andR32Imm32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (andR32Imm32Effect p len dst imm t) t' = _ := by lift_value [andR32Imm32Effect]

@[cfg_eval] theorem_by andR32Imm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andR32Imm32Effect p len dst imm t) t' = _ := by lift_value [andR32Imm32Effect]

@[cfg_eval] theorem_by andR32Imm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andR32Imm32Effect p len dst imm t) t' = _ := by lift_value [andR32Imm32Effect]

@[cfg_eval] theorem_by andR32Imm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andR32Imm32Effect p len dst imm t) t' = _ := by lift_value [andR32Imm32Effect]

@[cfg_eval] theorem_by andR32Imm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andR32Imm32Effect p len dst imm t) t' = _ := by lift_value [andR32Imm32Effect]

@[cfg_eval] theorem_by andR32Imm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andR32Imm32Effect p len dst imm t) t' = _ := by lift_value [andR32Imm32Effect]

@[cfg_eval] theorem andR32Imm32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (andR32Imm32Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [andR32Imm32Effect_components])

@[cfg_eval] theorem_by andR64Imm32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (andR64Imm32Effect p dst imm t) t' = _ := by lift_value [andR64Imm32Effect]

@[cfg_eval] theorem_by andR64Imm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andR64Imm32Effect p dst imm t) t' = _ := by lift_value [andR64Imm32Effect]

@[cfg_eval] theorem_by andR64Imm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andR64Imm32Effect p dst imm t) t' = _ := by lift_value [andR64Imm32Effect]

@[cfg_eval] theorem_by andR64Imm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andR64Imm32Effect p dst imm t) t' = _ := by lift_value [andR64Imm32Effect]

@[cfg_eval] theorem_by andR64Imm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andR64Imm32Effect p dst imm t) t' = _ := by lift_value [andR64Imm32Effect]

@[cfg_eval] theorem_by andR64Imm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andR64Imm32Effect p dst imm t) t' = _ := by lift_value [andR64Imm32Effect]

@[cfg_eval] theorem andR64Imm32Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (andR64Imm32Effect p dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [andR64Imm32Effect_components])

@[cfg_eval] theorem_by andR8Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (andR8Imm8Effect p len dst imm t) t' = _ := by lift_value [andR8Imm8Effect]

@[cfg_eval] theorem_by andR8Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andR8Imm8Effect p len dst imm t) t' = _ := by lift_value [andR8Imm8Effect]

@[cfg_eval] theorem_by andR8Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andR8Imm8Effect p len dst imm t) t' = _ := by lift_value [andR8Imm8Effect]

@[cfg_eval] theorem_by andR8Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andR8Imm8Effect p len dst imm t) t' = _ := by lift_value [andR8Imm8Effect]

@[cfg_eval] theorem_by andR8Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andR8Imm8Effect p len dst imm t) t' = _ := by lift_value [andR8Imm8Effect]

@[cfg_eval] theorem_by andR8Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andR8Imm8Effect p len dst imm t) t' = _ := by lift_value [andR8Imm8Effect]

@[cfg_eval] theorem andR8Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (andR8Imm8Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [andR8Imm8Effect_components])

@[cfg_eval] theorem_by andR8Imm8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [andR8Imm8NoRexEffect]

@[cfg_eval] theorem_by andR8Imm8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [andR8Imm8NoRexEffect]

@[cfg_eval] theorem_by andR8Imm8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [andR8Imm8NoRexEffect]

@[cfg_eval] theorem_by andR8Imm8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [andR8Imm8NoRexEffect]

@[cfg_eval] theorem_by andR8Imm8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [andR8Imm8NoRexEffect]

@[cfg_eval] theorem_by andR8Imm8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (andR8Imm8NoRexEffect p len 0 imm t) t' = _ := by lift_value [andR8Imm8NoRexEffect, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by andR8Imm8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (andR8Imm8NoRexEffect p len 1 imm t) t' = _ := by lift_value [andR8Imm8NoRexEffect, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by andR8Imm8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (andR8Imm8NoRexEffect p len 2 imm t) t' = _ := by lift_value [andR8Imm8NoRexEffect, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by andR8Imm8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (andR8Imm8NoRexEffect p len 3 imm t) t' = _ := by lift_value [andR8Imm8NoRexEffect, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by andR8Imm8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (andR8Imm8NoRexEffect p len 4 imm t) t' = _ := by lift_value [andR8Imm8NoRexEffect, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by andR8Imm8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (andR8Imm8NoRexEffect p len 5 imm t) t' = _ := by lift_value [andR8Imm8NoRexEffect, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by andR8Imm8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (andR8Imm8NoRexEffect p len 6 imm t) t' = _ := by lift_value [andR8Imm8NoRexEffect, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by andR8Imm8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (andR8Imm8NoRexEffect p len 7 imm t) t' = _ := by lift_value [andR8Imm8NoRexEffect, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem andR8Imm8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (andR8Imm8NoRexEffect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [andR8Imm8NoRexEffect_components])

@[cfg_eval] theorem_by andAlImm8Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (andAlImm8Effect p imm t) t' = _ := by lift_value [andAlImm8Effect]

@[cfg_eval] theorem_by andAlImm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andAlImm8Effect p imm t) t' = _ := by lift_value [andAlImm8Effect]

@[cfg_eval] theorem_by andAlImm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andAlImm8Effect p imm t) t' = _ := by lift_value [andAlImm8Effect]

@[cfg_eval] theorem_by andAlImm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andAlImm8Effect p imm t) t' = _ := by lift_value [andAlImm8Effect]

@[cfg_eval] theorem_by andAlImm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andAlImm8Effect p imm t) t' = _ := by lift_value [andAlImm8Effect]

@[cfg_eval] theorem_by andAlImm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andAlImm8Effect p imm t) t' = _ := by lift_value [andAlImm8Effect]

@[cfg_eval] theorem andAlImm8Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (andAlImm8Effect p imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [andAlImm8Effect_components])

@[cfg_eval] theorem_by andAxImm16Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (andAxImm16Effect p imm t) t' = _ := by lift_value [andAxImm16Effect]

@[cfg_eval] theorem_by andAxImm16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andAxImm16Effect p imm t) t' = _ := by lift_value [andAxImm16Effect]

@[cfg_eval] theorem_by andAxImm16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andAxImm16Effect p imm t) t' = _ := by lift_value [andAxImm16Effect]

@[cfg_eval] theorem_by andAxImm16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andAxImm16Effect p imm t) t' = _ := by lift_value [andAxImm16Effect]

@[cfg_eval] theorem_by andAxImm16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andAxImm16Effect p imm t) t' = _ := by lift_value [andAxImm16Effect]

@[cfg_eval] theorem_by andAxImm16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andAxImm16Effect p imm t) t' = _ := by lift_value [andAxImm16Effect]

@[cfg_eval] theorem andAxImm16Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 16) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (andAxImm16Effect p imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [andAxImm16Effect_components])

@[cfg_eval] theorem_by andEaxImm32Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (andEaxImm32Effect p imm t) t' = _ := by lift_value [andEaxImm32Effect]

@[cfg_eval] theorem_by andEaxImm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andEaxImm32Effect p imm t) t' = _ := by lift_value [andEaxImm32Effect]

@[cfg_eval] theorem_by andEaxImm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andEaxImm32Effect p imm t) t' = _ := by lift_value [andEaxImm32Effect]

@[cfg_eval] theorem_by andEaxImm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andEaxImm32Effect p imm t) t' = _ := by lift_value [andEaxImm32Effect]

@[cfg_eval] theorem_by andEaxImm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andEaxImm32Effect p imm t) t' = _ := by lift_value [andEaxImm32Effect]

@[cfg_eval] theorem_by andEaxImm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andEaxImm32Effect p imm t) t' = _ := by lift_value [andEaxImm32Effect]

@[cfg_eval] theorem andEaxImm32Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (andEaxImm32Effect p imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [andEaxImm32Effect_components])

@[cfg_eval] theorem_by andRaxImm32Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (andRaxImm32Effect p imm t) t' = _ := by lift_value [andRaxImm32Effect]

@[cfg_eval] theorem_by andRaxImm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andRaxImm32Effect p imm t) t' = _ := by lift_value [andRaxImm32Effect]

@[cfg_eval] theorem_by andRaxImm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andRaxImm32Effect p imm t) t' = _ := by lift_value [andRaxImm32Effect]

@[cfg_eval] theorem_by andRaxImm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andRaxImm32Effect p imm t) t' = _ := by lift_value [andRaxImm32Effect]

@[cfg_eval] theorem_by andRaxImm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andRaxImm32Effect p imm t) t' = _ := by lift_value [andRaxImm32Effect]

@[cfg_eval] theorem_by andRaxImm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andRaxImm32Effect p imm t) t' = _ := by lift_value [andRaxImm32Effect]

@[cfg_eval] theorem andRaxImm32Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (andRaxImm32Effect p imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [andRaxImm32Effect_components])

@[cfg_eval] theorem_by andR16M16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (andR16M16Effect p len dst am t) t' = _ := by lift_value [andR16M16Effect]

@[cfg_eval] theorem_by andR16M16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andR16M16Effect p len dst am t) t' = _ := by lift_value [andR16M16Effect]

@[cfg_eval] theorem_by andR16M16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andR16M16Effect p len dst am t) t' = _ := by lift_value [andR16M16Effect]

@[cfg_eval] theorem_by andR16M16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andR16M16Effect p len dst am t) t' = _ := by lift_value [andR16M16Effect]

@[cfg_eval] theorem_by andR16M16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andR16M16Effect p len dst am t) t' = _ := by lift_value [andR16M16Effect]

@[cfg_eval] theorem_by andR16M16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andR16M16Effect p len dst am t) t' = _ := by lift_value [andR16M16Effect]

@[cfg_eval ↓] theorem andR16M16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 2) (andR16M16Effect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 2 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [andR16M16Effect_components])

@[cfg_eval] theorem_by andR32M32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (andR32M32Effect p len dst am t) t' = _ := by lift_value [andR32M32Effect]

@[cfg_eval] theorem_by andR32M32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andR32M32Effect p len dst am t) t' = _ := by lift_value [andR32M32Effect]

@[cfg_eval] theorem_by andR32M32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andR32M32Effect p len dst am t) t' = _ := by lift_value [andR32M32Effect]

@[cfg_eval] theorem_by andR32M32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andR32M32Effect p len dst am t) t' = _ := by lift_value [andR32M32Effect]

@[cfg_eval] theorem_by andR32M32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andR32M32Effect p len dst am t) t' = _ := by lift_value [andR32M32Effect]

@[cfg_eval] theorem_by andR32M32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andR32M32Effect p len dst am t) t' = _ := by lift_value [andR32M32Effect]

@[cfg_eval ↓] theorem andR32M32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 4) (andR32M32Effect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 4 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [andR32M32Effect_components])

@[cfg_eval] theorem_by andR64M64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (andR64M64Effect p dst am t) t' = _ := by lift_value [andR64M64Effect, movLoadLen]

@[cfg_eval] theorem_by andR64M64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andR64M64Effect p dst am t) t' = _ := by lift_value [andR64M64Effect, movLoadLen]

@[cfg_eval] theorem_by andR64M64Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andR64M64Effect p dst am t) t' = _ := by lift_value [andR64M64Effect, movLoadLen]

@[cfg_eval] theorem_by andR64M64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andR64M64Effect p dst am t) t' = _ := by lift_value [andR64M64Effect, movLoadLen]

@[cfg_eval] theorem_by andR64M64Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andR64M64Effect p dst am t) t' = _ := by lift_value [andR64M64Effect, movLoadLen]

@[cfg_eval] theorem_by andR64M64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andR64M64Effect p dst am t) t' = _ := by lift_value [andR64M64Effect, movLoadLen]

@[cfg_eval ↓] theorem andR64M64Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 8) (andR64M64Effect p dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 8 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [andR64M64Effect_components])

@[cfg_eval] theorem_by andR8M8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (andR8M8Effect p len dst am t) t' = _ := by lift_value [andR8M8Effect]

@[cfg_eval] theorem_by andR8M8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andR8M8Effect p len dst am t) t' = _ := by lift_value [andR8M8Effect]

@[cfg_eval] theorem_by andR8M8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andR8M8Effect p len dst am t) t' = _ := by lift_value [andR8M8Effect]

@[cfg_eval] theorem_by andR8M8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andR8M8Effect p len dst am t) t' = _ := by lift_value [andR8M8Effect]

@[cfg_eval] theorem_by andR8M8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andR8M8Effect p len dst am t) t' = _ := by lift_value [andR8M8Effect]

@[cfg_eval] theorem_by andR8M8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andR8M8Effect p len dst am t) t' = _ := by lift_value [andR8M8Effect]

@[cfg_eval ↓] theorem andR8M8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 1) (andR8M8Effect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 1 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [andR8M8Effect_components])

@[cfg_eval] theorem_by andR8M8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [andR8M8NoRexEffect]

@[cfg_eval] theorem_by andR8M8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [andR8M8NoRexEffect]

@[cfg_eval] theorem_by andR8M8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [andR8M8NoRexEffect]

@[cfg_eval] theorem_by andR8M8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [andR8M8NoRexEffect]

@[cfg_eval] theorem_by andR8M8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [andR8M8NoRexEffect]

@[cfg_eval] theorem_by andR8M8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (andR8M8NoRexEffect p len 0 am t) t' = _ := by lift_value [andR8M8NoRexEffect, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by andR8M8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (andR8M8NoRexEffect p len 1 am t) t' = _ := by lift_value [andR8M8NoRexEffect, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by andR8M8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (andR8M8NoRexEffect p len 2 am t) t' = _ := by lift_value [andR8M8NoRexEffect, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by andR8M8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (andR8M8NoRexEffect p len 3 am t) t' = _ := by lift_value [andR8M8NoRexEffect, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by andR8M8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (andR8M8NoRexEffect p len 4 am t) t' = _ := by lift_value [andR8M8NoRexEffect, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by andR8M8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (andR8M8NoRexEffect p len 5 am t) t' = _ := by lift_value [andR8M8NoRexEffect, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by andR8M8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (andR8M8NoRexEffect p len 6 am t) t' = _ := by lift_value [andR8M8NoRexEffect, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by andR8M8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (andR8M8NoRexEffect p len 7 am t) t' = _ := by lift_value [andR8M8NoRexEffect, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval ↓] theorem andR8M8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 1) (andR8M8NoRexEffect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 1 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [andR8M8NoRexEffect_components])

@[cfg_eval] theorem_by andMREffect16_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andMREffect p len 16 src am t) t' = _ := by lift_value [andMREffect]

@[cfg_eval] theorem_by andMREffect16_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andMREffect p len 16 src am t) t' = _ := by lift_value [andMREffect]

@[cfg_eval] theorem_by andMREffect16_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andMREffect p len 16 src am t) t' = _ := by lift_value [andMREffect]

@[cfg_eval] theorem_by andMREffect16_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andMREffect p len 16 src am t) t' = _ := by lift_value [andMREffect]

@[cfg_eval] theorem_by andMREffect16_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andMREffect p len 16 src am t) t' = _ := by lift_value [andMREffect]

@[cfg_eval ↓] theorem_by andMREffect16_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (andMREffect p len 16 src am t).writes).external = _ := by lift_value [andMREffect]

@[cfg_eval ↓] theorem_by andMREffect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (andMREffect p len 16 src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [andMREffect]
  · simp only [andMREffect_components]; rfl

@[cfg_eval] theorem_by andMREffect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andMREffect p len 32 src am t) t' = _ := by lift_value [andMREffect]

@[cfg_eval] theorem_by andMREffect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andMREffect p len 32 src am t) t' = _ := by lift_value [andMREffect]

@[cfg_eval] theorem_by andMREffect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andMREffect p len 32 src am t) t' = _ := by lift_value [andMREffect]

@[cfg_eval] theorem_by andMREffect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andMREffect p len 32 src am t) t' = _ := by lift_value [andMREffect]

@[cfg_eval] theorem_by andMREffect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andMREffect p len 32 src am t) t' = _ := by lift_value [andMREffect]

@[cfg_eval ↓] theorem_by andMREffect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (andMREffect p len 32 src am t).writes).external = _ := by lift_value [andMREffect]

@[cfg_eval ↓] theorem_by andMREffect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (andMREffect p len 32 src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [andMREffect]
  · simp only [andMREffect_components]; rfl

@[cfg_eval] theorem_by andMREffect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andMREffect p len 64 src am t) t' = _ := by lift_value [andMREffect]

@[cfg_eval] theorem_by andMREffect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andMREffect p len 64 src am t) t' = _ := by lift_value [andMREffect]

@[cfg_eval] theorem_by andMREffect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andMREffect p len 64 src am t) t' = _ := by lift_value [andMREffect]

@[cfg_eval] theorem_by andMREffect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andMREffect p len 64 src am t) t' = _ := by lift_value [andMREffect]

@[cfg_eval] theorem_by andMREffect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andMREffect p len 64 src am t) t' = _ := by lift_value [andMREffect]

@[cfg_eval ↓] theorem_by andMREffect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (andMREffect p len 64 src am t).writes).external = _ := by lift_value [andMREffect]

@[cfg_eval ↓] theorem_by andMREffect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (andMREffect p len 64 src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [andMREffect]
  · simp only [andMREffect_components]; rfl

@[cfg_eval] theorem_by andMREffect8_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andMREffect p len 8 src am t) t' = _ := by lift_value [andMREffect]

@[cfg_eval] theorem_by andMREffect8_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andMREffect p len 8 src am t) t' = _ := by lift_value [andMREffect]

@[cfg_eval] theorem_by andMREffect8_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andMREffect p len 8 src am t) t' = _ := by lift_value [andMREffect]

@[cfg_eval] theorem_by andMREffect8_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andMREffect p len 8 src am t) t' = _ := by lift_value [andMREffect]

@[cfg_eval] theorem_by andMREffect8_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andMREffect p len 8 src am t) t' = _ := by lift_value [andMREffect]

@[cfg_eval ↓] theorem_by andMREffect8_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (andMREffect p len 8 src am t).writes).external = _ := by lift_value [andMREffect]

@[cfg_eval ↓] theorem_by andMREffect8_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (andMREffect p len 8 src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [andMREffect]
  · simp only [andMREffect_components]; rfl

@[cfg_eval] theorem_by andM8R8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andM8R8NoRexEffect p len src am t) t' = _ := by lift_value [andM8R8NoRexEffect]

@[cfg_eval] theorem_by andM8R8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andM8R8NoRexEffect p len src am t) t' = _ := by lift_value [andM8R8NoRexEffect]

@[cfg_eval] theorem_by andM8R8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andM8R8NoRexEffect p len src am t) t' = _ := by lift_value [andM8R8NoRexEffect]

@[cfg_eval] theorem_by andM8R8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andM8R8NoRexEffect p len src am t) t' = _ := by lift_value [andM8R8NoRexEffect]

@[cfg_eval] theorem_by andM8R8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andM8R8NoRexEffect p len src am t) t' = _ := by lift_value [andM8R8NoRexEffect]

@[cfg_eval ↓] theorem_by andM8R8NoRexEffect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (andM8R8NoRexEffect p len src am t).writes).external = _ := by lift_value [andM8R8NoRexEffect]

@[cfg_eval ↓] theorem_by andM8R8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (andM8R8NoRexEffect p len src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [andM8R8NoRexEffect]
  · simp only [andM8R8NoRexEffect_components]; rfl

@[cfg_eval] theorem_by andM8Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andM8Imm8Effect p len am imm t) t' = _ := by lift_value [andM8Imm8Effect]

@[cfg_eval] theorem_by andM8Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andM8Imm8Effect p len am imm t) t' = _ := by lift_value [andM8Imm8Effect]

@[cfg_eval] theorem_by andM8Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andM8Imm8Effect p len am imm t) t' = _ := by lift_value [andM8Imm8Effect]

@[cfg_eval] theorem_by andM8Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andM8Imm8Effect p len am imm t) t' = _ := by lift_value [andM8Imm8Effect]

@[cfg_eval] theorem_by andM8Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andM8Imm8Effect p len am imm t) t' = _ := by lift_value [andM8Imm8Effect]

@[cfg_eval ↓] theorem_by andM8Imm8Effect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t : X86.State σ) :
    (applyWrites t (andM8Imm8Effect p len am imm t).writes).external = _ := by lift_value [andM8Imm8Effect]

@[cfg_eval ↓] theorem_by andM8Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (andM8Imm8Effect p len am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [andM8Imm8Effect]
  · simp only [andM8Imm8Effect_components]; rfl

@[cfg_eval] theorem_by andMImm8Effect16_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andMImm8Effect p len 16 am imm t) t' = _ := by lift_value [andMImm8Effect]

@[cfg_eval] theorem_by andMImm8Effect16_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andMImm8Effect p len 16 am imm t) t' = _ := by lift_value [andMImm8Effect]

@[cfg_eval] theorem_by andMImm8Effect16_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andMImm8Effect p len 16 am imm t) t' = _ := by lift_value [andMImm8Effect]

@[cfg_eval] theorem_by andMImm8Effect16_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andMImm8Effect p len 16 am imm t) t' = _ := by lift_value [andMImm8Effect]

@[cfg_eval] theorem_by andMImm8Effect16_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andMImm8Effect p len 16 am imm t) t' = _ := by lift_value [andMImm8Effect]

@[cfg_eval ↓] theorem_by andMImm8Effect16_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t : X86.State σ) :
    (applyWrites t (andMImm8Effect p len 16 am imm t).writes).external = _ := by lift_value [andMImm8Effect]

@[cfg_eval ↓] theorem_by andMImm8Effect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (andMImm8Effect p len 16 am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [andMImm8Effect]
  · simp only [andMImm8Effect_components]; rfl

@[cfg_eval] theorem_by andMImm8Effect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andMImm8Effect p len 32 am imm t) t' = _ := by lift_value [andMImm8Effect]

@[cfg_eval] theorem_by andMImm8Effect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andMImm8Effect p len 32 am imm t) t' = _ := by lift_value [andMImm8Effect]

@[cfg_eval] theorem_by andMImm8Effect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andMImm8Effect p len 32 am imm t) t' = _ := by lift_value [andMImm8Effect]

@[cfg_eval] theorem_by andMImm8Effect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andMImm8Effect p len 32 am imm t) t' = _ := by lift_value [andMImm8Effect]

@[cfg_eval] theorem_by andMImm8Effect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andMImm8Effect p len 32 am imm t) t' = _ := by lift_value [andMImm8Effect]

@[cfg_eval ↓] theorem_by andMImm8Effect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t : X86.State σ) :
    (applyWrites t (andMImm8Effect p len 32 am imm t).writes).external = _ := by lift_value [andMImm8Effect]

@[cfg_eval ↓] theorem_by andMImm8Effect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (andMImm8Effect p len 32 am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [andMImm8Effect]
  · simp only [andMImm8Effect_components]; rfl

@[cfg_eval] theorem_by andMImm8Effect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andMImm8Effect p len 64 am imm t) t' = _ := by lift_value [andMImm8Effect]

@[cfg_eval] theorem_by andMImm8Effect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andMImm8Effect p len 64 am imm t) t' = _ := by lift_value [andMImm8Effect]

@[cfg_eval] theorem_by andMImm8Effect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andMImm8Effect p len 64 am imm t) t' = _ := by lift_value [andMImm8Effect]

@[cfg_eval] theorem_by andMImm8Effect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andMImm8Effect p len 64 am imm t) t' = _ := by lift_value [andMImm8Effect]

@[cfg_eval] theorem_by andMImm8Effect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andMImm8Effect p len 64 am imm t) t' = _ := by lift_value [andMImm8Effect]

@[cfg_eval ↓] theorem_by andMImm8Effect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t : X86.State σ) :
    (applyWrites t (andMImm8Effect p len 64 am imm t).writes).external = _ := by lift_value [andMImm8Effect]

@[cfg_eval ↓] theorem_by andMImm8Effect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (andMImm8Effect p len 64 am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [andMImm8Effect]
  · simp only [andMImm8Effect_components]; rfl

@[cfg_eval] theorem_by andM16Imm16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andM16Imm16Effect p len am imm t) t' = _ := by lift_value [andM16Imm16Effect]

@[cfg_eval] theorem_by andM16Imm16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andM16Imm16Effect p len am imm t) t' = _ := by lift_value [andM16Imm16Effect]

@[cfg_eval] theorem_by andM16Imm16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andM16Imm16Effect p len am imm t) t' = _ := by lift_value [andM16Imm16Effect]

@[cfg_eval] theorem_by andM16Imm16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andM16Imm16Effect p len am imm t) t' = _ := by lift_value [andM16Imm16Effect]

@[cfg_eval] theorem_by andM16Imm16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andM16Imm16Effect p len am imm t) t' = _ := by lift_value [andM16Imm16Effect]

@[cfg_eval ↓] theorem_by andM16Imm16Effect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t : X86.State σ) :
    (applyWrites t (andM16Imm16Effect p len am imm t).writes).external = _ := by lift_value [andM16Imm16Effect]

@[cfg_eval ↓] theorem_by andM16Imm16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (andM16Imm16Effect p len am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [andM16Imm16Effect]
  · simp only [andM16Imm16Effect_components]; rfl

@[cfg_eval] theorem_by andMImm32Effect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andMImm32Effect p len 32 am imm t) t' = _ := by lift_value [andMImm32Effect]

@[cfg_eval] theorem_by andMImm32Effect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andMImm32Effect p len 32 am imm t) t' = _ := by lift_value [andMImm32Effect]

@[cfg_eval] theorem_by andMImm32Effect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andMImm32Effect p len 32 am imm t) t' = _ := by lift_value [andMImm32Effect]

@[cfg_eval] theorem_by andMImm32Effect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andMImm32Effect p len 32 am imm t) t' = _ := by lift_value [andMImm32Effect]

@[cfg_eval] theorem_by andMImm32Effect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andMImm32Effect p len 32 am imm t) t' = _ := by lift_value [andMImm32Effect]

@[cfg_eval ↓] theorem_by andMImm32Effect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t : X86.State σ) :
    (applyWrites t (andMImm32Effect p len 32 am imm t).writes).external = _ := by lift_value [andMImm32Effect]

@[cfg_eval ↓] theorem_by andMImm32Effect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (andMImm32Effect p len 32 am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [andMImm32Effect]
  · simp only [andMImm32Effect_components]; rfl

@[cfg_eval] theorem_by andMImm32Effect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (andMImm32Effect p len 64 am imm t) t' = _ := by lift_value [andMImm32Effect]

@[cfg_eval] theorem_by andMImm32Effect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (andMImm32Effect p len 64 am imm t) t' = _ := by lift_value [andMImm32Effect]

@[cfg_eval] theorem_by andMImm32Effect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (andMImm32Effect p len 64 am imm t) t' = _ := by lift_value [andMImm32Effect]

@[cfg_eval] theorem_by andMImm32Effect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (andMImm32Effect p len 64 am imm t) t' = _ := by lift_value [andMImm32Effect]

@[cfg_eval] theorem_by andMImm32Effect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (andMImm32Effect p len 64 am imm t) t' = _ := by lift_value [andMImm32Effect]

@[cfg_eval ↓] theorem_by andMImm32Effect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t : X86.State σ) :
    (applyWrites t (andMImm32Effect p len 64 am imm t).writes).external = _ := by lift_value [andMImm32Effect]

@[cfg_eval ↓] theorem_by andMImm32Effect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (andMImm32Effect p len 64 am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [andMImm32Effect]
  · simp only [andMImm32Effect_components]; rfl

end X86Proofs.Lift
