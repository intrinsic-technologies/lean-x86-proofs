import X86Proofs.Lift.Eval
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Sub.Generated.AccImm32.Triple
import X86Proofs.Instructions.Sub.Generated.AccImm8.Triple
import X86Proofs.Instructions.Sub.Generated.Imm32.Triple
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple
import X86Proofs.Instructions.Sub.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Sub.Generated.M8R8.Triple
import X86Proofs.Instructions.Sub.Generated.MImm32.Triple
import X86Proofs.Instructions.Sub.Generated.MImm8.Triple
import X86Proofs.Instructions.Sub.Generated.MR.Triple
import X86Proofs.Instructions.Sub.Generated.R8.Triple
import X86Proofs.Instructions.Sub.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Sub.Generated.R8M8.Triple
import X86Proofs.Instructions.Sub.Generated.RM.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by subR16R16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (subR16R16Effect p len dst src t) t' = _ := by lift_value [subR16R16Effect]

@[cfg_eval] theorem_by subR16R16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subR16R16Effect p len dst src t) t' = _ := by lift_value [subR16R16Effect]

@[cfg_eval] theorem_by subR16R16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subR16R16Effect p len dst src t) t' = _ := by lift_value [subR16R16Effect]

@[cfg_eval] theorem_by subR16R16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subR16R16Effect p len dst src t) t' = _ := by lift_value [subR16R16Effect]

@[cfg_eval] theorem_by subR16R16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subR16R16Effect p len dst src t) t' = _ := by lift_value [subR16R16Effect]

@[cfg_eval] theorem_by subR16R16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subR16R16Effect p len dst src t) t' = _ := by lift_value [subR16R16Effect]

@[cfg_eval] theorem_by subR16R16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subR16R16Effect p len dst src t) t' = _ := by lift_value [subR16R16Effect]

@[cfg_eval] theorem subR16R16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (subR16R16Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [subR16R16Effect_components])

@[cfg_eval] theorem_by subR32R32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (subR32R32Effect p len dst src t) t' = _ := by lift_value [subR32R32Effect]

@[cfg_eval] theorem_by subR32R32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subR32R32Effect p len dst src t) t' = _ := by lift_value [subR32R32Effect]

@[cfg_eval] theorem_by subR32R32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subR32R32Effect p len dst src t) t' = _ := by lift_value [subR32R32Effect]

@[cfg_eval] theorem_by subR32R32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subR32R32Effect p len dst src t) t' = _ := by lift_value [subR32R32Effect]

@[cfg_eval] theorem_by subR32R32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subR32R32Effect p len dst src t) t' = _ := by lift_value [subR32R32Effect]

@[cfg_eval] theorem_by subR32R32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subR32R32Effect p len dst src t) t' = _ := by lift_value [subR32R32Effect]

@[cfg_eval] theorem_by subR32R32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subR32R32Effect p len dst src t) t' = _ := by lift_value [subR32R32Effect]

@[cfg_eval] theorem subR32R32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (subR32R32Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [subR32R32Effect_components])

@[cfg_eval] theorem_by subR64R64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (subR64R64Effect p dst src t) t' = _ := by lift_value [subR64R64Effect]

@[cfg_eval] theorem_by subR64R64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subR64R64Effect p dst src t) t' = _ := by lift_value [subR64R64Effect]

@[cfg_eval] theorem_by subR64R64Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subR64R64Effect p dst src t) t' = _ := by lift_value [subR64R64Effect]

@[cfg_eval] theorem_by subR64R64Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subR64R64Effect p dst src t) t' = _ := by lift_value [subR64R64Effect]

@[cfg_eval] theorem_by subR64R64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subR64R64Effect p dst src t) t' = _ := by lift_value [subR64R64Effect]

@[cfg_eval] theorem_by subR64R64Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subR64R64Effect p dst src t) t' = _ := by lift_value [subR64R64Effect]

@[cfg_eval] theorem_by subR64R64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subR64R64Effect p dst src t) t' = _ := by lift_value [subR64R64Effect]

@[cfg_eval] theorem subR64R64Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (subR64R64Effect p dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [subR64R64Effect_components])

@[cfg_eval] theorem_by subR8R8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (subR8R8Effect p len dst src t) t' = _ := by lift_value [subR8R8Effect]

@[cfg_eval] theorem_by subR8R8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subR8R8Effect p len dst src t) t' = _ := by lift_value [subR8R8Effect]

@[cfg_eval] theorem_by subR8R8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subR8R8Effect p len dst src t) t' = _ := by lift_value [subR8R8Effect]

@[cfg_eval] theorem_by subR8R8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subR8R8Effect p len dst src t) t' = _ := by lift_value [subR8R8Effect]

@[cfg_eval] theorem_by subR8R8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subR8R8Effect p len dst src t) t' = _ := by lift_value [subR8R8Effect]

@[cfg_eval] theorem_by subR8R8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subR8R8Effect p len dst src t) t' = _ := by lift_value [subR8R8Effect]

@[cfg_eval] theorem_by subR8R8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subR8R8Effect p len dst src t) t' = _ := by lift_value [subR8R8Effect]

@[cfg_eval] theorem subR8R8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (subR8R8Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [subR8R8Effect_components])

@[cfg_eval] theorem_by subR8R8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [subR8R8NoRexEffect]

@[cfg_eval] theorem_by subR8R8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [subR8R8NoRexEffect]

@[cfg_eval] theorem_by subR8R8NoRexEffect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [subR8R8NoRexEffect]

@[cfg_eval] theorem_by subR8R8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [subR8R8NoRexEffect]

@[cfg_eval] theorem_by subR8R8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [subR8R8NoRexEffect]

@[cfg_eval] theorem_by subR8R8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [subR8R8NoRexEffect]

@[cfg_eval] theorem_by subR8R8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (subR8R8NoRexEffect p len 0 src t) t' = _ := by lift_value [subR8R8NoRexEffect, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by subR8R8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (subR8R8NoRexEffect p len 1 src t) t' = _ := by lift_value [subR8R8NoRexEffect, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by subR8R8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (subR8R8NoRexEffect p len 2 src t) t' = _ := by lift_value [subR8R8NoRexEffect, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by subR8R8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (subR8R8NoRexEffect p len 3 src t) t' = _ := by lift_value [subR8R8NoRexEffect, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by subR8R8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (subR8R8NoRexEffect p len 4 src t) t' = _ := by lift_value [subR8R8NoRexEffect, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by subR8R8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (subR8R8NoRexEffect p len 5 src t) t' = _ := by lift_value [subR8R8NoRexEffect, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by subR8R8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (subR8R8NoRexEffect p len 6 src t) t' = _ := by lift_value [subR8R8NoRexEffect, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by subR8R8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (subR8R8NoRexEffect p len 7 src t) t' = _ := by lift_value [subR8R8NoRexEffect, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem subR8R8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (subR8R8NoRexEffect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [subR8R8NoRexEffect_components])

@[cfg_eval] theorem_by subR16Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (subR16Imm8Effect p len dst imm t) t' = _ := by lift_value [subR16Imm8Effect]

@[cfg_eval] theorem_by subR16Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subR16Imm8Effect p len dst imm t) t' = _ := by lift_value [subR16Imm8Effect]

@[cfg_eval] theorem_by subR16Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subR16Imm8Effect p len dst imm t) t' = _ := by lift_value [subR16Imm8Effect]

@[cfg_eval] theorem_by subR16Imm8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subR16Imm8Effect p len dst imm t) t' = _ := by lift_value [subR16Imm8Effect]

@[cfg_eval] theorem_by subR16Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subR16Imm8Effect p len dst imm t) t' = _ := by lift_value [subR16Imm8Effect]

@[cfg_eval] theorem_by subR16Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subR16Imm8Effect p len dst imm t) t' = _ := by lift_value [subR16Imm8Effect]

@[cfg_eval] theorem_by subR16Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subR16Imm8Effect p len dst imm t) t' = _ := by lift_value [subR16Imm8Effect]

@[cfg_eval] theorem subR16Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (subR16Imm8Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [subR16Imm8Effect_components])

@[cfg_eval] theorem_by subR32Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (subR32Imm8Effect p len dst imm t) t' = _ := by lift_value [subR32Imm8Effect]

@[cfg_eval] theorem_by subR32Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subR32Imm8Effect p len dst imm t) t' = _ := by lift_value [subR32Imm8Effect]

@[cfg_eval] theorem_by subR32Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subR32Imm8Effect p len dst imm t) t' = _ := by lift_value [subR32Imm8Effect]

@[cfg_eval] theorem_by subR32Imm8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subR32Imm8Effect p len dst imm t) t' = _ := by lift_value [subR32Imm8Effect]

@[cfg_eval] theorem_by subR32Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subR32Imm8Effect p len dst imm t) t' = _ := by lift_value [subR32Imm8Effect]

@[cfg_eval] theorem_by subR32Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subR32Imm8Effect p len dst imm t) t' = _ := by lift_value [subR32Imm8Effect]

@[cfg_eval] theorem_by subR32Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subR32Imm8Effect p len dst imm t) t' = _ := by lift_value [subR32Imm8Effect]

@[cfg_eval] theorem subR32Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (subR32Imm8Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [subR32Imm8Effect_components])

@[cfg_eval] theorem_by subR64Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (subR64Imm8Effect p dst imm t) t' = _ := by lift_value [subR64Imm8Effect]

@[cfg_eval] theorem_by subR64Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subR64Imm8Effect p dst imm t) t' = _ := by lift_value [subR64Imm8Effect]

@[cfg_eval] theorem_by subR64Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subR64Imm8Effect p dst imm t) t' = _ := by lift_value [subR64Imm8Effect]

@[cfg_eval] theorem_by subR64Imm8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subR64Imm8Effect p dst imm t) t' = _ := by lift_value [subR64Imm8Effect]

@[cfg_eval] theorem_by subR64Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subR64Imm8Effect p dst imm t) t' = _ := by lift_value [subR64Imm8Effect]

@[cfg_eval] theorem_by subR64Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subR64Imm8Effect p dst imm t) t' = _ := by lift_value [subR64Imm8Effect]

@[cfg_eval] theorem_by subR64Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subR64Imm8Effect p dst imm t) t' = _ := by lift_value [subR64Imm8Effect]

@[cfg_eval] theorem subR64Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (subR64Imm8Effect p dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [subR64Imm8Effect_components])

@[cfg_eval] theorem_by subR16Imm16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (subR16Imm16Effect p len dst imm t) t' = _ := by lift_value [subR16Imm16Effect]

@[cfg_eval] theorem_by subR16Imm16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subR16Imm16Effect p len dst imm t) t' = _ := by lift_value [subR16Imm16Effect]

@[cfg_eval] theorem_by subR16Imm16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subR16Imm16Effect p len dst imm t) t' = _ := by lift_value [subR16Imm16Effect]

@[cfg_eval] theorem_by subR16Imm16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subR16Imm16Effect p len dst imm t) t' = _ := by lift_value [subR16Imm16Effect]

@[cfg_eval] theorem_by subR16Imm16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subR16Imm16Effect p len dst imm t) t' = _ := by lift_value [subR16Imm16Effect]

@[cfg_eval] theorem_by subR16Imm16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subR16Imm16Effect p len dst imm t) t' = _ := by lift_value [subR16Imm16Effect]

@[cfg_eval] theorem_by subR16Imm16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subR16Imm16Effect p len dst imm t) t' = _ := by lift_value [subR16Imm16Effect]

@[cfg_eval] theorem subR16Imm16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (subR16Imm16Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [subR16Imm16Effect_components])

@[cfg_eval] theorem_by subR32Imm32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (subR32Imm32Effect p len dst imm t) t' = _ := by lift_value [subR32Imm32Effect]

@[cfg_eval] theorem_by subR32Imm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subR32Imm32Effect p len dst imm t) t' = _ := by lift_value [subR32Imm32Effect]

@[cfg_eval] theorem_by subR32Imm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subR32Imm32Effect p len dst imm t) t' = _ := by lift_value [subR32Imm32Effect]

@[cfg_eval] theorem_by subR32Imm32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subR32Imm32Effect p len dst imm t) t' = _ := by lift_value [subR32Imm32Effect]

@[cfg_eval] theorem_by subR32Imm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subR32Imm32Effect p len dst imm t) t' = _ := by lift_value [subR32Imm32Effect]

@[cfg_eval] theorem_by subR32Imm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subR32Imm32Effect p len dst imm t) t' = _ := by lift_value [subR32Imm32Effect]

@[cfg_eval] theorem_by subR32Imm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subR32Imm32Effect p len dst imm t) t' = _ := by lift_value [subR32Imm32Effect]

@[cfg_eval] theorem subR32Imm32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (subR32Imm32Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [subR32Imm32Effect_components])

@[cfg_eval] theorem_by subR64Imm32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (subR64Imm32Effect p dst imm t) t' = _ := by lift_value [subR64Imm32Effect]

@[cfg_eval] theorem_by subR64Imm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subR64Imm32Effect p dst imm t) t' = _ := by lift_value [subR64Imm32Effect]

@[cfg_eval] theorem_by subR64Imm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subR64Imm32Effect p dst imm t) t' = _ := by lift_value [subR64Imm32Effect]

@[cfg_eval] theorem_by subR64Imm32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subR64Imm32Effect p dst imm t) t' = _ := by lift_value [subR64Imm32Effect]

@[cfg_eval] theorem_by subR64Imm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subR64Imm32Effect p dst imm t) t' = _ := by lift_value [subR64Imm32Effect]

@[cfg_eval] theorem_by subR64Imm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subR64Imm32Effect p dst imm t) t' = _ := by lift_value [subR64Imm32Effect]

@[cfg_eval] theorem_by subR64Imm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subR64Imm32Effect p dst imm t) t' = _ := by lift_value [subR64Imm32Effect]

@[cfg_eval] theorem subR64Imm32Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (subR64Imm32Effect p dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [subR64Imm32Effect_components])

@[cfg_eval] theorem_by subR8Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (subR8Imm8Effect p len dst imm t) t' = _ := by lift_value [subR8Imm8Effect]

@[cfg_eval] theorem_by subR8Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subR8Imm8Effect p len dst imm t) t' = _ := by lift_value [subR8Imm8Effect]

@[cfg_eval] theorem_by subR8Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subR8Imm8Effect p len dst imm t) t' = _ := by lift_value [subR8Imm8Effect]

@[cfg_eval] theorem_by subR8Imm8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subR8Imm8Effect p len dst imm t) t' = _ := by lift_value [subR8Imm8Effect]

@[cfg_eval] theorem_by subR8Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subR8Imm8Effect p len dst imm t) t' = _ := by lift_value [subR8Imm8Effect]

@[cfg_eval] theorem_by subR8Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subR8Imm8Effect p len dst imm t) t' = _ := by lift_value [subR8Imm8Effect]

@[cfg_eval] theorem_by subR8Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subR8Imm8Effect p len dst imm t) t' = _ := by lift_value [subR8Imm8Effect]

@[cfg_eval] theorem subR8Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (subR8Imm8Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [subR8Imm8Effect_components])

@[cfg_eval] theorem_by subR8Imm8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [subR8Imm8NoRexEffect]

@[cfg_eval] theorem_by subR8Imm8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [subR8Imm8NoRexEffect]

@[cfg_eval] theorem_by subR8Imm8NoRexEffect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [subR8Imm8NoRexEffect]

@[cfg_eval] theorem_by subR8Imm8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [subR8Imm8NoRexEffect]

@[cfg_eval] theorem_by subR8Imm8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [subR8Imm8NoRexEffect]

@[cfg_eval] theorem_by subR8Imm8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [subR8Imm8NoRexEffect]

@[cfg_eval] theorem_by subR8Imm8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (subR8Imm8NoRexEffect p len 0 imm t) t' = _ := by lift_value [subR8Imm8NoRexEffect, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by subR8Imm8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (subR8Imm8NoRexEffect p len 1 imm t) t' = _ := by lift_value [subR8Imm8NoRexEffect, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by subR8Imm8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (subR8Imm8NoRexEffect p len 2 imm t) t' = _ := by lift_value [subR8Imm8NoRexEffect, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by subR8Imm8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (subR8Imm8NoRexEffect p len 3 imm t) t' = _ := by lift_value [subR8Imm8NoRexEffect, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by subR8Imm8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (subR8Imm8NoRexEffect p len 4 imm t) t' = _ := by lift_value [subR8Imm8NoRexEffect, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by subR8Imm8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (subR8Imm8NoRexEffect p len 5 imm t) t' = _ := by lift_value [subR8Imm8NoRexEffect, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by subR8Imm8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (subR8Imm8NoRexEffect p len 6 imm t) t' = _ := by lift_value [subR8Imm8NoRexEffect, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by subR8Imm8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (subR8Imm8NoRexEffect p len 7 imm t) t' = _ := by lift_value [subR8Imm8NoRexEffect, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem subR8Imm8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (subR8Imm8NoRexEffect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [subR8Imm8NoRexEffect_components])

@[cfg_eval] theorem_by subAlImm8Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (subAlImm8Effect p imm t) t' = _ := by lift_value [subAlImm8Effect]

@[cfg_eval] theorem_by subAlImm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subAlImm8Effect p imm t) t' = _ := by lift_value [subAlImm8Effect]

@[cfg_eval] theorem_by subAlImm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subAlImm8Effect p imm t) t' = _ := by lift_value [subAlImm8Effect]

@[cfg_eval] theorem_by subAlImm8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subAlImm8Effect p imm t) t' = _ := by lift_value [subAlImm8Effect]

@[cfg_eval] theorem_by subAlImm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subAlImm8Effect p imm t) t' = _ := by lift_value [subAlImm8Effect]

@[cfg_eval] theorem_by subAlImm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subAlImm8Effect p imm t) t' = _ := by lift_value [subAlImm8Effect]

@[cfg_eval] theorem_by subAlImm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subAlImm8Effect p imm t) t' = _ := by lift_value [subAlImm8Effect]

@[cfg_eval] theorem subAlImm8Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (subAlImm8Effect p imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [subAlImm8Effect_components])

@[cfg_eval] theorem_by subAxImm16Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (subAxImm16Effect p imm t) t' = _ := by lift_value [subAxImm16Effect]

@[cfg_eval] theorem_by subAxImm16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subAxImm16Effect p imm t) t' = _ := by lift_value [subAxImm16Effect]

@[cfg_eval] theorem_by subAxImm16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subAxImm16Effect p imm t) t' = _ := by lift_value [subAxImm16Effect]

@[cfg_eval] theorem_by subAxImm16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subAxImm16Effect p imm t) t' = _ := by lift_value [subAxImm16Effect]

@[cfg_eval] theorem_by subAxImm16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subAxImm16Effect p imm t) t' = _ := by lift_value [subAxImm16Effect]

@[cfg_eval] theorem_by subAxImm16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subAxImm16Effect p imm t) t' = _ := by lift_value [subAxImm16Effect]

@[cfg_eval] theorem_by subAxImm16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subAxImm16Effect p imm t) t' = _ := by lift_value [subAxImm16Effect]

@[cfg_eval] theorem subAxImm16Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 16) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (subAxImm16Effect p imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [subAxImm16Effect_components])

@[cfg_eval] theorem_by subEaxImm32Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (subEaxImm32Effect p imm t) t' = _ := by lift_value [subEaxImm32Effect]

@[cfg_eval] theorem_by subEaxImm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subEaxImm32Effect p imm t) t' = _ := by lift_value [subEaxImm32Effect]

@[cfg_eval] theorem_by subEaxImm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subEaxImm32Effect p imm t) t' = _ := by lift_value [subEaxImm32Effect]

@[cfg_eval] theorem_by subEaxImm32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subEaxImm32Effect p imm t) t' = _ := by lift_value [subEaxImm32Effect]

@[cfg_eval] theorem_by subEaxImm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subEaxImm32Effect p imm t) t' = _ := by lift_value [subEaxImm32Effect]

@[cfg_eval] theorem_by subEaxImm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subEaxImm32Effect p imm t) t' = _ := by lift_value [subEaxImm32Effect]

@[cfg_eval] theorem_by subEaxImm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subEaxImm32Effect p imm t) t' = _ := by lift_value [subEaxImm32Effect]

@[cfg_eval] theorem subEaxImm32Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (subEaxImm32Effect p imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [subEaxImm32Effect_components])

@[cfg_eval] theorem_by subRaxImm32Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (subRaxImm32Effect p imm t) t' = _ := by lift_value [subRaxImm32Effect]

@[cfg_eval] theorem_by subRaxImm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subRaxImm32Effect p imm t) t' = _ := by lift_value [subRaxImm32Effect]

@[cfg_eval] theorem_by subRaxImm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subRaxImm32Effect p imm t) t' = _ := by lift_value [subRaxImm32Effect]

@[cfg_eval] theorem_by subRaxImm32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subRaxImm32Effect p imm t) t' = _ := by lift_value [subRaxImm32Effect]

@[cfg_eval] theorem_by subRaxImm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subRaxImm32Effect p imm t) t' = _ := by lift_value [subRaxImm32Effect]

@[cfg_eval] theorem_by subRaxImm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subRaxImm32Effect p imm t) t' = _ := by lift_value [subRaxImm32Effect]

@[cfg_eval] theorem_by subRaxImm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subRaxImm32Effect p imm t) t' = _ := by lift_value [subRaxImm32Effect]

@[cfg_eval] theorem subRaxImm32Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (subRaxImm32Effect p imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [subRaxImm32Effect_components])

@[cfg_eval] theorem_by subR16M16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (subR16M16Effect p len dst am t) t' = _ := by lift_value [subR16M16Effect]

@[cfg_eval] theorem_by subR16M16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subR16M16Effect p len dst am t) t' = _ := by lift_value [subR16M16Effect]

@[cfg_eval] theorem_by subR16M16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subR16M16Effect p len dst am t) t' = _ := by lift_value [subR16M16Effect]

@[cfg_eval] theorem_by subR16M16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subR16M16Effect p len dst am t) t' = _ := by lift_value [subR16M16Effect]

@[cfg_eval] theorem_by subR16M16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subR16M16Effect p len dst am t) t' = _ := by lift_value [subR16M16Effect]

@[cfg_eval] theorem_by subR16M16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subR16M16Effect p len dst am t) t' = _ := by lift_value [subR16M16Effect]

@[cfg_eval] theorem_by subR16M16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subR16M16Effect p len dst am t) t' = _ := by lift_value [subR16M16Effect]

@[cfg_eval ↓] theorem subR16M16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 2) (subR16M16Effect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 2 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [subR16M16Effect_components])

@[cfg_eval] theorem_by subR32M32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (subR32M32Effect p len dst am t) t' = _ := by lift_value [subR32M32Effect]

@[cfg_eval] theorem_by subR32M32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subR32M32Effect p len dst am t) t' = _ := by lift_value [subR32M32Effect]

@[cfg_eval] theorem_by subR32M32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subR32M32Effect p len dst am t) t' = _ := by lift_value [subR32M32Effect]

@[cfg_eval] theorem_by subR32M32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subR32M32Effect p len dst am t) t' = _ := by lift_value [subR32M32Effect]

@[cfg_eval] theorem_by subR32M32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subR32M32Effect p len dst am t) t' = _ := by lift_value [subR32M32Effect]

@[cfg_eval] theorem_by subR32M32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subR32M32Effect p len dst am t) t' = _ := by lift_value [subR32M32Effect]

@[cfg_eval] theorem_by subR32M32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subR32M32Effect p len dst am t) t' = _ := by lift_value [subR32M32Effect]

@[cfg_eval ↓] theorem subR32M32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 4) (subR32M32Effect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 4 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [subR32M32Effect_components])

@[cfg_eval] theorem_by subR64M64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (subR64M64Effect p dst am t) t' = _ := by lift_value [subR64M64Effect, movLoadLen]

@[cfg_eval] theorem_by subR64M64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subR64M64Effect p dst am t) t' = _ := by lift_value [subR64M64Effect, movLoadLen]

@[cfg_eval] theorem_by subR64M64Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subR64M64Effect p dst am t) t' = _ := by lift_value [subR64M64Effect, movLoadLen]

@[cfg_eval] theorem_by subR64M64Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subR64M64Effect p dst am t) t' = _ := by lift_value [subR64M64Effect, movLoadLen]

@[cfg_eval] theorem_by subR64M64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subR64M64Effect p dst am t) t' = _ := by lift_value [subR64M64Effect, movLoadLen]

@[cfg_eval] theorem_by subR64M64Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subR64M64Effect p dst am t) t' = _ := by lift_value [subR64M64Effect, movLoadLen]

@[cfg_eval] theorem_by subR64M64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subR64M64Effect p dst am t) t' = _ := by lift_value [subR64M64Effect, movLoadLen]

@[cfg_eval ↓] theorem subR64M64Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 8) (subR64M64Effect p dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 8 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [subR64M64Effect_components])

@[cfg_eval] theorem_by subR8M8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (subR8M8Effect p len dst am t) t' = _ := by lift_value [subR8M8Effect]

@[cfg_eval] theorem_by subR8M8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subR8M8Effect p len dst am t) t' = _ := by lift_value [subR8M8Effect]

@[cfg_eval] theorem_by subR8M8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subR8M8Effect p len dst am t) t' = _ := by lift_value [subR8M8Effect]

@[cfg_eval] theorem_by subR8M8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subR8M8Effect p len dst am t) t' = _ := by lift_value [subR8M8Effect]

@[cfg_eval] theorem_by subR8M8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subR8M8Effect p len dst am t) t' = _ := by lift_value [subR8M8Effect]

@[cfg_eval] theorem_by subR8M8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subR8M8Effect p len dst am t) t' = _ := by lift_value [subR8M8Effect]

@[cfg_eval] theorem_by subR8M8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subR8M8Effect p len dst am t) t' = _ := by lift_value [subR8M8Effect]

@[cfg_eval ↓] theorem subR8M8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 1) (subR8M8Effect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 1 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [subR8M8Effect_components])

@[cfg_eval] theorem_by subR8M8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [subR8M8NoRexEffect]

@[cfg_eval] theorem_by subR8M8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [subR8M8NoRexEffect]

@[cfg_eval] theorem_by subR8M8NoRexEffect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [subR8M8NoRexEffect]

@[cfg_eval] theorem_by subR8M8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [subR8M8NoRexEffect]

@[cfg_eval] theorem_by subR8M8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [subR8M8NoRexEffect]

@[cfg_eval] theorem_by subR8M8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [subR8M8NoRexEffect]

@[cfg_eval] theorem_by subR8M8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (subR8M8NoRexEffect p len 0 am t) t' = _ := by lift_value [subR8M8NoRexEffect, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by subR8M8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (subR8M8NoRexEffect p len 1 am t) t' = _ := by lift_value [subR8M8NoRexEffect, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by subR8M8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (subR8M8NoRexEffect p len 2 am t) t' = _ := by lift_value [subR8M8NoRexEffect, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by subR8M8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (subR8M8NoRexEffect p len 3 am t) t' = _ := by lift_value [subR8M8NoRexEffect, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by subR8M8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (subR8M8NoRexEffect p len 4 am t) t' = _ := by lift_value [subR8M8NoRexEffect, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by subR8M8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (subR8M8NoRexEffect p len 5 am t) t' = _ := by lift_value [subR8M8NoRexEffect, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by subR8M8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (subR8M8NoRexEffect p len 6 am t) t' = _ := by lift_value [subR8M8NoRexEffect, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by subR8M8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (subR8M8NoRexEffect p len 7 am t) t' = _ := by lift_value [subR8M8NoRexEffect, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval ↓] theorem subR8M8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 1) (subR8M8NoRexEffect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 1 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [subR8M8NoRexEffect_components])

@[cfg_eval] theorem_by subMREffect16_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subMREffect p len 16 src am t) t' = _ := by lift_value [subMREffect]

@[cfg_eval] theorem_by subMREffect16_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subMREffect p len 16 src am t) t' = _ := by lift_value [subMREffect]

@[cfg_eval] theorem_by subMREffect16_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subMREffect p len 16 src am t) t' = _ := by lift_value [subMREffect]

@[cfg_eval] theorem_by subMREffect16_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subMREffect p len 16 src am t) t' = _ := by lift_value [subMREffect]

@[cfg_eval] theorem_by subMREffect16_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subMREffect p len 16 src am t) t' = _ := by lift_value [subMREffect]

@[cfg_eval] theorem_by subMREffect16_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subMREffect p len 16 src am t) t' = _ := by lift_value [subMREffect]

@[cfg_eval ↓] theorem_by subMREffect16_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (subMREffect p len 16 src am t).writes).external = _ := by lift_value [subMREffect]

@[cfg_eval ↓] theorem_by subMREffect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (subMREffect p len 16 src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [subMREffect]
  · simp only [subMREffect_components]; rfl

@[cfg_eval] theorem_by subMREffect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subMREffect p len 32 src am t) t' = _ := by lift_value [subMREffect]

@[cfg_eval] theorem_by subMREffect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subMREffect p len 32 src am t) t' = _ := by lift_value [subMREffect]

@[cfg_eval] theorem_by subMREffect32_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subMREffect p len 32 src am t) t' = _ := by lift_value [subMREffect]

@[cfg_eval] theorem_by subMREffect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subMREffect p len 32 src am t) t' = _ := by lift_value [subMREffect]

@[cfg_eval] theorem_by subMREffect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subMREffect p len 32 src am t) t' = _ := by lift_value [subMREffect]

@[cfg_eval] theorem_by subMREffect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subMREffect p len 32 src am t) t' = _ := by lift_value [subMREffect]

@[cfg_eval ↓] theorem_by subMREffect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (subMREffect p len 32 src am t).writes).external = _ := by lift_value [subMREffect]

@[cfg_eval ↓] theorem_by subMREffect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (subMREffect p len 32 src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [subMREffect]
  · simp only [subMREffect_components]; rfl

@[cfg_eval] theorem_by subMREffect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subMREffect p len 64 src am t) t' = _ := by lift_value [subMREffect]

@[cfg_eval] theorem_by subMREffect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subMREffect p len 64 src am t) t' = _ := by lift_value [subMREffect]

@[cfg_eval] theorem_by subMREffect64_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subMREffect p len 64 src am t) t' = _ := by lift_value [subMREffect]

@[cfg_eval] theorem_by subMREffect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subMREffect p len 64 src am t) t' = _ := by lift_value [subMREffect]

@[cfg_eval] theorem_by subMREffect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subMREffect p len 64 src am t) t' = _ := by lift_value [subMREffect]

@[cfg_eval] theorem_by subMREffect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subMREffect p len 64 src am t) t' = _ := by lift_value [subMREffect]

@[cfg_eval ↓] theorem_by subMREffect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (subMREffect p len 64 src am t).writes).external = _ := by lift_value [subMREffect]

@[cfg_eval ↓] theorem_by subMREffect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (subMREffect p len 64 src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [subMREffect]
  · simp only [subMREffect_components]; rfl

@[cfg_eval] theorem_by subMREffect8_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subMREffect p len 8 src am t) t' = _ := by lift_value [subMREffect]

@[cfg_eval] theorem_by subMREffect8_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subMREffect p len 8 src am t) t' = _ := by lift_value [subMREffect]

@[cfg_eval] theorem_by subMREffect8_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subMREffect p len 8 src am t) t' = _ := by lift_value [subMREffect]

@[cfg_eval] theorem_by subMREffect8_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subMREffect p len 8 src am t) t' = _ := by lift_value [subMREffect]

@[cfg_eval] theorem_by subMREffect8_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subMREffect p len 8 src am t) t' = _ := by lift_value [subMREffect]

@[cfg_eval] theorem_by subMREffect8_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subMREffect p len 8 src am t) t' = _ := by lift_value [subMREffect]

@[cfg_eval ↓] theorem_by subMREffect8_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (subMREffect p len 8 src am t).writes).external = _ := by lift_value [subMREffect]

@[cfg_eval ↓] theorem_by subMREffect8_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (subMREffect p len 8 src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [subMREffect]
  · simp only [subMREffect_components]; rfl

@[cfg_eval] theorem_by subM8R8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subM8R8NoRexEffect p len src am t) t' = _ := by lift_value [subM8R8NoRexEffect]

@[cfg_eval] theorem_by subM8R8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subM8R8NoRexEffect p len src am t) t' = _ := by lift_value [subM8R8NoRexEffect]

@[cfg_eval] theorem_by subM8R8NoRexEffect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subM8R8NoRexEffect p len src am t) t' = _ := by lift_value [subM8R8NoRexEffect]

@[cfg_eval] theorem_by subM8R8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subM8R8NoRexEffect p len src am t) t' = _ := by lift_value [subM8R8NoRexEffect]

@[cfg_eval] theorem_by subM8R8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subM8R8NoRexEffect p len src am t) t' = _ := by lift_value [subM8R8NoRexEffect]

@[cfg_eval] theorem_by subM8R8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subM8R8NoRexEffect p len src am t) t' = _ := by lift_value [subM8R8NoRexEffect]

@[cfg_eval ↓] theorem_by subM8R8NoRexEffect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (subM8R8NoRexEffect p len src am t).writes).external = _ := by lift_value [subM8R8NoRexEffect]

@[cfg_eval ↓] theorem_by subM8R8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (subM8R8NoRexEffect p len src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [subM8R8NoRexEffect]
  · simp only [subM8R8NoRexEffect_components]; rfl

@[cfg_eval] theorem_by subM8Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subM8Imm8Effect p len am imm t) t' = _ := by lift_value [subM8Imm8Effect]

@[cfg_eval] theorem_by subM8Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subM8Imm8Effect p len am imm t) t' = _ := by lift_value [subM8Imm8Effect]

@[cfg_eval] theorem_by subM8Imm8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subM8Imm8Effect p len am imm t) t' = _ := by lift_value [subM8Imm8Effect]

@[cfg_eval] theorem_by subM8Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subM8Imm8Effect p len am imm t) t' = _ := by lift_value [subM8Imm8Effect]

@[cfg_eval] theorem_by subM8Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subM8Imm8Effect p len am imm t) t' = _ := by lift_value [subM8Imm8Effect]

@[cfg_eval] theorem_by subM8Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subM8Imm8Effect p len am imm t) t' = _ := by lift_value [subM8Imm8Effect]

@[cfg_eval ↓] theorem_by subM8Imm8Effect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t : X86.State σ) :
    (applyWrites t (subM8Imm8Effect p len am imm t).writes).external = _ := by lift_value [subM8Imm8Effect]

@[cfg_eval ↓] theorem_by subM8Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (subM8Imm8Effect p len am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [subM8Imm8Effect]
  · simp only [subM8Imm8Effect_components]; rfl

@[cfg_eval] theorem_by subMImm8Effect16_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subMImm8Effect p len 16 am imm t) t' = _ := by lift_value [subMImm8Effect]

@[cfg_eval] theorem_by subMImm8Effect16_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subMImm8Effect p len 16 am imm t) t' = _ := by lift_value [subMImm8Effect]

@[cfg_eval] theorem_by subMImm8Effect16_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subMImm8Effect p len 16 am imm t) t' = _ := by lift_value [subMImm8Effect]

@[cfg_eval] theorem_by subMImm8Effect16_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subMImm8Effect p len 16 am imm t) t' = _ := by lift_value [subMImm8Effect]

@[cfg_eval] theorem_by subMImm8Effect16_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subMImm8Effect p len 16 am imm t) t' = _ := by lift_value [subMImm8Effect]

@[cfg_eval] theorem_by subMImm8Effect16_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subMImm8Effect p len 16 am imm t) t' = _ := by lift_value [subMImm8Effect]

@[cfg_eval ↓] theorem_by subMImm8Effect16_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t : X86.State σ) :
    (applyWrites t (subMImm8Effect p len 16 am imm t).writes).external = _ := by lift_value [subMImm8Effect]

@[cfg_eval ↓] theorem_by subMImm8Effect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (subMImm8Effect p len 16 am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [subMImm8Effect]
  · simp only [subMImm8Effect_components]; rfl

@[cfg_eval] theorem_by subMImm8Effect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subMImm8Effect p len 32 am imm t) t' = _ := by lift_value [subMImm8Effect]

@[cfg_eval] theorem_by subMImm8Effect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subMImm8Effect p len 32 am imm t) t' = _ := by lift_value [subMImm8Effect]

@[cfg_eval] theorem_by subMImm8Effect32_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subMImm8Effect p len 32 am imm t) t' = _ := by lift_value [subMImm8Effect]

@[cfg_eval] theorem_by subMImm8Effect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subMImm8Effect p len 32 am imm t) t' = _ := by lift_value [subMImm8Effect]

@[cfg_eval] theorem_by subMImm8Effect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subMImm8Effect p len 32 am imm t) t' = _ := by lift_value [subMImm8Effect]

@[cfg_eval] theorem_by subMImm8Effect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subMImm8Effect p len 32 am imm t) t' = _ := by lift_value [subMImm8Effect]

@[cfg_eval ↓] theorem_by subMImm8Effect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t : X86.State σ) :
    (applyWrites t (subMImm8Effect p len 32 am imm t).writes).external = _ := by lift_value [subMImm8Effect]

@[cfg_eval ↓] theorem_by subMImm8Effect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (subMImm8Effect p len 32 am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [subMImm8Effect]
  · simp only [subMImm8Effect_components]; rfl

@[cfg_eval] theorem_by subMImm8Effect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subMImm8Effect p len 64 am imm t) t' = _ := by lift_value [subMImm8Effect]

@[cfg_eval] theorem_by subMImm8Effect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subMImm8Effect p len 64 am imm t) t' = _ := by lift_value [subMImm8Effect]

@[cfg_eval] theorem_by subMImm8Effect64_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subMImm8Effect p len 64 am imm t) t' = _ := by lift_value [subMImm8Effect]

@[cfg_eval] theorem_by subMImm8Effect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subMImm8Effect p len 64 am imm t) t' = _ := by lift_value [subMImm8Effect]

@[cfg_eval] theorem_by subMImm8Effect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subMImm8Effect p len 64 am imm t) t' = _ := by lift_value [subMImm8Effect]

@[cfg_eval] theorem_by subMImm8Effect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subMImm8Effect p len 64 am imm t) t' = _ := by lift_value [subMImm8Effect]

@[cfg_eval ↓] theorem_by subMImm8Effect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t : X86.State σ) :
    (applyWrites t (subMImm8Effect p len 64 am imm t).writes).external = _ := by lift_value [subMImm8Effect]

@[cfg_eval ↓] theorem_by subMImm8Effect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (subMImm8Effect p len 64 am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [subMImm8Effect]
  · simp only [subMImm8Effect_components]; rfl

@[cfg_eval] theorem_by subM16Imm16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subM16Imm16Effect p len am imm t) t' = _ := by lift_value [subM16Imm16Effect]

@[cfg_eval] theorem_by subM16Imm16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subM16Imm16Effect p len am imm t) t' = _ := by lift_value [subM16Imm16Effect]

@[cfg_eval] theorem_by subM16Imm16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subM16Imm16Effect p len am imm t) t' = _ := by lift_value [subM16Imm16Effect]

@[cfg_eval] theorem_by subM16Imm16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subM16Imm16Effect p len am imm t) t' = _ := by lift_value [subM16Imm16Effect]

@[cfg_eval] theorem_by subM16Imm16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subM16Imm16Effect p len am imm t) t' = _ := by lift_value [subM16Imm16Effect]

@[cfg_eval] theorem_by subM16Imm16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subM16Imm16Effect p len am imm t) t' = _ := by lift_value [subM16Imm16Effect]

@[cfg_eval ↓] theorem_by subM16Imm16Effect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t : X86.State σ) :
    (applyWrites t (subM16Imm16Effect p len am imm t).writes).external = _ := by lift_value [subM16Imm16Effect]

@[cfg_eval ↓] theorem_by subM16Imm16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (subM16Imm16Effect p len am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [subM16Imm16Effect]
  · simp only [subM16Imm16Effect_components]; rfl

@[cfg_eval] theorem_by subMImm32Effect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subMImm32Effect p len 32 am imm t) t' = _ := by lift_value [subMImm32Effect]

@[cfg_eval] theorem_by subMImm32Effect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subMImm32Effect p len 32 am imm t) t' = _ := by lift_value [subMImm32Effect]

@[cfg_eval] theorem_by subMImm32Effect32_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subMImm32Effect p len 32 am imm t) t' = _ := by lift_value [subMImm32Effect]

@[cfg_eval] theorem_by subMImm32Effect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subMImm32Effect p len 32 am imm t) t' = _ := by lift_value [subMImm32Effect]

@[cfg_eval] theorem_by subMImm32Effect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subMImm32Effect p len 32 am imm t) t' = _ := by lift_value [subMImm32Effect]

@[cfg_eval] theorem_by subMImm32Effect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subMImm32Effect p len 32 am imm t) t' = _ := by lift_value [subMImm32Effect]

@[cfg_eval ↓] theorem_by subMImm32Effect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t : X86.State σ) :
    (applyWrites t (subMImm32Effect p len 32 am imm t).writes).external = _ := by lift_value [subMImm32Effect]

@[cfg_eval ↓] theorem_by subMImm32Effect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (subMImm32Effect p len 32 am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [subMImm32Effect]
  · simp only [subMImm32Effect_components]; rfl

@[cfg_eval] theorem_by subMImm32Effect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (subMImm32Effect p len 64 am imm t) t' = _ := by lift_value [subMImm32Effect]

@[cfg_eval] theorem_by subMImm32Effect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (subMImm32Effect p len 64 am imm t) t' = _ := by lift_value [subMImm32Effect]

@[cfg_eval] theorem_by subMImm32Effect64_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (subMImm32Effect p len 64 am imm t) t' = _ := by lift_value [subMImm32Effect]

@[cfg_eval] theorem_by subMImm32Effect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (subMImm32Effect p len 64 am imm t) t' = _ := by lift_value [subMImm32Effect]

@[cfg_eval] theorem_by subMImm32Effect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (subMImm32Effect p len 64 am imm t) t' = _ := by lift_value [subMImm32Effect]

@[cfg_eval] theorem_by subMImm32Effect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (subMImm32Effect p len 64 am imm t) t' = _ := by lift_value [subMImm32Effect]

@[cfg_eval ↓] theorem_by subMImm32Effect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t : X86.State σ) :
    (applyWrites t (subMImm32Effect p len 64 am imm t).writes).external = _ := by lift_value [subMImm32Effect]

@[cfg_eval ↓] theorem_by subMImm32Effect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (subMImm32Effect p len 64 am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [subMImm32Effect]
  · simp only [subMImm32Effect_components]; rfl

end X86Proofs.Lift
