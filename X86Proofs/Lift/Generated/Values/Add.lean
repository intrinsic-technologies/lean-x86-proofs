import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Add.Generated.AccImm32.Triple
import X86Proofs.Instructions.Add.Generated.AccImm8.Triple
import X86Proofs.Instructions.Add.Generated.Imm32.Triple
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Add.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Add.Generated.M8R8.Triple
import X86Proofs.Instructions.Add.Generated.MImm32.Triple
import X86Proofs.Instructions.Add.Generated.MImm8.Triple
import X86Proofs.Instructions.Add.Generated.MR.Triple
import X86Proofs.Instructions.Add.Generated.R8.Triple
import X86Proofs.Instructions.Add.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Add.Generated.R8M8.Triple
import X86Proofs.Instructions.Add.Generated.RM.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.MovLoad.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by addR16R16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (addR16R16Effect p len dst src t) t' = _ := by lift_value [addR16R16Effect]

@[cfg_eval] theorem_by addR16R16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addR16R16Effect p len dst src t) t' = _ := by lift_value [addR16R16Effect]

@[cfg_eval] theorem_by addR16R16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addR16R16Effect p len dst src t) t' = _ := by lift_value [addR16R16Effect]

@[cfg_eval] theorem_by addR16R16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addR16R16Effect p len dst src t) t' = _ := by lift_value [addR16R16Effect]

@[cfg_eval] theorem_by addR16R16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addR16R16Effect p len dst src t) t' = _ := by lift_value [addR16R16Effect]

@[cfg_eval] theorem_by addR16R16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addR16R16Effect p len dst src t) t' = _ := by lift_value [addR16R16Effect]

@[cfg_eval] theorem_by addR16R16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addR16R16Effect p len dst src t) t' = _ := by lift_value [addR16R16Effect]

@[cfg_eval] theorem addR16R16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (addR16R16Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [addR16R16Effect_components])

@[cfg_eval] theorem_by addR32R32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (addR32R32Effect p len dst src t) t' = _ := by lift_value [addR32R32Effect]

@[cfg_eval] theorem_by addR32R32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addR32R32Effect p len dst src t) t' = _ := by lift_value [addR32R32Effect]

@[cfg_eval] theorem_by addR32R32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addR32R32Effect p len dst src t) t' = _ := by lift_value [addR32R32Effect]

@[cfg_eval] theorem_by addR32R32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addR32R32Effect p len dst src t) t' = _ := by lift_value [addR32R32Effect]

@[cfg_eval] theorem_by addR32R32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addR32R32Effect p len dst src t) t' = _ := by lift_value [addR32R32Effect]

@[cfg_eval] theorem_by addR32R32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addR32R32Effect p len dst src t) t' = _ := by lift_value [addR32R32Effect]

@[cfg_eval] theorem_by addR32R32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addR32R32Effect p len dst src t) t' = _ := by lift_value [addR32R32Effect]

@[cfg_eval] theorem addR32R32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (addR32R32Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [addR32R32Effect_components])

@[cfg_eval] theorem_by addR64R64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (addR64R64Effect p dst src t) t' = _ := by lift_value [addR64R64Effect]

@[cfg_eval] theorem_by addR64R64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addR64R64Effect p dst src t) t' = _ := by lift_value [addR64R64Effect]

@[cfg_eval] theorem_by addR64R64Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addR64R64Effect p dst src t) t' = _ := by lift_value [addR64R64Effect]

@[cfg_eval] theorem_by addR64R64Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addR64R64Effect p dst src t) t' = _ := by lift_value [addR64R64Effect]

@[cfg_eval] theorem_by addR64R64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addR64R64Effect p dst src t) t' = _ := by lift_value [addR64R64Effect]

@[cfg_eval] theorem_by addR64R64Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addR64R64Effect p dst src t) t' = _ := by lift_value [addR64R64Effect]

@[cfg_eval] theorem_by addR64R64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addR64R64Effect p dst src t) t' = _ := by lift_value [addR64R64Effect]

@[cfg_eval] theorem addR64R64Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (addR64R64Effect p dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [addR64R64Effect_components])

@[cfg_eval] theorem_by addR8R8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (addR8R8Effect p len dst src t) t' = _ := by lift_value [addR8R8Effect]

@[cfg_eval] theorem_by addR8R8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addR8R8Effect p len dst src t) t' = _ := by lift_value [addR8R8Effect]

@[cfg_eval] theorem_by addR8R8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addR8R8Effect p len dst src t) t' = _ := by lift_value [addR8R8Effect]

@[cfg_eval] theorem_by addR8R8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addR8R8Effect p len dst src t) t' = _ := by lift_value [addR8R8Effect]

@[cfg_eval] theorem_by addR8R8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addR8R8Effect p len dst src t) t' = _ := by lift_value [addR8R8Effect]

@[cfg_eval] theorem_by addR8R8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addR8R8Effect p len dst src t) t' = _ := by lift_value [addR8R8Effect]

@[cfg_eval] theorem_by addR8R8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addR8R8Effect p len dst src t) t' = _ := by lift_value [addR8R8Effect]

@[cfg_eval] theorem addR8R8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (addR8R8Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [addR8R8Effect_components])

@[cfg_eval] theorem_by addR8R8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [addR8R8NoRexEffect]

@[cfg_eval] theorem_by addR8R8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [addR8R8NoRexEffect]

@[cfg_eval] theorem_by addR8R8NoRexEffect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [addR8R8NoRexEffect]

@[cfg_eval] theorem_by addR8R8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [addR8R8NoRexEffect]

@[cfg_eval] theorem_by addR8R8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [addR8R8NoRexEffect]

@[cfg_eval] theorem_by addR8R8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [addR8R8NoRexEffect]

@[cfg_eval] theorem_by addR8R8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (addR8R8NoRexEffect p len 0 src t) t' = _ := by lift_value [addR8R8NoRexEffect, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by addR8R8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (addR8R8NoRexEffect p len 1 src t) t' = _ := by lift_value [addR8R8NoRexEffect, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by addR8R8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (addR8R8NoRexEffect p len 2 src t) t' = _ := by lift_value [addR8R8NoRexEffect, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by addR8R8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (addR8R8NoRexEffect p len 3 src t) t' = _ := by lift_value [addR8R8NoRexEffect, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by addR8R8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (addR8R8NoRexEffect p len 4 src t) t' = _ := by lift_value [addR8R8NoRexEffect, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by addR8R8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (addR8R8NoRexEffect p len 5 src t) t' = _ := by lift_value [addR8R8NoRexEffect, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by addR8R8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (addR8R8NoRexEffect p len 6 src t) t' = _ := by lift_value [addR8R8NoRexEffect, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by addR8R8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (addR8R8NoRexEffect p len 7 src t) t' = _ := by lift_value [addR8R8NoRexEffect, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem addR8R8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (addR8R8NoRexEffect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [addR8R8NoRexEffect_components])

@[cfg_eval] theorem_by addR16Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (addR16Imm8Effect p len dst imm t) t' = _ := by lift_value [addR16Imm8Effect]

@[cfg_eval] theorem_by addR16Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addR16Imm8Effect p len dst imm t) t' = _ := by lift_value [addR16Imm8Effect]

@[cfg_eval] theorem_by addR16Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addR16Imm8Effect p len dst imm t) t' = _ := by lift_value [addR16Imm8Effect]

@[cfg_eval] theorem_by addR16Imm8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addR16Imm8Effect p len dst imm t) t' = _ := by lift_value [addR16Imm8Effect]

@[cfg_eval] theorem_by addR16Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addR16Imm8Effect p len dst imm t) t' = _ := by lift_value [addR16Imm8Effect]

@[cfg_eval] theorem_by addR16Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addR16Imm8Effect p len dst imm t) t' = _ := by lift_value [addR16Imm8Effect]

@[cfg_eval] theorem_by addR16Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addR16Imm8Effect p len dst imm t) t' = _ := by lift_value [addR16Imm8Effect]

@[cfg_eval] theorem addR16Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (addR16Imm8Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [addR16Imm8Effect_components])

@[cfg_eval] theorem_by addR32Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (addR32Imm8Effect p len dst imm t) t' = _ := by lift_value [addR32Imm8Effect]

@[cfg_eval] theorem_by addR32Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addR32Imm8Effect p len dst imm t) t' = _ := by lift_value [addR32Imm8Effect]

@[cfg_eval] theorem_by addR32Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addR32Imm8Effect p len dst imm t) t' = _ := by lift_value [addR32Imm8Effect]

@[cfg_eval] theorem_by addR32Imm8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addR32Imm8Effect p len dst imm t) t' = _ := by lift_value [addR32Imm8Effect]

@[cfg_eval] theorem_by addR32Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addR32Imm8Effect p len dst imm t) t' = _ := by lift_value [addR32Imm8Effect]

@[cfg_eval] theorem_by addR32Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addR32Imm8Effect p len dst imm t) t' = _ := by lift_value [addR32Imm8Effect]

@[cfg_eval] theorem_by addR32Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addR32Imm8Effect p len dst imm t) t' = _ := by lift_value [addR32Imm8Effect]

@[cfg_eval] theorem addR32Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (addR32Imm8Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [addR32Imm8Effect_components])

@[cfg_eval] theorem_by addR64Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (addR64Imm8Effect p dst imm t) t' = _ := by lift_value [addR64Imm8Effect]

@[cfg_eval] theorem_by addR64Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addR64Imm8Effect p dst imm t) t' = _ := by lift_value [addR64Imm8Effect]

@[cfg_eval] theorem_by addR64Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addR64Imm8Effect p dst imm t) t' = _ := by lift_value [addR64Imm8Effect]

@[cfg_eval] theorem_by addR64Imm8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addR64Imm8Effect p dst imm t) t' = _ := by lift_value [addR64Imm8Effect]

@[cfg_eval] theorem_by addR64Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addR64Imm8Effect p dst imm t) t' = _ := by lift_value [addR64Imm8Effect]

@[cfg_eval] theorem_by addR64Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addR64Imm8Effect p dst imm t) t' = _ := by lift_value [addR64Imm8Effect]

@[cfg_eval] theorem_by addR64Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addR64Imm8Effect p dst imm t) t' = _ := by lift_value [addR64Imm8Effect]

@[cfg_eval] theorem addR64Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (addR64Imm8Effect p dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [addR64Imm8Effect_components])

@[cfg_eval] theorem_by addR16Imm16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (addR16Imm16Effect p len dst imm t) t' = _ := by lift_value [addR16Imm16Effect]

@[cfg_eval] theorem_by addR16Imm16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addR16Imm16Effect p len dst imm t) t' = _ := by lift_value [addR16Imm16Effect]

@[cfg_eval] theorem_by addR16Imm16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addR16Imm16Effect p len dst imm t) t' = _ := by lift_value [addR16Imm16Effect]

@[cfg_eval] theorem_by addR16Imm16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addR16Imm16Effect p len dst imm t) t' = _ := by lift_value [addR16Imm16Effect]

@[cfg_eval] theorem_by addR16Imm16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addR16Imm16Effect p len dst imm t) t' = _ := by lift_value [addR16Imm16Effect]

@[cfg_eval] theorem_by addR16Imm16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addR16Imm16Effect p len dst imm t) t' = _ := by lift_value [addR16Imm16Effect]

@[cfg_eval] theorem_by addR16Imm16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addR16Imm16Effect p len dst imm t) t' = _ := by lift_value [addR16Imm16Effect]

@[cfg_eval] theorem addR16Imm16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (addR16Imm16Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [addR16Imm16Effect_components])

@[cfg_eval] theorem_by addR32Imm32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (addR32Imm32Effect p len dst imm t) t' = _ := by lift_value [addR32Imm32Effect]

@[cfg_eval] theorem_by addR32Imm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addR32Imm32Effect p len dst imm t) t' = _ := by lift_value [addR32Imm32Effect]

@[cfg_eval] theorem_by addR32Imm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addR32Imm32Effect p len dst imm t) t' = _ := by lift_value [addR32Imm32Effect]

@[cfg_eval] theorem_by addR32Imm32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addR32Imm32Effect p len dst imm t) t' = _ := by lift_value [addR32Imm32Effect]

@[cfg_eval] theorem_by addR32Imm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addR32Imm32Effect p len dst imm t) t' = _ := by lift_value [addR32Imm32Effect]

@[cfg_eval] theorem_by addR32Imm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addR32Imm32Effect p len dst imm t) t' = _ := by lift_value [addR32Imm32Effect]

@[cfg_eval] theorem_by addR32Imm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addR32Imm32Effect p len dst imm t) t' = _ := by lift_value [addR32Imm32Effect]

@[cfg_eval] theorem addR32Imm32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (addR32Imm32Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [addR32Imm32Effect_components])

@[cfg_eval] theorem_by addR64Imm32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (addR64Imm32Effect p dst imm t) t' = _ := by lift_value [addR64Imm32Effect]

@[cfg_eval] theorem_by addR64Imm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addR64Imm32Effect p dst imm t) t' = _ := by lift_value [addR64Imm32Effect]

@[cfg_eval] theorem_by addR64Imm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addR64Imm32Effect p dst imm t) t' = _ := by lift_value [addR64Imm32Effect]

@[cfg_eval] theorem_by addR64Imm32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addR64Imm32Effect p dst imm t) t' = _ := by lift_value [addR64Imm32Effect]

@[cfg_eval] theorem_by addR64Imm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addR64Imm32Effect p dst imm t) t' = _ := by lift_value [addR64Imm32Effect]

@[cfg_eval] theorem_by addR64Imm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addR64Imm32Effect p dst imm t) t' = _ := by lift_value [addR64Imm32Effect]

@[cfg_eval] theorem_by addR64Imm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addR64Imm32Effect p dst imm t) t' = _ := by lift_value [addR64Imm32Effect]

@[cfg_eval] theorem addR64Imm32Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (addR64Imm32Effect p dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [addR64Imm32Effect_components])

@[cfg_eval] theorem_by addR8Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (addR8Imm8Effect p len dst imm t) t' = _ := by lift_value [addR8Imm8Effect]

@[cfg_eval] theorem_by addR8Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addR8Imm8Effect p len dst imm t) t' = _ := by lift_value [addR8Imm8Effect]

@[cfg_eval] theorem_by addR8Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addR8Imm8Effect p len dst imm t) t' = _ := by lift_value [addR8Imm8Effect]

@[cfg_eval] theorem_by addR8Imm8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addR8Imm8Effect p len dst imm t) t' = _ := by lift_value [addR8Imm8Effect]

@[cfg_eval] theorem_by addR8Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addR8Imm8Effect p len dst imm t) t' = _ := by lift_value [addR8Imm8Effect]

@[cfg_eval] theorem_by addR8Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addR8Imm8Effect p len dst imm t) t' = _ := by lift_value [addR8Imm8Effect]

@[cfg_eval] theorem_by addR8Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addR8Imm8Effect p len dst imm t) t' = _ := by lift_value [addR8Imm8Effect]

@[cfg_eval] theorem addR8Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (addR8Imm8Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [addR8Imm8Effect_components])

@[cfg_eval] theorem_by addR8Imm8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [addR8Imm8NoRexEffect]

@[cfg_eval] theorem_by addR8Imm8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [addR8Imm8NoRexEffect]

@[cfg_eval] theorem_by addR8Imm8NoRexEffect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [addR8Imm8NoRexEffect]

@[cfg_eval] theorem_by addR8Imm8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [addR8Imm8NoRexEffect]

@[cfg_eval] theorem_by addR8Imm8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [addR8Imm8NoRexEffect]

@[cfg_eval] theorem_by addR8Imm8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [addR8Imm8NoRexEffect]

@[cfg_eval] theorem_by addR8Imm8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (addR8Imm8NoRexEffect p len 0 imm t) t' = _ := by lift_value [addR8Imm8NoRexEffect, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by addR8Imm8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (addR8Imm8NoRexEffect p len 1 imm t) t' = _ := by lift_value [addR8Imm8NoRexEffect, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by addR8Imm8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (addR8Imm8NoRexEffect p len 2 imm t) t' = _ := by lift_value [addR8Imm8NoRexEffect, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by addR8Imm8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (addR8Imm8NoRexEffect p len 3 imm t) t' = _ := by lift_value [addR8Imm8NoRexEffect, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by addR8Imm8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (addR8Imm8NoRexEffect p len 4 imm t) t' = _ := by lift_value [addR8Imm8NoRexEffect, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by addR8Imm8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (addR8Imm8NoRexEffect p len 5 imm t) t' = _ := by lift_value [addR8Imm8NoRexEffect, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by addR8Imm8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (addR8Imm8NoRexEffect p len 6 imm t) t' = _ := by lift_value [addR8Imm8NoRexEffect, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by addR8Imm8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (addR8Imm8NoRexEffect p len 7 imm t) t' = _ := by lift_value [addR8Imm8NoRexEffect, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem addR8Imm8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (addR8Imm8NoRexEffect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [addR8Imm8NoRexEffect_components])

@[cfg_eval] theorem_by addAlImm8Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (addAlImm8Effect p imm t) t' = _ := by lift_value [addAlImm8Effect]

@[cfg_eval] theorem_by addAlImm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addAlImm8Effect p imm t) t' = _ := by lift_value [addAlImm8Effect]

@[cfg_eval] theorem_by addAlImm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addAlImm8Effect p imm t) t' = _ := by lift_value [addAlImm8Effect]

@[cfg_eval] theorem_by addAlImm8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addAlImm8Effect p imm t) t' = _ := by lift_value [addAlImm8Effect]

@[cfg_eval] theorem_by addAlImm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addAlImm8Effect p imm t) t' = _ := by lift_value [addAlImm8Effect]

@[cfg_eval] theorem_by addAlImm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addAlImm8Effect p imm t) t' = _ := by lift_value [addAlImm8Effect]

@[cfg_eval] theorem_by addAlImm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addAlImm8Effect p imm t) t' = _ := by lift_value [addAlImm8Effect]

@[cfg_eval] theorem addAlImm8Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (addAlImm8Effect p imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [addAlImm8Effect_components])

@[cfg_eval] theorem_by addAxImm16Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (addAxImm16Effect p imm t) t' = _ := by lift_value [addAxImm16Effect]

@[cfg_eval] theorem_by addAxImm16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addAxImm16Effect p imm t) t' = _ := by lift_value [addAxImm16Effect]

@[cfg_eval] theorem_by addAxImm16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addAxImm16Effect p imm t) t' = _ := by lift_value [addAxImm16Effect]

@[cfg_eval] theorem_by addAxImm16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addAxImm16Effect p imm t) t' = _ := by lift_value [addAxImm16Effect]

@[cfg_eval] theorem_by addAxImm16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addAxImm16Effect p imm t) t' = _ := by lift_value [addAxImm16Effect]

@[cfg_eval] theorem_by addAxImm16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addAxImm16Effect p imm t) t' = _ := by lift_value [addAxImm16Effect]

@[cfg_eval] theorem_by addAxImm16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addAxImm16Effect p imm t) t' = _ := by lift_value [addAxImm16Effect]

@[cfg_eval] theorem addAxImm16Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 16) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (addAxImm16Effect p imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [addAxImm16Effect_components])

@[cfg_eval] theorem_by addEaxImm32Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (addEaxImm32Effect p imm t) t' = _ := by lift_value [addEaxImm32Effect]

@[cfg_eval] theorem_by addEaxImm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addEaxImm32Effect p imm t) t' = _ := by lift_value [addEaxImm32Effect]

@[cfg_eval] theorem_by addEaxImm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addEaxImm32Effect p imm t) t' = _ := by lift_value [addEaxImm32Effect]

@[cfg_eval] theorem_by addEaxImm32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addEaxImm32Effect p imm t) t' = _ := by lift_value [addEaxImm32Effect]

@[cfg_eval] theorem_by addEaxImm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addEaxImm32Effect p imm t) t' = _ := by lift_value [addEaxImm32Effect]

@[cfg_eval] theorem_by addEaxImm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addEaxImm32Effect p imm t) t' = _ := by lift_value [addEaxImm32Effect]

@[cfg_eval] theorem_by addEaxImm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addEaxImm32Effect p imm t) t' = _ := by lift_value [addEaxImm32Effect]

@[cfg_eval] theorem addEaxImm32Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (addEaxImm32Effect p imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [addEaxImm32Effect_components])

@[cfg_eval] theorem_by addRaxImm32Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (addRaxImm32Effect p imm t) t' = _ := by lift_value [addRaxImm32Effect]

@[cfg_eval] theorem_by addRaxImm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addRaxImm32Effect p imm t) t' = _ := by lift_value [addRaxImm32Effect]

@[cfg_eval] theorem_by addRaxImm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addRaxImm32Effect p imm t) t' = _ := by lift_value [addRaxImm32Effect]

@[cfg_eval] theorem_by addRaxImm32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addRaxImm32Effect p imm t) t' = _ := by lift_value [addRaxImm32Effect]

@[cfg_eval] theorem_by addRaxImm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addRaxImm32Effect p imm t) t' = _ := by lift_value [addRaxImm32Effect]

@[cfg_eval] theorem_by addRaxImm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addRaxImm32Effect p imm t) t' = _ := by lift_value [addRaxImm32Effect]

@[cfg_eval] theorem_by addRaxImm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addRaxImm32Effect p imm t) t' = _ := by lift_value [addRaxImm32Effect]

@[cfg_eval] theorem addRaxImm32Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (addRaxImm32Effect p imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [addRaxImm32Effect_components])

@[cfg_eval] theorem_by addR16M16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (addR16M16Effect p len dst am t) t' = _ := by lift_value [addR16M16Effect]

@[cfg_eval] theorem_by addR16M16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addR16M16Effect p len dst am t) t' = _ := by lift_value [addR16M16Effect]

@[cfg_eval] theorem_by addR16M16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addR16M16Effect p len dst am t) t' = _ := by lift_value [addR16M16Effect]

@[cfg_eval] theorem_by addR16M16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addR16M16Effect p len dst am t) t' = _ := by lift_value [addR16M16Effect]

@[cfg_eval] theorem_by addR16M16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addR16M16Effect p len dst am t) t' = _ := by lift_value [addR16M16Effect]

@[cfg_eval] theorem_by addR16M16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addR16M16Effect p len dst am t) t' = _ := by lift_value [addR16M16Effect]

@[cfg_eval] theorem_by addR16M16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addR16M16Effect p len dst am t) t' = _ := by lift_value [addR16M16Effect]

@[cfg_eval ↓] theorem addR16M16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 2) (addR16M16Effect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 2 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [addR16M16Effect_components])

@[cfg_eval] theorem_by addR32M32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (addR32M32Effect p len dst am t) t' = _ := by lift_value [addR32M32Effect]

@[cfg_eval] theorem_by addR32M32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addR32M32Effect p len dst am t) t' = _ := by lift_value [addR32M32Effect]

@[cfg_eval] theorem_by addR32M32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addR32M32Effect p len dst am t) t' = _ := by lift_value [addR32M32Effect]

@[cfg_eval] theorem_by addR32M32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addR32M32Effect p len dst am t) t' = _ := by lift_value [addR32M32Effect]

@[cfg_eval] theorem_by addR32M32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addR32M32Effect p len dst am t) t' = _ := by lift_value [addR32M32Effect]

@[cfg_eval] theorem_by addR32M32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addR32M32Effect p len dst am t) t' = _ := by lift_value [addR32M32Effect]

@[cfg_eval] theorem_by addR32M32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addR32M32Effect p len dst am t) t' = _ := by lift_value [addR32M32Effect]

@[cfg_eval ↓] theorem addR32M32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 4) (addR32M32Effect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 4 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [addR32M32Effect_components])

@[cfg_eval] theorem_by addR64M64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (addR64M64Effect p dst am t) t' = _ := by lift_value [addR64M64Effect, movLoadLen]

@[cfg_eval] theorem_by addR64M64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addR64M64Effect p dst am t) t' = _ := by lift_value [addR64M64Effect, movLoadLen]

@[cfg_eval] theorem_by addR64M64Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addR64M64Effect p dst am t) t' = _ := by lift_value [addR64M64Effect, movLoadLen]

@[cfg_eval] theorem_by addR64M64Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addR64M64Effect p dst am t) t' = _ := by lift_value [addR64M64Effect, movLoadLen]

@[cfg_eval] theorem_by addR64M64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addR64M64Effect p dst am t) t' = _ := by lift_value [addR64M64Effect, movLoadLen]

@[cfg_eval] theorem_by addR64M64Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addR64M64Effect p dst am t) t' = _ := by lift_value [addR64M64Effect, movLoadLen]

@[cfg_eval] theorem_by addR64M64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addR64M64Effect p dst am t) t' = _ := by lift_value [addR64M64Effect, movLoadLen]

@[cfg_eval ↓] theorem addR64M64Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 8) (addR64M64Effect p dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 8 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [addR64M64Effect_components])

@[cfg_eval] theorem_by addR8M8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (addR8M8Effect p len dst am t) t' = _ := by lift_value [addR8M8Effect]

@[cfg_eval] theorem_by addR8M8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addR8M8Effect p len dst am t) t' = _ := by lift_value [addR8M8Effect]

@[cfg_eval] theorem_by addR8M8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addR8M8Effect p len dst am t) t' = _ := by lift_value [addR8M8Effect]

@[cfg_eval] theorem_by addR8M8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addR8M8Effect p len dst am t) t' = _ := by lift_value [addR8M8Effect]

@[cfg_eval] theorem_by addR8M8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addR8M8Effect p len dst am t) t' = _ := by lift_value [addR8M8Effect]

@[cfg_eval] theorem_by addR8M8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addR8M8Effect p len dst am t) t' = _ := by lift_value [addR8M8Effect]

@[cfg_eval] theorem_by addR8M8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addR8M8Effect p len dst am t) t' = _ := by lift_value [addR8M8Effect]

@[cfg_eval ↓] theorem addR8M8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 1) (addR8M8Effect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 1 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [addR8M8Effect_components])

@[cfg_eval] theorem_by addR8M8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [addR8M8NoRexEffect]

@[cfg_eval] theorem_by addR8M8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [addR8M8NoRexEffect]

@[cfg_eval] theorem_by addR8M8NoRexEffect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [addR8M8NoRexEffect]

@[cfg_eval] theorem_by addR8M8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [addR8M8NoRexEffect]

@[cfg_eval] theorem_by addR8M8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [addR8M8NoRexEffect]

@[cfg_eval] theorem_by addR8M8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [addR8M8NoRexEffect]

@[cfg_eval] theorem_by addR8M8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (addR8M8NoRexEffect p len 0 am t) t' = _ := by lift_value [addR8M8NoRexEffect, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by addR8M8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (addR8M8NoRexEffect p len 1 am t) t' = _ := by lift_value [addR8M8NoRexEffect, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by addR8M8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (addR8M8NoRexEffect p len 2 am t) t' = _ := by lift_value [addR8M8NoRexEffect, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by addR8M8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (addR8M8NoRexEffect p len 3 am t) t' = _ := by lift_value [addR8M8NoRexEffect, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by addR8M8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (addR8M8NoRexEffect p len 4 am t) t' = _ := by lift_value [addR8M8NoRexEffect, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by addR8M8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (addR8M8NoRexEffect p len 5 am t) t' = _ := by lift_value [addR8M8NoRexEffect, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by addR8M8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (addR8M8NoRexEffect p len 6 am t) t' = _ := by lift_value [addR8M8NoRexEffect, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by addR8M8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (addR8M8NoRexEffect p len 7 am t) t' = _ := by lift_value [addR8M8NoRexEffect, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval ↓] theorem addR8M8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 1) (addR8M8NoRexEffect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 1 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [addR8M8NoRexEffect_components])

@[cfg_eval] theorem_by addMREffect16_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addMREffect p len 16 src am t) t' = _ := by lift_value [addMREffect]

@[cfg_eval] theorem_by addMREffect16_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addMREffect p len 16 src am t) t' = _ := by lift_value [addMREffect]

@[cfg_eval] theorem_by addMREffect16_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addMREffect p len 16 src am t) t' = _ := by lift_value [addMREffect]

@[cfg_eval] theorem_by addMREffect16_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addMREffect p len 16 src am t) t' = _ := by lift_value [addMREffect]

@[cfg_eval] theorem_by addMREffect16_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addMREffect p len 16 src am t) t' = _ := by lift_value [addMREffect]

@[cfg_eval] theorem_by addMREffect16_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addMREffect p len 16 src am t) t' = _ := by lift_value [addMREffect]

@[cfg_eval ↓] theorem_by addMREffect16_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (addMREffect p len 16 src am t).writes).external = _ := by lift_value [addMREffect]

@[cfg_eval ↓] theorem_by addMREffect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (addMREffect p len 16 src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [addMREffect]
  · simp only [addMREffect_components]; rfl

@[cfg_eval] theorem_by addMREffect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addMREffect p len 32 src am t) t' = _ := by lift_value [addMREffect]

@[cfg_eval] theorem_by addMREffect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addMREffect p len 32 src am t) t' = _ := by lift_value [addMREffect]

@[cfg_eval] theorem_by addMREffect32_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addMREffect p len 32 src am t) t' = _ := by lift_value [addMREffect]

@[cfg_eval] theorem_by addMREffect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addMREffect p len 32 src am t) t' = _ := by lift_value [addMREffect]

@[cfg_eval] theorem_by addMREffect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addMREffect p len 32 src am t) t' = _ := by lift_value [addMREffect]

@[cfg_eval] theorem_by addMREffect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addMREffect p len 32 src am t) t' = _ := by lift_value [addMREffect]

@[cfg_eval ↓] theorem_by addMREffect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (addMREffect p len 32 src am t).writes).external = _ := by lift_value [addMREffect]

@[cfg_eval ↓] theorem_by addMREffect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (addMREffect p len 32 src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [addMREffect]
  · simp only [addMREffect_components]; rfl

@[cfg_eval] theorem_by addMREffect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addMREffect p len 64 src am t) t' = _ := by lift_value [addMREffect]

@[cfg_eval] theorem_by addMREffect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addMREffect p len 64 src am t) t' = _ := by lift_value [addMREffect]

@[cfg_eval] theorem_by addMREffect64_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addMREffect p len 64 src am t) t' = _ := by lift_value [addMREffect]

@[cfg_eval] theorem_by addMREffect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addMREffect p len 64 src am t) t' = _ := by lift_value [addMREffect]

@[cfg_eval] theorem_by addMREffect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addMREffect p len 64 src am t) t' = _ := by lift_value [addMREffect]

@[cfg_eval] theorem_by addMREffect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addMREffect p len 64 src am t) t' = _ := by lift_value [addMREffect]

@[cfg_eval ↓] theorem_by addMREffect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (addMREffect p len 64 src am t).writes).external = _ := by lift_value [addMREffect]

@[cfg_eval ↓] theorem_by addMREffect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (addMREffect p len 64 src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [addMREffect]
  · simp only [addMREffect_components]; rfl

@[cfg_eval] theorem_by addMREffect8_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addMREffect p len 8 src am t) t' = _ := by lift_value [addMREffect]

@[cfg_eval] theorem_by addMREffect8_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addMREffect p len 8 src am t) t' = _ := by lift_value [addMREffect]

@[cfg_eval] theorem_by addMREffect8_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addMREffect p len 8 src am t) t' = _ := by lift_value [addMREffect]

@[cfg_eval] theorem_by addMREffect8_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addMREffect p len 8 src am t) t' = _ := by lift_value [addMREffect]

@[cfg_eval] theorem_by addMREffect8_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addMREffect p len 8 src am t) t' = _ := by lift_value [addMREffect]

@[cfg_eval] theorem_by addMREffect8_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addMREffect p len 8 src am t) t' = _ := by lift_value [addMREffect]

@[cfg_eval ↓] theorem_by addMREffect8_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (addMREffect p len 8 src am t).writes).external = _ := by lift_value [addMREffect]

@[cfg_eval ↓] theorem_by addMREffect8_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (addMREffect p len 8 src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [addMREffect]
  · simp only [addMREffect_components]; rfl

@[cfg_eval] theorem_by addM8R8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addM8R8NoRexEffect p len src am t) t' = _ := by lift_value [addM8R8NoRexEffect]

@[cfg_eval] theorem_by addM8R8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addM8R8NoRexEffect p len src am t) t' = _ := by lift_value [addM8R8NoRexEffect]

@[cfg_eval] theorem_by addM8R8NoRexEffect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addM8R8NoRexEffect p len src am t) t' = _ := by lift_value [addM8R8NoRexEffect]

@[cfg_eval] theorem_by addM8R8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addM8R8NoRexEffect p len src am t) t' = _ := by lift_value [addM8R8NoRexEffect]

@[cfg_eval] theorem_by addM8R8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addM8R8NoRexEffect p len src am t) t' = _ := by lift_value [addM8R8NoRexEffect]

@[cfg_eval] theorem_by addM8R8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addM8R8NoRexEffect p len src am t) t' = _ := by lift_value [addM8R8NoRexEffect]

@[cfg_eval ↓] theorem_by addM8R8NoRexEffect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (addM8R8NoRexEffect p len src am t).writes).external = _ := by lift_value [addM8R8NoRexEffect]

@[cfg_eval ↓] theorem_by addM8R8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (addM8R8NoRexEffect p len src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [addM8R8NoRexEffect]
  · simp only [addM8R8NoRexEffect_components]; rfl

@[cfg_eval] theorem_by addM8Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addM8Imm8Effect p len am imm t) t' = _ := by lift_value [addM8Imm8Effect]

@[cfg_eval] theorem_by addM8Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addM8Imm8Effect p len am imm t) t' = _ := by lift_value [addM8Imm8Effect]

@[cfg_eval] theorem_by addM8Imm8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addM8Imm8Effect p len am imm t) t' = _ := by lift_value [addM8Imm8Effect]

@[cfg_eval] theorem_by addM8Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addM8Imm8Effect p len am imm t) t' = _ := by lift_value [addM8Imm8Effect]

@[cfg_eval] theorem_by addM8Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addM8Imm8Effect p len am imm t) t' = _ := by lift_value [addM8Imm8Effect]

@[cfg_eval] theorem_by addM8Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addM8Imm8Effect p len am imm t) t' = _ := by lift_value [addM8Imm8Effect]

@[cfg_eval ↓] theorem_by addM8Imm8Effect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t : X86.State σ) :
    (applyWrites t (addM8Imm8Effect p len am imm t).writes).external = _ := by lift_value [addM8Imm8Effect]

@[cfg_eval ↓] theorem_by addM8Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (addM8Imm8Effect p len am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [addM8Imm8Effect]
  · simp only [addM8Imm8Effect_components]; rfl

@[cfg_eval] theorem_by addMImm8Effect16_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addMImm8Effect p len 16 am imm t) t' = _ := by lift_value [addMImm8Effect]

@[cfg_eval] theorem_by addMImm8Effect16_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addMImm8Effect p len 16 am imm t) t' = _ := by lift_value [addMImm8Effect]

@[cfg_eval] theorem_by addMImm8Effect16_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addMImm8Effect p len 16 am imm t) t' = _ := by lift_value [addMImm8Effect]

@[cfg_eval] theorem_by addMImm8Effect16_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addMImm8Effect p len 16 am imm t) t' = _ := by lift_value [addMImm8Effect]

@[cfg_eval] theorem_by addMImm8Effect16_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addMImm8Effect p len 16 am imm t) t' = _ := by lift_value [addMImm8Effect]

@[cfg_eval] theorem_by addMImm8Effect16_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addMImm8Effect p len 16 am imm t) t' = _ := by lift_value [addMImm8Effect]

@[cfg_eval ↓] theorem_by addMImm8Effect16_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t : X86.State σ) :
    (applyWrites t (addMImm8Effect p len 16 am imm t).writes).external = _ := by lift_value [addMImm8Effect]

@[cfg_eval ↓] theorem_by addMImm8Effect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (addMImm8Effect p len 16 am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [addMImm8Effect]
  · simp only [addMImm8Effect_components]; rfl

@[cfg_eval] theorem_by addMImm8Effect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addMImm8Effect p len 32 am imm t) t' = _ := by lift_value [addMImm8Effect]

@[cfg_eval] theorem_by addMImm8Effect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addMImm8Effect p len 32 am imm t) t' = _ := by lift_value [addMImm8Effect]

@[cfg_eval] theorem_by addMImm8Effect32_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addMImm8Effect p len 32 am imm t) t' = _ := by lift_value [addMImm8Effect]

@[cfg_eval] theorem_by addMImm8Effect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addMImm8Effect p len 32 am imm t) t' = _ := by lift_value [addMImm8Effect]

@[cfg_eval] theorem_by addMImm8Effect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addMImm8Effect p len 32 am imm t) t' = _ := by lift_value [addMImm8Effect]

@[cfg_eval] theorem_by addMImm8Effect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addMImm8Effect p len 32 am imm t) t' = _ := by lift_value [addMImm8Effect]

@[cfg_eval ↓] theorem_by addMImm8Effect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t : X86.State σ) :
    (applyWrites t (addMImm8Effect p len 32 am imm t).writes).external = _ := by lift_value [addMImm8Effect]

@[cfg_eval ↓] theorem_by addMImm8Effect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (addMImm8Effect p len 32 am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [addMImm8Effect]
  · simp only [addMImm8Effect_components]; rfl

@[cfg_eval] theorem_by addMImm8Effect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addMImm8Effect p len 64 am imm t) t' = _ := by lift_value [addMImm8Effect]

@[cfg_eval] theorem_by addMImm8Effect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addMImm8Effect p len 64 am imm t) t' = _ := by lift_value [addMImm8Effect]

@[cfg_eval] theorem_by addMImm8Effect64_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addMImm8Effect p len 64 am imm t) t' = _ := by lift_value [addMImm8Effect]

@[cfg_eval] theorem_by addMImm8Effect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addMImm8Effect p len 64 am imm t) t' = _ := by lift_value [addMImm8Effect]

@[cfg_eval] theorem_by addMImm8Effect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addMImm8Effect p len 64 am imm t) t' = _ := by lift_value [addMImm8Effect]

@[cfg_eval] theorem_by addMImm8Effect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addMImm8Effect p len 64 am imm t) t' = _ := by lift_value [addMImm8Effect]

@[cfg_eval ↓] theorem_by addMImm8Effect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t : X86.State σ) :
    (applyWrites t (addMImm8Effect p len 64 am imm t).writes).external = _ := by lift_value [addMImm8Effect]

@[cfg_eval ↓] theorem_by addMImm8Effect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (addMImm8Effect p len 64 am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [addMImm8Effect]
  · simp only [addMImm8Effect_components]; rfl

@[cfg_eval] theorem_by addM16Imm16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addM16Imm16Effect p len am imm t) t' = _ := by lift_value [addM16Imm16Effect]

@[cfg_eval] theorem_by addM16Imm16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addM16Imm16Effect p len am imm t) t' = _ := by lift_value [addM16Imm16Effect]

@[cfg_eval] theorem_by addM16Imm16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addM16Imm16Effect p len am imm t) t' = _ := by lift_value [addM16Imm16Effect]

@[cfg_eval] theorem_by addM16Imm16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addM16Imm16Effect p len am imm t) t' = _ := by lift_value [addM16Imm16Effect]

@[cfg_eval] theorem_by addM16Imm16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addM16Imm16Effect p len am imm t) t' = _ := by lift_value [addM16Imm16Effect]

@[cfg_eval] theorem_by addM16Imm16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addM16Imm16Effect p len am imm t) t' = _ := by lift_value [addM16Imm16Effect]

@[cfg_eval ↓] theorem_by addM16Imm16Effect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t : X86.State σ) :
    (applyWrites t (addM16Imm16Effect p len am imm t).writes).external = _ := by lift_value [addM16Imm16Effect]

@[cfg_eval ↓] theorem_by addM16Imm16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (addM16Imm16Effect p len am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [addM16Imm16Effect]
  · simp only [addM16Imm16Effect_components]; rfl

@[cfg_eval] theorem_by addMImm32Effect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addMImm32Effect p len 32 am imm t) t' = _ := by lift_value [addMImm32Effect]

@[cfg_eval] theorem_by addMImm32Effect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addMImm32Effect p len 32 am imm t) t' = _ := by lift_value [addMImm32Effect]

@[cfg_eval] theorem_by addMImm32Effect32_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addMImm32Effect p len 32 am imm t) t' = _ := by lift_value [addMImm32Effect]

@[cfg_eval] theorem_by addMImm32Effect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addMImm32Effect p len 32 am imm t) t' = _ := by lift_value [addMImm32Effect]

@[cfg_eval] theorem_by addMImm32Effect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addMImm32Effect p len 32 am imm t) t' = _ := by lift_value [addMImm32Effect]

@[cfg_eval] theorem_by addMImm32Effect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addMImm32Effect p len 32 am imm t) t' = _ := by lift_value [addMImm32Effect]

@[cfg_eval ↓] theorem_by addMImm32Effect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t : X86.State σ) :
    (applyWrites t (addMImm32Effect p len 32 am imm t).writes).external = _ := by lift_value [addMImm32Effect]

@[cfg_eval ↓] theorem_by addMImm32Effect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (addMImm32Effect p len 32 am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [addMImm32Effect]
  · simp only [addMImm32Effect_components]; rfl

@[cfg_eval] theorem_by addMImm32Effect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (addMImm32Effect p len 64 am imm t) t' = _ := by lift_value [addMImm32Effect]

@[cfg_eval] theorem_by addMImm32Effect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (addMImm32Effect p len 64 am imm t) t' = _ := by lift_value [addMImm32Effect]

@[cfg_eval] theorem_by addMImm32Effect64_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (addMImm32Effect p len 64 am imm t) t' = _ := by lift_value [addMImm32Effect]

@[cfg_eval] theorem_by addMImm32Effect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (addMImm32Effect p len 64 am imm t) t' = _ := by lift_value [addMImm32Effect]

@[cfg_eval] theorem_by addMImm32Effect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (addMImm32Effect p len 64 am imm t) t' = _ := by lift_value [addMImm32Effect]

@[cfg_eval] theorem_by addMImm32Effect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (addMImm32Effect p len 64 am imm t) t' = _ := by lift_value [addMImm32Effect]

@[cfg_eval ↓] theorem_by addMImm32Effect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t : X86.State σ) :
    (applyWrites t (addMImm32Effect p len 64 am imm t).writes).external = _ := by lift_value [addMImm32Effect]

@[cfg_eval ↓] theorem_by addMImm32Effect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (addMImm32Effect p len 64 am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [addMImm32Effect]
  · simp only [addMImm32Effect_components]; rfl

end X86Proofs.Lift
