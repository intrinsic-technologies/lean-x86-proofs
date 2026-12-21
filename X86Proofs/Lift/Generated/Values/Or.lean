import X86Proofs.Lift.Eval
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Or.Generated.AccImm32.Triple
import X86Proofs.Instructions.Or.Generated.AccImm8.Triple
import X86Proofs.Instructions.Or.Generated.Imm32.Triple
import X86Proofs.Instructions.Or.Generated.Imm8.Triple
import X86Proofs.Instructions.Or.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Or.Generated.M8R8.Triple
import X86Proofs.Instructions.Or.Generated.MImm32.Triple
import X86Proofs.Instructions.Or.Generated.MImm8.Triple
import X86Proofs.Instructions.Or.Generated.MR.Triple
import X86Proofs.Instructions.Or.Generated.R8.Triple
import X86Proofs.Instructions.Or.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Or.Generated.R8M8.Triple
import X86Proofs.Instructions.Or.Generated.RM.Triple
import X86Proofs.Instructions.Or.Generated.RR.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by orR16R16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (orR16R16Effect p len dst src t) t' = _ := by lift_value [orR16R16Effect]

@[cfg_eval] theorem_by orR16R16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orR16R16Effect p len dst src t) t' = _ := by lift_value [orR16R16Effect]

@[cfg_eval] theorem_by orR16R16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orR16R16Effect p len dst src t) t' = _ := by lift_value [orR16R16Effect]

@[cfg_eval] theorem_by orR16R16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orR16R16Effect p len dst src t) t' = _ := by lift_value [orR16R16Effect]

@[cfg_eval] theorem_by orR16R16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orR16R16Effect p len dst src t) t' = _ := by lift_value [orR16R16Effect]

@[cfg_eval] theorem_by orR16R16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orR16R16Effect p len dst src t) t' = _ := by lift_value [orR16R16Effect]

@[cfg_eval] theorem orR16R16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (orR16R16Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [orR16R16Effect_components])

@[cfg_eval] theorem_by orR32R32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (orR32R32Effect p len dst src t) t' = _ := by lift_value [orR32R32Effect]

@[cfg_eval] theorem_by orR32R32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orR32R32Effect p len dst src t) t' = _ := by lift_value [orR32R32Effect]

@[cfg_eval] theorem_by orR32R32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orR32R32Effect p len dst src t) t' = _ := by lift_value [orR32R32Effect]

@[cfg_eval] theorem_by orR32R32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orR32R32Effect p len dst src t) t' = _ := by lift_value [orR32R32Effect]

@[cfg_eval] theorem_by orR32R32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orR32R32Effect p len dst src t) t' = _ := by lift_value [orR32R32Effect]

@[cfg_eval] theorem_by orR32R32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orR32R32Effect p len dst src t) t' = _ := by lift_value [orR32R32Effect]

@[cfg_eval] theorem orR32R32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (orR32R32Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [orR32R32Effect_components])

@[cfg_eval] theorem_by orR64R64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (orR64R64Effect p dst src t) t' = _ := by lift_value [orR64R64Effect]

@[cfg_eval] theorem_by orR64R64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orR64R64Effect p dst src t) t' = _ := by lift_value [orR64R64Effect]

@[cfg_eval] theorem_by orR64R64Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orR64R64Effect p dst src t) t' = _ := by lift_value [orR64R64Effect]

@[cfg_eval] theorem_by orR64R64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orR64R64Effect p dst src t) t' = _ := by lift_value [orR64R64Effect]

@[cfg_eval] theorem_by orR64R64Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orR64R64Effect p dst src t) t' = _ := by lift_value [orR64R64Effect]

@[cfg_eval] theorem_by orR64R64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orR64R64Effect p dst src t) t' = _ := by lift_value [orR64R64Effect]

@[cfg_eval] theorem orR64R64Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (orR64R64Effect p dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [orR64R64Effect_components])

@[cfg_eval] theorem_by orR8R8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (orR8R8Effect p len dst src t) t' = _ := by lift_value [orR8R8Effect]

@[cfg_eval] theorem_by orR8R8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orR8R8Effect p len dst src t) t' = _ := by lift_value [orR8R8Effect]

@[cfg_eval] theorem_by orR8R8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orR8R8Effect p len dst src t) t' = _ := by lift_value [orR8R8Effect]

@[cfg_eval] theorem_by orR8R8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orR8R8Effect p len dst src t) t' = _ := by lift_value [orR8R8Effect]

@[cfg_eval] theorem_by orR8R8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orR8R8Effect p len dst src t) t' = _ := by lift_value [orR8R8Effect]

@[cfg_eval] theorem_by orR8R8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orR8R8Effect p len dst src t) t' = _ := by lift_value [orR8R8Effect]

@[cfg_eval] theorem orR8R8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (orR8R8Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [orR8R8Effect_components])

@[cfg_eval] theorem_by orR8R8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [orR8R8NoRexEffect]

@[cfg_eval] theorem_by orR8R8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [orR8R8NoRexEffect]

@[cfg_eval] theorem_by orR8R8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [orR8R8NoRexEffect]

@[cfg_eval] theorem_by orR8R8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [orR8R8NoRexEffect]

@[cfg_eval] theorem_by orR8R8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [orR8R8NoRexEffect]

@[cfg_eval] theorem_by orR8R8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (orR8R8NoRexEffect p len 0 src t) t' = _ := by lift_value [orR8R8NoRexEffect, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by orR8R8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (orR8R8NoRexEffect p len 1 src t) t' = _ := by lift_value [orR8R8NoRexEffect, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by orR8R8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (orR8R8NoRexEffect p len 2 src t) t' = _ := by lift_value [orR8R8NoRexEffect, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by orR8R8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (orR8R8NoRexEffect p len 3 src t) t' = _ := by lift_value [orR8R8NoRexEffect, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by orR8R8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (orR8R8NoRexEffect p len 4 src t) t' = _ := by lift_value [orR8R8NoRexEffect, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by orR8R8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (orR8R8NoRexEffect p len 5 src t) t' = _ := by lift_value [orR8R8NoRexEffect, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by orR8R8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (orR8R8NoRexEffect p len 6 src t) t' = _ := by lift_value [orR8R8NoRexEffect, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by orR8R8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (orR8R8NoRexEffect p len 7 src t) t' = _ := by lift_value [orR8R8NoRexEffect, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem orR8R8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (orR8R8NoRexEffect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [orR8R8NoRexEffect_components])

@[cfg_eval] theorem_by orR16Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (orR16Imm8Effect p len dst imm t) t' = _ := by lift_value [orR16Imm8Effect]

@[cfg_eval] theorem_by orR16Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orR16Imm8Effect p len dst imm t) t' = _ := by lift_value [orR16Imm8Effect]

@[cfg_eval] theorem_by orR16Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orR16Imm8Effect p len dst imm t) t' = _ := by lift_value [orR16Imm8Effect]

@[cfg_eval] theorem_by orR16Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orR16Imm8Effect p len dst imm t) t' = _ := by lift_value [orR16Imm8Effect]

@[cfg_eval] theorem_by orR16Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orR16Imm8Effect p len dst imm t) t' = _ := by lift_value [orR16Imm8Effect]

@[cfg_eval] theorem_by orR16Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orR16Imm8Effect p len dst imm t) t' = _ := by lift_value [orR16Imm8Effect]

@[cfg_eval] theorem orR16Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (orR16Imm8Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [orR16Imm8Effect_components])

@[cfg_eval] theorem_by orR32Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (orR32Imm8Effect p len dst imm t) t' = _ := by lift_value [orR32Imm8Effect]

@[cfg_eval] theorem_by orR32Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orR32Imm8Effect p len dst imm t) t' = _ := by lift_value [orR32Imm8Effect]

@[cfg_eval] theorem_by orR32Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orR32Imm8Effect p len dst imm t) t' = _ := by lift_value [orR32Imm8Effect]

@[cfg_eval] theorem_by orR32Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orR32Imm8Effect p len dst imm t) t' = _ := by lift_value [orR32Imm8Effect]

@[cfg_eval] theorem_by orR32Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orR32Imm8Effect p len dst imm t) t' = _ := by lift_value [orR32Imm8Effect]

@[cfg_eval] theorem_by orR32Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orR32Imm8Effect p len dst imm t) t' = _ := by lift_value [orR32Imm8Effect]

@[cfg_eval high] theorem_by orR32Imm8Effect_ones_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (orR32Imm8Effect p len dst 0xff t) t' = _ := by lift_value [orR32Imm8Effect, BitVec.signExtend_0xff, BitVec.or_allOnes]

@[cfg_eval high] theorem_by orR32Imm8Effect_ones_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orR32Imm8Effect p len dst 0xff t) t' = _ := by lift_value [orR32Imm8Effect, BitVec.signExtend_0xff, BitVec.or_allOnes]

@[cfg_eval high] theorem_by orR32Imm8Effect_ones_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orR32Imm8Effect p len dst 0xff t) t' = _ := by lift_value [orR32Imm8Effect, BitVec.signExtend_0xff, BitVec.or_allOnes]

@[cfg_eval high] theorem_by orR32Imm8Effect_ones_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orR32Imm8Effect p len dst 0xff t) t' = _ := by lift_value [orR32Imm8Effect, BitVec.signExtend_0xff, BitVec.or_allOnes]

@[cfg_eval high] theorem_by orR32Imm8Effect_ones_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orR32Imm8Effect p len dst 0xff t) t' = _ := by lift_value [orR32Imm8Effect, BitVec.signExtend_0xff, BitVec.or_allOnes]

@[cfg_eval high] theorem_by orR32Imm8Effect_ones_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orR32Imm8Effect p len dst 0xff t) t' = _ := by lift_value [orR32Imm8Effect, BitVec.signExtend_0xff, BitVec.or_allOnes]

@[cfg_eval] theorem orR32Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (orR32Imm8Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [orR32Imm8Effect_components])

@[cfg_eval] theorem_by orR64Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (orR64Imm8Effect p dst imm t) t' = _ := by lift_value [orR64Imm8Effect]

@[cfg_eval] theorem_by orR64Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orR64Imm8Effect p dst imm t) t' = _ := by lift_value [orR64Imm8Effect]

@[cfg_eval] theorem_by orR64Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orR64Imm8Effect p dst imm t) t' = _ := by lift_value [orR64Imm8Effect]

@[cfg_eval] theorem_by orR64Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orR64Imm8Effect p dst imm t) t' = _ := by lift_value [orR64Imm8Effect]

@[cfg_eval] theorem_by orR64Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orR64Imm8Effect p dst imm t) t' = _ := by lift_value [orR64Imm8Effect]

@[cfg_eval] theorem_by orR64Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orR64Imm8Effect p dst imm t) t' = _ := by lift_value [orR64Imm8Effect]

@[cfg_eval high] theorem_by orR64Imm8Effect_ones_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (orR64Imm8Effect p dst 0xff t) t' = _ := by lift_value [orR64Imm8Effect, BitVec.signExtend_0xff, BitVec.or_allOnes]

@[cfg_eval high] theorem_by orR64Imm8Effect_ones_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orR64Imm8Effect p dst 0xff t) t' = _ := by lift_value [orR64Imm8Effect, BitVec.signExtend_0xff, BitVec.or_allOnes]

@[cfg_eval high] theorem_by orR64Imm8Effect_ones_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orR64Imm8Effect p dst 0xff t) t' = _ := by lift_value [orR64Imm8Effect, BitVec.signExtend_0xff, BitVec.or_allOnes]

@[cfg_eval high] theorem_by orR64Imm8Effect_ones_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orR64Imm8Effect p dst 0xff t) t' = _ := by lift_value [orR64Imm8Effect, BitVec.signExtend_0xff, BitVec.or_allOnes]

@[cfg_eval high] theorem_by orR64Imm8Effect_ones_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orR64Imm8Effect p dst 0xff t) t' = _ := by lift_value [orR64Imm8Effect, BitVec.signExtend_0xff, BitVec.or_allOnes]

@[cfg_eval high] theorem_by orR64Imm8Effect_ones_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orR64Imm8Effect p dst 0xff t) t' = _ := by lift_value [orR64Imm8Effect, BitVec.signExtend_0xff, BitVec.or_allOnes]

@[cfg_eval] theorem orR64Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (orR64Imm8Effect p dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [orR64Imm8Effect_components])

@[cfg_eval] theorem_by orR16Imm16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (orR16Imm16Effect p len dst imm t) t' = _ := by lift_value [orR16Imm16Effect]

@[cfg_eval] theorem_by orR16Imm16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orR16Imm16Effect p len dst imm t) t' = _ := by lift_value [orR16Imm16Effect]

@[cfg_eval] theorem_by orR16Imm16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orR16Imm16Effect p len dst imm t) t' = _ := by lift_value [orR16Imm16Effect]

@[cfg_eval] theorem_by orR16Imm16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orR16Imm16Effect p len dst imm t) t' = _ := by lift_value [orR16Imm16Effect]

@[cfg_eval] theorem_by orR16Imm16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orR16Imm16Effect p len dst imm t) t' = _ := by lift_value [orR16Imm16Effect]

@[cfg_eval] theorem_by orR16Imm16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orR16Imm16Effect p len dst imm t) t' = _ := by lift_value [orR16Imm16Effect]

@[cfg_eval] theorem orR16Imm16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (orR16Imm16Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [orR16Imm16Effect_components])

@[cfg_eval] theorem_by orR32Imm32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (orR32Imm32Effect p len dst imm t) t' = _ := by lift_value [orR32Imm32Effect]

@[cfg_eval] theorem_by orR32Imm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orR32Imm32Effect p len dst imm t) t' = _ := by lift_value [orR32Imm32Effect]

@[cfg_eval] theorem_by orR32Imm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orR32Imm32Effect p len dst imm t) t' = _ := by lift_value [orR32Imm32Effect]

@[cfg_eval] theorem_by orR32Imm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orR32Imm32Effect p len dst imm t) t' = _ := by lift_value [orR32Imm32Effect]

@[cfg_eval] theorem_by orR32Imm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orR32Imm32Effect p len dst imm t) t' = _ := by lift_value [orR32Imm32Effect]

@[cfg_eval] theorem_by orR32Imm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orR32Imm32Effect p len dst imm t) t' = _ := by lift_value [orR32Imm32Effect]

@[cfg_eval high] theorem_by orR32Imm32Effect_ones_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (orR32Imm32Effect p len dst 0xffffffff t) t' = _ := by lift_value [orR32Imm32Effect, BitVec.signExtend_0xffffffff, BitVec.or_allOnes]

@[cfg_eval high] theorem_by orR32Imm32Effect_ones_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orR32Imm32Effect p len dst 0xffffffff t) t' = _ := by lift_value [orR32Imm32Effect, BitVec.signExtend_0xffffffff, BitVec.or_allOnes]

@[cfg_eval high] theorem_by orR32Imm32Effect_ones_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orR32Imm32Effect p len dst 0xffffffff t) t' = _ := by lift_value [orR32Imm32Effect, BitVec.signExtend_0xffffffff, BitVec.or_allOnes]

@[cfg_eval high] theorem_by orR32Imm32Effect_ones_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orR32Imm32Effect p len dst 0xffffffff t) t' = _ := by lift_value [orR32Imm32Effect, BitVec.signExtend_0xffffffff, BitVec.or_allOnes]

@[cfg_eval high] theorem_by orR32Imm32Effect_ones_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orR32Imm32Effect p len dst 0xffffffff t) t' = _ := by lift_value [orR32Imm32Effect, BitVec.signExtend_0xffffffff, BitVec.or_allOnes]

@[cfg_eval high] theorem_by orR32Imm32Effect_ones_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orR32Imm32Effect p len dst 0xffffffff t) t' = _ := by lift_value [orR32Imm32Effect, BitVec.signExtend_0xffffffff, BitVec.or_allOnes]

@[cfg_eval] theorem orR32Imm32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (orR32Imm32Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [orR32Imm32Effect_components])

@[cfg_eval] theorem_by orR64Imm32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (orR64Imm32Effect p dst imm t) t' = _ := by lift_value [orR64Imm32Effect]

@[cfg_eval] theorem_by orR64Imm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orR64Imm32Effect p dst imm t) t' = _ := by lift_value [orR64Imm32Effect]

@[cfg_eval] theorem_by orR64Imm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orR64Imm32Effect p dst imm t) t' = _ := by lift_value [orR64Imm32Effect]

@[cfg_eval] theorem_by orR64Imm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orR64Imm32Effect p dst imm t) t' = _ := by lift_value [orR64Imm32Effect]

@[cfg_eval] theorem_by orR64Imm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orR64Imm32Effect p dst imm t) t' = _ := by lift_value [orR64Imm32Effect]

@[cfg_eval] theorem_by orR64Imm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orR64Imm32Effect p dst imm t) t' = _ := by lift_value [orR64Imm32Effect]

@[cfg_eval high] theorem_by orR64Imm32Effect_ones_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (orR64Imm32Effect p dst 0xffffffff t) t' = _ := by lift_value [orR64Imm32Effect, BitVec.signExtend_0xffffffff, BitVec.or_allOnes]

@[cfg_eval high] theorem_by orR64Imm32Effect_ones_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orR64Imm32Effect p dst 0xffffffff t) t' = _ := by lift_value [orR64Imm32Effect, BitVec.signExtend_0xffffffff, BitVec.or_allOnes]

@[cfg_eval high] theorem_by orR64Imm32Effect_ones_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orR64Imm32Effect p dst 0xffffffff t) t' = _ := by lift_value [orR64Imm32Effect, BitVec.signExtend_0xffffffff, BitVec.or_allOnes]

@[cfg_eval high] theorem_by orR64Imm32Effect_ones_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orR64Imm32Effect p dst 0xffffffff t) t' = _ := by lift_value [orR64Imm32Effect, BitVec.signExtend_0xffffffff, BitVec.or_allOnes]

@[cfg_eval high] theorem_by orR64Imm32Effect_ones_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orR64Imm32Effect p dst 0xffffffff t) t' = _ := by lift_value [orR64Imm32Effect, BitVec.signExtend_0xffffffff, BitVec.or_allOnes]

@[cfg_eval high] theorem_by orR64Imm32Effect_ones_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orR64Imm32Effect p dst 0xffffffff t) t' = _ := by lift_value [orR64Imm32Effect, BitVec.signExtend_0xffffffff, BitVec.or_allOnes]

@[cfg_eval] theorem orR64Imm32Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (orR64Imm32Effect p dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [orR64Imm32Effect_components])

@[cfg_eval] theorem_by orR8Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (orR8Imm8Effect p len dst imm t) t' = _ := by lift_value [orR8Imm8Effect]

@[cfg_eval] theorem_by orR8Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orR8Imm8Effect p len dst imm t) t' = _ := by lift_value [orR8Imm8Effect]

@[cfg_eval] theorem_by orR8Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orR8Imm8Effect p len dst imm t) t' = _ := by lift_value [orR8Imm8Effect]

@[cfg_eval] theorem_by orR8Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orR8Imm8Effect p len dst imm t) t' = _ := by lift_value [orR8Imm8Effect]

@[cfg_eval] theorem_by orR8Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orR8Imm8Effect p len dst imm t) t' = _ := by lift_value [orR8Imm8Effect]

@[cfg_eval] theorem_by orR8Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orR8Imm8Effect p len dst imm t) t' = _ := by lift_value [orR8Imm8Effect]

@[cfg_eval] theorem orR8Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (orR8Imm8Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [orR8Imm8Effect_components])

@[cfg_eval] theorem_by orR8Imm8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [orR8Imm8NoRexEffect]

@[cfg_eval] theorem_by orR8Imm8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [orR8Imm8NoRexEffect]

@[cfg_eval] theorem_by orR8Imm8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [orR8Imm8NoRexEffect]

@[cfg_eval] theorem_by orR8Imm8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [orR8Imm8NoRexEffect]

@[cfg_eval] theorem_by orR8Imm8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [orR8Imm8NoRexEffect]

@[cfg_eval] theorem_by orR8Imm8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (orR8Imm8NoRexEffect p len 0 imm t) t' = _ := by lift_value [orR8Imm8NoRexEffect, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by orR8Imm8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (orR8Imm8NoRexEffect p len 1 imm t) t' = _ := by lift_value [orR8Imm8NoRexEffect, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by orR8Imm8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (orR8Imm8NoRexEffect p len 2 imm t) t' = _ := by lift_value [orR8Imm8NoRexEffect, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by orR8Imm8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (orR8Imm8NoRexEffect p len 3 imm t) t' = _ := by lift_value [orR8Imm8NoRexEffect, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by orR8Imm8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (orR8Imm8NoRexEffect p len 4 imm t) t' = _ := by lift_value [orR8Imm8NoRexEffect, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by orR8Imm8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (orR8Imm8NoRexEffect p len 5 imm t) t' = _ := by lift_value [orR8Imm8NoRexEffect, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by orR8Imm8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (orR8Imm8NoRexEffect p len 6 imm t) t' = _ := by lift_value [orR8Imm8NoRexEffect, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by orR8Imm8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (orR8Imm8NoRexEffect p len 7 imm t) t' = _ := by lift_value [orR8Imm8NoRexEffect, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem orR8Imm8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (orR8Imm8NoRexEffect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [orR8Imm8NoRexEffect_components])

@[cfg_eval] theorem_by orAlImm8Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (orAlImm8Effect p imm t) t' = _ := by lift_value [orAlImm8Effect]

@[cfg_eval] theorem_by orAlImm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orAlImm8Effect p imm t) t' = _ := by lift_value [orAlImm8Effect]

@[cfg_eval] theorem_by orAlImm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orAlImm8Effect p imm t) t' = _ := by lift_value [orAlImm8Effect]

@[cfg_eval] theorem_by orAlImm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orAlImm8Effect p imm t) t' = _ := by lift_value [orAlImm8Effect]

@[cfg_eval] theorem_by orAlImm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orAlImm8Effect p imm t) t' = _ := by lift_value [orAlImm8Effect]

@[cfg_eval] theorem_by orAlImm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orAlImm8Effect p imm t) t' = _ := by lift_value [orAlImm8Effect]

@[cfg_eval] theorem orAlImm8Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (orAlImm8Effect p imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [orAlImm8Effect_components])

@[cfg_eval] theorem_by orAxImm16Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (orAxImm16Effect p imm t) t' = _ := by lift_value [orAxImm16Effect]

@[cfg_eval] theorem_by orAxImm16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orAxImm16Effect p imm t) t' = _ := by lift_value [orAxImm16Effect]

@[cfg_eval] theorem_by orAxImm16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orAxImm16Effect p imm t) t' = _ := by lift_value [orAxImm16Effect]

@[cfg_eval] theorem_by orAxImm16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orAxImm16Effect p imm t) t' = _ := by lift_value [orAxImm16Effect]

@[cfg_eval] theorem_by orAxImm16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orAxImm16Effect p imm t) t' = _ := by lift_value [orAxImm16Effect]

@[cfg_eval] theorem_by orAxImm16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orAxImm16Effect p imm t) t' = _ := by lift_value [orAxImm16Effect]

@[cfg_eval] theorem orAxImm16Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 16) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (orAxImm16Effect p imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [orAxImm16Effect_components])

@[cfg_eval] theorem_by orEaxImm32Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (orEaxImm32Effect p imm t) t' = _ := by lift_value [orEaxImm32Effect]

@[cfg_eval] theorem_by orEaxImm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orEaxImm32Effect p imm t) t' = _ := by lift_value [orEaxImm32Effect]

@[cfg_eval] theorem_by orEaxImm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orEaxImm32Effect p imm t) t' = _ := by lift_value [orEaxImm32Effect]

@[cfg_eval] theorem_by orEaxImm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orEaxImm32Effect p imm t) t' = _ := by lift_value [orEaxImm32Effect]

@[cfg_eval] theorem_by orEaxImm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orEaxImm32Effect p imm t) t' = _ := by lift_value [orEaxImm32Effect]

@[cfg_eval] theorem_by orEaxImm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orEaxImm32Effect p imm t) t' = _ := by lift_value [orEaxImm32Effect]

@[cfg_eval high] theorem_by orEaxImm32Effect_ones_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (orEaxImm32Effect p 0xffffffff t) t' = _ := by lift_value [orEaxImm32Effect, BitVec.signExtend_0xffffffff, BitVec.or_allOnes]

@[cfg_eval high] theorem_by orEaxImm32Effect_ones_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orEaxImm32Effect p 0xffffffff t) t' = _ := by lift_value [orEaxImm32Effect, BitVec.signExtend_0xffffffff, BitVec.or_allOnes]

@[cfg_eval high] theorem_by orEaxImm32Effect_ones_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orEaxImm32Effect p 0xffffffff t) t' = _ := by lift_value [orEaxImm32Effect, BitVec.signExtend_0xffffffff, BitVec.or_allOnes]

@[cfg_eval high] theorem_by orEaxImm32Effect_ones_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orEaxImm32Effect p 0xffffffff t) t' = _ := by lift_value [orEaxImm32Effect, BitVec.signExtend_0xffffffff, BitVec.or_allOnes]

@[cfg_eval high] theorem_by orEaxImm32Effect_ones_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orEaxImm32Effect p 0xffffffff t) t' = _ := by lift_value [orEaxImm32Effect, BitVec.signExtend_0xffffffff, BitVec.or_allOnes]

@[cfg_eval high] theorem_by orEaxImm32Effect_ones_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orEaxImm32Effect p 0xffffffff t) t' = _ := by lift_value [orEaxImm32Effect, BitVec.signExtend_0xffffffff, BitVec.or_allOnes]

@[cfg_eval] theorem orEaxImm32Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (orEaxImm32Effect p imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [orEaxImm32Effect_components])

@[cfg_eval] theorem_by orRaxImm32Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (orRaxImm32Effect p imm t) t' = _ := by lift_value [orRaxImm32Effect]

@[cfg_eval] theorem_by orRaxImm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orRaxImm32Effect p imm t) t' = _ := by lift_value [orRaxImm32Effect]

@[cfg_eval] theorem_by orRaxImm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orRaxImm32Effect p imm t) t' = _ := by lift_value [orRaxImm32Effect]

@[cfg_eval] theorem_by orRaxImm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orRaxImm32Effect p imm t) t' = _ := by lift_value [orRaxImm32Effect]

@[cfg_eval] theorem_by orRaxImm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orRaxImm32Effect p imm t) t' = _ := by lift_value [orRaxImm32Effect]

@[cfg_eval] theorem_by orRaxImm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orRaxImm32Effect p imm t) t' = _ := by lift_value [orRaxImm32Effect]

@[cfg_eval high] theorem_by orRaxImm32Effect_ones_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (orRaxImm32Effect p 0xffffffff t) t' = _ := by lift_value [orRaxImm32Effect, BitVec.signExtend_0xffffffff, BitVec.or_allOnes]

@[cfg_eval high] theorem_by orRaxImm32Effect_ones_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orRaxImm32Effect p 0xffffffff t) t' = _ := by lift_value [orRaxImm32Effect, BitVec.signExtend_0xffffffff, BitVec.or_allOnes]

@[cfg_eval high] theorem_by orRaxImm32Effect_ones_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orRaxImm32Effect p 0xffffffff t) t' = _ := by lift_value [orRaxImm32Effect, BitVec.signExtend_0xffffffff, BitVec.or_allOnes]

@[cfg_eval high] theorem_by orRaxImm32Effect_ones_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orRaxImm32Effect p 0xffffffff t) t' = _ := by lift_value [orRaxImm32Effect, BitVec.signExtend_0xffffffff, BitVec.or_allOnes]

@[cfg_eval high] theorem_by orRaxImm32Effect_ones_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orRaxImm32Effect p 0xffffffff t) t' = _ := by lift_value [orRaxImm32Effect, BitVec.signExtend_0xffffffff, BitVec.or_allOnes]

@[cfg_eval high] theorem_by orRaxImm32Effect_ones_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orRaxImm32Effect p 0xffffffff t) t' = _ := by lift_value [orRaxImm32Effect, BitVec.signExtend_0xffffffff, BitVec.or_allOnes]

@[cfg_eval] theorem orRaxImm32Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (orRaxImm32Effect p imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [orRaxImm32Effect_components])

@[cfg_eval] theorem_by orR16M16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (orR16M16Effect p len dst am t) t' = _ := by lift_value [orR16M16Effect]

@[cfg_eval] theorem_by orR16M16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orR16M16Effect p len dst am t) t' = _ := by lift_value [orR16M16Effect]

@[cfg_eval] theorem_by orR16M16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orR16M16Effect p len dst am t) t' = _ := by lift_value [orR16M16Effect]

@[cfg_eval] theorem_by orR16M16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orR16M16Effect p len dst am t) t' = _ := by lift_value [orR16M16Effect]

@[cfg_eval] theorem_by orR16M16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orR16M16Effect p len dst am t) t' = _ := by lift_value [orR16M16Effect]

@[cfg_eval] theorem_by orR16M16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orR16M16Effect p len dst am t) t' = _ := by lift_value [orR16M16Effect]

@[cfg_eval ↓] theorem orR16M16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 2) (orR16M16Effect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 2 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [orR16M16Effect_components])

@[cfg_eval] theorem_by orR32M32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (orR32M32Effect p len dst am t) t' = _ := by lift_value [orR32M32Effect]

@[cfg_eval] theorem_by orR32M32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orR32M32Effect p len dst am t) t' = _ := by lift_value [orR32M32Effect]

@[cfg_eval] theorem_by orR32M32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orR32M32Effect p len dst am t) t' = _ := by lift_value [orR32M32Effect]

@[cfg_eval] theorem_by orR32M32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orR32M32Effect p len dst am t) t' = _ := by lift_value [orR32M32Effect]

@[cfg_eval] theorem_by orR32M32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orR32M32Effect p len dst am t) t' = _ := by lift_value [orR32M32Effect]

@[cfg_eval] theorem_by orR32M32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orR32M32Effect p len dst am t) t' = _ := by lift_value [orR32M32Effect]

@[cfg_eval ↓] theorem orR32M32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 4) (orR32M32Effect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 4 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [orR32M32Effect_components])

@[cfg_eval] theorem_by orR64M64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (orR64M64Effect p dst am t) t' = _ := by lift_value [orR64M64Effect, movLoadLen]

@[cfg_eval] theorem_by orR64M64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orR64M64Effect p dst am t) t' = _ := by lift_value [orR64M64Effect, movLoadLen]

@[cfg_eval] theorem_by orR64M64Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orR64M64Effect p dst am t) t' = _ := by lift_value [orR64M64Effect, movLoadLen]

@[cfg_eval] theorem_by orR64M64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orR64M64Effect p dst am t) t' = _ := by lift_value [orR64M64Effect, movLoadLen]

@[cfg_eval] theorem_by orR64M64Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orR64M64Effect p dst am t) t' = _ := by lift_value [orR64M64Effect, movLoadLen]

@[cfg_eval] theorem_by orR64M64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orR64M64Effect p dst am t) t' = _ := by lift_value [orR64M64Effect, movLoadLen]

@[cfg_eval ↓] theorem orR64M64Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 8) (orR64M64Effect p dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 8 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [orR64M64Effect_components])

@[cfg_eval] theorem_by orR8M8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (orR8M8Effect p len dst am t) t' = _ := by lift_value [orR8M8Effect]

@[cfg_eval] theorem_by orR8M8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orR8M8Effect p len dst am t) t' = _ := by lift_value [orR8M8Effect]

@[cfg_eval] theorem_by orR8M8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orR8M8Effect p len dst am t) t' = _ := by lift_value [orR8M8Effect]

@[cfg_eval] theorem_by orR8M8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orR8M8Effect p len dst am t) t' = _ := by lift_value [orR8M8Effect]

@[cfg_eval] theorem_by orR8M8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orR8M8Effect p len dst am t) t' = _ := by lift_value [orR8M8Effect]

@[cfg_eval] theorem_by orR8M8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orR8M8Effect p len dst am t) t' = _ := by lift_value [orR8M8Effect]

@[cfg_eval ↓] theorem orR8M8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 1) (orR8M8Effect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 1 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [orR8M8Effect_components])

@[cfg_eval] theorem_by orR8M8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [orR8M8NoRexEffect]

@[cfg_eval] theorem_by orR8M8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [orR8M8NoRexEffect]

@[cfg_eval] theorem_by orR8M8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [orR8M8NoRexEffect]

@[cfg_eval] theorem_by orR8M8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [orR8M8NoRexEffect]

@[cfg_eval] theorem_by orR8M8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [orR8M8NoRexEffect]

@[cfg_eval] theorem_by orR8M8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (orR8M8NoRexEffect p len 0 am t) t' = _ := by lift_value [orR8M8NoRexEffect, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by orR8M8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (orR8M8NoRexEffect p len 1 am t) t' = _ := by lift_value [orR8M8NoRexEffect, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by orR8M8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (orR8M8NoRexEffect p len 2 am t) t' = _ := by lift_value [orR8M8NoRexEffect, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by orR8M8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (orR8M8NoRexEffect p len 3 am t) t' = _ := by lift_value [orR8M8NoRexEffect, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by orR8M8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (orR8M8NoRexEffect p len 4 am t) t' = _ := by lift_value [orR8M8NoRexEffect, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by orR8M8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (orR8M8NoRexEffect p len 5 am t) t' = _ := by lift_value [orR8M8NoRexEffect, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by orR8M8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (orR8M8NoRexEffect p len 6 am t) t' = _ := by lift_value [orR8M8NoRexEffect, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by orR8M8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (orR8M8NoRexEffect p len 7 am t) t' = _ := by lift_value [orR8M8NoRexEffect, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval ↓] theorem orR8M8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 1) (orR8M8NoRexEffect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 1 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [orR8M8NoRexEffect_components])

@[cfg_eval] theorem_by orMREffect16_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orMREffect p len 16 src am t) t' = _ := by lift_value [orMREffect]

@[cfg_eval] theorem_by orMREffect16_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orMREffect p len 16 src am t) t' = _ := by lift_value [orMREffect]

@[cfg_eval] theorem_by orMREffect16_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orMREffect p len 16 src am t) t' = _ := by lift_value [orMREffect]

@[cfg_eval] theorem_by orMREffect16_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orMREffect p len 16 src am t) t' = _ := by lift_value [orMREffect]

@[cfg_eval] theorem_by orMREffect16_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orMREffect p len 16 src am t) t' = _ := by lift_value [orMREffect]

@[cfg_eval ↓] theorem_by orMREffect16_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (orMREffect p len 16 src am t).writes).external = _ := by lift_value [orMREffect]

@[cfg_eval ↓] theorem_by orMREffect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (orMREffect p len 16 src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [orMREffect]
  · simp only [orMREffect_components]; rfl

@[cfg_eval] theorem_by orMREffect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orMREffect p len 32 src am t) t' = _ := by lift_value [orMREffect]

@[cfg_eval] theorem_by orMREffect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orMREffect p len 32 src am t) t' = _ := by lift_value [orMREffect]

@[cfg_eval] theorem_by orMREffect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orMREffect p len 32 src am t) t' = _ := by lift_value [orMREffect]

@[cfg_eval] theorem_by orMREffect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orMREffect p len 32 src am t) t' = _ := by lift_value [orMREffect]

@[cfg_eval] theorem_by orMREffect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orMREffect p len 32 src am t) t' = _ := by lift_value [orMREffect]

@[cfg_eval ↓] theorem_by orMREffect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (orMREffect p len 32 src am t).writes).external = _ := by lift_value [orMREffect]

@[cfg_eval ↓] theorem_by orMREffect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (orMREffect p len 32 src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [orMREffect]
  · simp only [orMREffect_components]; rfl

@[cfg_eval] theorem_by orMREffect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orMREffect p len 64 src am t) t' = _ := by lift_value [orMREffect]

@[cfg_eval] theorem_by orMREffect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orMREffect p len 64 src am t) t' = _ := by lift_value [orMREffect]

@[cfg_eval] theorem_by orMREffect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orMREffect p len 64 src am t) t' = _ := by lift_value [orMREffect]

@[cfg_eval] theorem_by orMREffect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orMREffect p len 64 src am t) t' = _ := by lift_value [orMREffect]

@[cfg_eval] theorem_by orMREffect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orMREffect p len 64 src am t) t' = _ := by lift_value [orMREffect]

@[cfg_eval ↓] theorem_by orMREffect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (orMREffect p len 64 src am t).writes).external = _ := by lift_value [orMREffect]

@[cfg_eval ↓] theorem_by orMREffect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (orMREffect p len 64 src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [orMREffect]
  · simp only [orMREffect_components]; rfl

@[cfg_eval] theorem_by orMREffect8_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orMREffect p len 8 src am t) t' = _ := by lift_value [orMREffect]

@[cfg_eval] theorem_by orMREffect8_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orMREffect p len 8 src am t) t' = _ := by lift_value [orMREffect]

@[cfg_eval] theorem_by orMREffect8_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orMREffect p len 8 src am t) t' = _ := by lift_value [orMREffect]

@[cfg_eval] theorem_by orMREffect8_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orMREffect p len 8 src am t) t' = _ := by lift_value [orMREffect]

@[cfg_eval] theorem_by orMREffect8_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orMREffect p len 8 src am t) t' = _ := by lift_value [orMREffect]

@[cfg_eval ↓] theorem_by orMREffect8_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (orMREffect p len 8 src am t).writes).external = _ := by lift_value [orMREffect]

@[cfg_eval ↓] theorem_by orMREffect8_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (orMREffect p len 8 src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [orMREffect]
  · simp only [orMREffect_components]; rfl

@[cfg_eval] theorem_by orM8R8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orM8R8NoRexEffect p len src am t) t' = _ := by lift_value [orM8R8NoRexEffect]

@[cfg_eval] theorem_by orM8R8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orM8R8NoRexEffect p len src am t) t' = _ := by lift_value [orM8R8NoRexEffect]

@[cfg_eval] theorem_by orM8R8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orM8R8NoRexEffect p len src am t) t' = _ := by lift_value [orM8R8NoRexEffect]

@[cfg_eval] theorem_by orM8R8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orM8R8NoRexEffect p len src am t) t' = _ := by lift_value [orM8R8NoRexEffect]

@[cfg_eval] theorem_by orM8R8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orM8R8NoRexEffect p len src am t) t' = _ := by lift_value [orM8R8NoRexEffect]

@[cfg_eval ↓] theorem_by orM8R8NoRexEffect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (orM8R8NoRexEffect p len src am t).writes).external = _ := by lift_value [orM8R8NoRexEffect]

@[cfg_eval ↓] theorem_by orM8R8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (orM8R8NoRexEffect p len src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [orM8R8NoRexEffect]
  · simp only [orM8R8NoRexEffect_components]; rfl

@[cfg_eval] theorem_by orM8Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orM8Imm8Effect p len am imm t) t' = _ := by lift_value [orM8Imm8Effect]

@[cfg_eval] theorem_by orM8Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orM8Imm8Effect p len am imm t) t' = _ := by lift_value [orM8Imm8Effect]

@[cfg_eval] theorem_by orM8Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orM8Imm8Effect p len am imm t) t' = _ := by lift_value [orM8Imm8Effect]

@[cfg_eval] theorem_by orM8Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orM8Imm8Effect p len am imm t) t' = _ := by lift_value [orM8Imm8Effect]

@[cfg_eval] theorem_by orM8Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orM8Imm8Effect p len am imm t) t' = _ := by lift_value [orM8Imm8Effect]

@[cfg_eval ↓] theorem_by orM8Imm8Effect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t : X86.State σ) :
    (applyWrites t (orM8Imm8Effect p len am imm t).writes).external = _ := by lift_value [orM8Imm8Effect]

@[cfg_eval ↓] theorem_by orM8Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (orM8Imm8Effect p len am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [orM8Imm8Effect]
  · simp only [orM8Imm8Effect_components]; rfl

@[cfg_eval] theorem_by orMImm8Effect16_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orMImm8Effect p len 16 am imm t) t' = _ := by lift_value [orMImm8Effect]

@[cfg_eval] theorem_by orMImm8Effect16_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orMImm8Effect p len 16 am imm t) t' = _ := by lift_value [orMImm8Effect]

@[cfg_eval] theorem_by orMImm8Effect16_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orMImm8Effect p len 16 am imm t) t' = _ := by lift_value [orMImm8Effect]

@[cfg_eval] theorem_by orMImm8Effect16_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orMImm8Effect p len 16 am imm t) t' = _ := by lift_value [orMImm8Effect]

@[cfg_eval] theorem_by orMImm8Effect16_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orMImm8Effect p len 16 am imm t) t' = _ := by lift_value [orMImm8Effect]

@[cfg_eval ↓] theorem_by orMImm8Effect16_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t : X86.State σ) :
    (applyWrites t (orMImm8Effect p len 16 am imm t).writes).external = _ := by lift_value [orMImm8Effect]

@[cfg_eval ↓] theorem_by orMImm8Effect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (orMImm8Effect p len 16 am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [orMImm8Effect]
  · simp only [orMImm8Effect_components]; rfl

@[cfg_eval] theorem_by orMImm8Effect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orMImm8Effect p len 32 am imm t) t' = _ := by lift_value [orMImm8Effect]

@[cfg_eval] theorem_by orMImm8Effect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orMImm8Effect p len 32 am imm t) t' = _ := by lift_value [orMImm8Effect]

@[cfg_eval] theorem_by orMImm8Effect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orMImm8Effect p len 32 am imm t) t' = _ := by lift_value [orMImm8Effect]

@[cfg_eval] theorem_by orMImm8Effect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orMImm8Effect p len 32 am imm t) t' = _ := by lift_value [orMImm8Effect]

@[cfg_eval] theorem_by orMImm8Effect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orMImm8Effect p len 32 am imm t) t' = _ := by lift_value [orMImm8Effect]

@[cfg_eval ↓] theorem_by orMImm8Effect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t : X86.State σ) :
    (applyWrites t (orMImm8Effect p len 32 am imm t).writes).external = _ := by lift_value [orMImm8Effect]

@[cfg_eval ↓] theorem_by orMImm8Effect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (orMImm8Effect p len 32 am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [orMImm8Effect]
  · simp only [orMImm8Effect_components]; rfl

@[cfg_eval] theorem_by orMImm8Effect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orMImm8Effect p len 64 am imm t) t' = _ := by lift_value [orMImm8Effect]

@[cfg_eval] theorem_by orMImm8Effect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orMImm8Effect p len 64 am imm t) t' = _ := by lift_value [orMImm8Effect]

@[cfg_eval] theorem_by orMImm8Effect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orMImm8Effect p len 64 am imm t) t' = _ := by lift_value [orMImm8Effect]

@[cfg_eval] theorem_by orMImm8Effect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orMImm8Effect p len 64 am imm t) t' = _ := by lift_value [orMImm8Effect]

@[cfg_eval] theorem_by orMImm8Effect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orMImm8Effect p len 64 am imm t) t' = _ := by lift_value [orMImm8Effect]

@[cfg_eval ↓] theorem_by orMImm8Effect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t : X86.State σ) :
    (applyWrites t (orMImm8Effect p len 64 am imm t).writes).external = _ := by lift_value [orMImm8Effect]

@[cfg_eval ↓] theorem_by orMImm8Effect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (orMImm8Effect p len 64 am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [orMImm8Effect]
  · simp only [orMImm8Effect_components]; rfl

@[cfg_eval] theorem_by orM16Imm16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orM16Imm16Effect p len am imm t) t' = _ := by lift_value [orM16Imm16Effect]

@[cfg_eval] theorem_by orM16Imm16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orM16Imm16Effect p len am imm t) t' = _ := by lift_value [orM16Imm16Effect]

@[cfg_eval] theorem_by orM16Imm16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orM16Imm16Effect p len am imm t) t' = _ := by lift_value [orM16Imm16Effect]

@[cfg_eval] theorem_by orM16Imm16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orM16Imm16Effect p len am imm t) t' = _ := by lift_value [orM16Imm16Effect]

@[cfg_eval] theorem_by orM16Imm16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orM16Imm16Effect p len am imm t) t' = _ := by lift_value [orM16Imm16Effect]

@[cfg_eval ↓] theorem_by orM16Imm16Effect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t : X86.State σ) :
    (applyWrites t (orM16Imm16Effect p len am imm t).writes).external = _ := by lift_value [orM16Imm16Effect]

@[cfg_eval ↓] theorem_by orM16Imm16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (orM16Imm16Effect p len am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [orM16Imm16Effect]
  · simp only [orM16Imm16Effect_components]; rfl

@[cfg_eval] theorem_by orMImm32Effect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orMImm32Effect p len 32 am imm t) t' = _ := by lift_value [orMImm32Effect]

@[cfg_eval] theorem_by orMImm32Effect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orMImm32Effect p len 32 am imm t) t' = _ := by lift_value [orMImm32Effect]

@[cfg_eval] theorem_by orMImm32Effect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orMImm32Effect p len 32 am imm t) t' = _ := by lift_value [orMImm32Effect]

@[cfg_eval] theorem_by orMImm32Effect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orMImm32Effect p len 32 am imm t) t' = _ := by lift_value [orMImm32Effect]

@[cfg_eval] theorem_by orMImm32Effect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orMImm32Effect p len 32 am imm t) t' = _ := by lift_value [orMImm32Effect]

@[cfg_eval ↓] theorem_by orMImm32Effect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t : X86.State σ) :
    (applyWrites t (orMImm32Effect p len 32 am imm t).writes).external = _ := by lift_value [orMImm32Effect]

@[cfg_eval ↓] theorem_by orMImm32Effect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (orMImm32Effect p len 32 am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [orMImm32Effect]
  · simp only [orMImm32Effect_components]; rfl

@[cfg_eval] theorem_by orMImm32Effect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (orMImm32Effect p len 64 am imm t) t' = _ := by lift_value [orMImm32Effect]

@[cfg_eval] theorem_by orMImm32Effect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (orMImm32Effect p len 64 am imm t) t' = _ := by lift_value [orMImm32Effect]

@[cfg_eval] theorem_by orMImm32Effect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (orMImm32Effect p len 64 am imm t) t' = _ := by lift_value [orMImm32Effect]

@[cfg_eval] theorem_by orMImm32Effect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (orMImm32Effect p len 64 am imm t) t' = _ := by lift_value [orMImm32Effect]

@[cfg_eval] theorem_by orMImm32Effect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (orMImm32Effect p len 64 am imm t) t' = _ := by lift_value [orMImm32Effect]

@[cfg_eval ↓] theorem_by orMImm32Effect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t : X86.State σ) :
    (applyWrites t (orMImm32Effect p len 64 am imm t).writes).external = _ := by lift_value [orMImm32Effect]

@[cfg_eval ↓] theorem_by orMImm32Effect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (orMImm32Effect p len 64 am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [orMImm32Effect]
  · simp only [orMImm32Effect_components]; rfl

end X86Proofs.Lift
