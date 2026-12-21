import X86Proofs.Lift.Eval
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Xor.Generated.AccImm32.Triple
import X86Proofs.Instructions.Xor.Generated.AccImm8.Triple
import X86Proofs.Instructions.Xor.Generated.Imm32.Triple
import X86Proofs.Instructions.Xor.Generated.Imm8.Triple
import X86Proofs.Instructions.Xor.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Xor.Generated.M8R8.Triple
import X86Proofs.Instructions.Xor.Generated.MImm32.Triple
import X86Proofs.Instructions.Xor.Generated.MImm8.Triple
import X86Proofs.Instructions.Xor.Generated.MR.Triple
import X86Proofs.Instructions.Xor.Generated.R8.Triple
import X86Proofs.Instructions.Xor.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Xor.Generated.R8M8.Triple
import X86Proofs.Instructions.Xor.Generated.RM.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by xorR16R16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (xorR16R16Effect p len dst src t) t' = _ := by lift_value [xorR16R16Effect]

@[cfg_eval] theorem_by xorR16R16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorR16R16Effect p len dst src t) t' = _ := by lift_value [xorR16R16Effect]

@[cfg_eval] theorem_by xorR16R16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorR16R16Effect p len dst src t) t' = _ := by lift_value [xorR16R16Effect]

@[cfg_eval] theorem_by xorR16R16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorR16R16Effect p len dst src t) t' = _ := by lift_value [xorR16R16Effect]

@[cfg_eval] theorem_by xorR16R16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorR16R16Effect p len dst src t) t' = _ := by lift_value [xorR16R16Effect]

@[cfg_eval] theorem_by xorR16R16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorR16R16Effect p len dst src t) t' = _ := by lift_value [xorR16R16Effect]

@[cfg_eval] theorem xorR16R16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (xorR16R16Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [xorR16R16Effect_components])

@[cfg_eval] theorem_by xorR32R32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (xorR32R32Effect p len dst src t) t' = _ := by lift_value [xorR32R32Effect]

@[cfg_eval] theorem_by xorR32R32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorR32R32Effect p len dst src t) t' = _ := by lift_value [xorR32R32Effect]

@[cfg_eval] theorem_by xorR32R32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorR32R32Effect p len dst src t) t' = _ := by lift_value [xorR32R32Effect]

@[cfg_eval] theorem_by xorR32R32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorR32R32Effect p len dst src t) t' = _ := by lift_value [xorR32R32Effect]

@[cfg_eval] theorem_by xorR32R32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorR32R32Effect p len dst src t) t' = _ := by lift_value [xorR32R32Effect]

@[cfg_eval] theorem_by xorR32R32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorR32R32Effect p len dst src t) t' = _ := by lift_value [xorR32R32Effect]

@[cfg_eval high] theorem_by xorR32R32Effect_self_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (xorR32R32Effect p len dst dst t) t' = _ := by lift_value [xorR32R32Effect, BitVec.xor_self]

@[cfg_eval high] theorem_by xorR32R32Effect_self_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorR32R32Effect p len dst dst t) t' = _ := by lift_value [xorR32R32Effect, BitVec.xor_self]

@[cfg_eval high] theorem_by xorR32R32Effect_self_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorR32R32Effect p len dst dst t) t' = _ := by lift_value [xorR32R32Effect, BitVec.xor_self]

@[cfg_eval high] theorem_by xorR32R32Effect_self_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorR32R32Effect p len dst dst t) t' = _ := by lift_value [xorR32R32Effect, BitVec.xor_self]

@[cfg_eval high] theorem_by xorR32R32Effect_self_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorR32R32Effect p len dst dst t) t' = _ := by lift_value [xorR32R32Effect, BitVec.xor_self]

@[cfg_eval high] theorem_by xorR32R32Effect_self_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorR32R32Effect p len dst dst t) t' = _ := by lift_value [xorR32R32Effect, BitVec.xor_self]

@[cfg_eval] theorem xorR32R32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (xorR32R32Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [xorR32R32Effect_components])

@[cfg_eval] theorem_by xorR64R64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (xorR64R64Effect p dst src t) t' = _ := by lift_value [xorR64R64Effect]

@[cfg_eval] theorem_by xorR64R64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorR64R64Effect p dst src t) t' = _ := by lift_value [xorR64R64Effect]

@[cfg_eval] theorem_by xorR64R64Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorR64R64Effect p dst src t) t' = _ := by lift_value [xorR64R64Effect]

@[cfg_eval] theorem_by xorR64R64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorR64R64Effect p dst src t) t' = _ := by lift_value [xorR64R64Effect]

@[cfg_eval] theorem_by xorR64R64Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorR64R64Effect p dst src t) t' = _ := by lift_value [xorR64R64Effect]

@[cfg_eval] theorem_by xorR64R64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorR64R64Effect p dst src t) t' = _ := by lift_value [xorR64R64Effect]

@[cfg_eval high] theorem_by xorR64R64Effect_self_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (xorR64R64Effect p dst dst t) t' = _ := by lift_value [xorR64R64Effect, BitVec.xor_self]

@[cfg_eval high] theorem_by xorR64R64Effect_self_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorR64R64Effect p dst dst t) t' = _ := by lift_value [xorR64R64Effect, BitVec.xor_self]

@[cfg_eval high] theorem_by xorR64R64Effect_self_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorR64R64Effect p dst dst t) t' = _ := by lift_value [xorR64R64Effect, BitVec.xor_self]

@[cfg_eval high] theorem_by xorR64R64Effect_self_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorR64R64Effect p dst dst t) t' = _ := by lift_value [xorR64R64Effect, BitVec.xor_self]

@[cfg_eval high] theorem_by xorR64R64Effect_self_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorR64R64Effect p dst dst t) t' = _ := by lift_value [xorR64R64Effect, BitVec.xor_self]

@[cfg_eval high] theorem_by xorR64R64Effect_self_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorR64R64Effect p dst dst t) t' = _ := by lift_value [xorR64R64Effect, BitVec.xor_self]

@[cfg_eval] theorem xorR64R64Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (xorR64R64Effect p dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [xorR64R64Effect_components])

@[cfg_eval] theorem_by xorR8R8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (xorR8R8Effect p len dst src t) t' = _ := by lift_value [xorR8R8Effect]

@[cfg_eval] theorem_by xorR8R8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorR8R8Effect p len dst src t) t' = _ := by lift_value [xorR8R8Effect]

@[cfg_eval] theorem_by xorR8R8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorR8R8Effect p len dst src t) t' = _ := by lift_value [xorR8R8Effect]

@[cfg_eval] theorem_by xorR8R8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorR8R8Effect p len dst src t) t' = _ := by lift_value [xorR8R8Effect]

@[cfg_eval] theorem_by xorR8R8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorR8R8Effect p len dst src t) t' = _ := by lift_value [xorR8R8Effect]

@[cfg_eval] theorem_by xorR8R8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorR8R8Effect p len dst src t) t' = _ := by lift_value [xorR8R8Effect]

@[cfg_eval] theorem xorR8R8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (xorR8R8Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [xorR8R8Effect_components])

@[cfg_eval] theorem_by xorR8R8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [xorR8R8NoRexEffect]

@[cfg_eval] theorem_by xorR8R8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [xorR8R8NoRexEffect]

@[cfg_eval] theorem_by xorR8R8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [xorR8R8NoRexEffect]

@[cfg_eval] theorem_by xorR8R8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [xorR8R8NoRexEffect]

@[cfg_eval] theorem_by xorR8R8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [xorR8R8NoRexEffect]

@[cfg_eval] theorem_by xorR8R8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (xorR8R8NoRexEffect p len 0 src t) t' = _ := by lift_value [xorR8R8NoRexEffect, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by xorR8R8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (xorR8R8NoRexEffect p len 1 src t) t' = _ := by lift_value [xorR8R8NoRexEffect, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by xorR8R8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (xorR8R8NoRexEffect p len 2 src t) t' = _ := by lift_value [xorR8R8NoRexEffect, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by xorR8R8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (xorR8R8NoRexEffect p len 3 src t) t' = _ := by lift_value [xorR8R8NoRexEffect, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by xorR8R8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (xorR8R8NoRexEffect p len 4 src t) t' = _ := by lift_value [xorR8R8NoRexEffect, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by xorR8R8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (xorR8R8NoRexEffect p len 5 src t) t' = _ := by lift_value [xorR8R8NoRexEffect, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by xorR8R8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (xorR8R8NoRexEffect p len 6 src t) t' = _ := by lift_value [xorR8R8NoRexEffect, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by xorR8R8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (xorR8R8NoRexEffect p len 7 src t) t' = _ := by lift_value [xorR8R8NoRexEffect, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem xorR8R8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (xorR8R8NoRexEffect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [xorR8R8NoRexEffect_components])

@[cfg_eval] theorem_by xorR16Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (xorR16Imm8Effect p len dst imm t) t' = _ := by lift_value [xorR16Imm8Effect]

@[cfg_eval] theorem_by xorR16Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorR16Imm8Effect p len dst imm t) t' = _ := by lift_value [xorR16Imm8Effect]

@[cfg_eval] theorem_by xorR16Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorR16Imm8Effect p len dst imm t) t' = _ := by lift_value [xorR16Imm8Effect]

@[cfg_eval] theorem_by xorR16Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorR16Imm8Effect p len dst imm t) t' = _ := by lift_value [xorR16Imm8Effect]

@[cfg_eval] theorem_by xorR16Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorR16Imm8Effect p len dst imm t) t' = _ := by lift_value [xorR16Imm8Effect]

@[cfg_eval] theorem_by xorR16Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorR16Imm8Effect p len dst imm t) t' = _ := by lift_value [xorR16Imm8Effect]

@[cfg_eval] theorem xorR16Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (xorR16Imm8Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [xorR16Imm8Effect_components])

@[cfg_eval] theorem_by xorR32Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (xorR32Imm8Effect p len dst imm t) t' = _ := by lift_value [xorR32Imm8Effect]

@[cfg_eval] theorem_by xorR32Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorR32Imm8Effect p len dst imm t) t' = _ := by lift_value [xorR32Imm8Effect]

@[cfg_eval] theorem_by xorR32Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorR32Imm8Effect p len dst imm t) t' = _ := by lift_value [xorR32Imm8Effect]

@[cfg_eval] theorem_by xorR32Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorR32Imm8Effect p len dst imm t) t' = _ := by lift_value [xorR32Imm8Effect]

@[cfg_eval] theorem_by xorR32Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorR32Imm8Effect p len dst imm t) t' = _ := by lift_value [xorR32Imm8Effect]

@[cfg_eval] theorem_by xorR32Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorR32Imm8Effect p len dst imm t) t' = _ := by lift_value [xorR32Imm8Effect]

@[cfg_eval] theorem xorR32Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (xorR32Imm8Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [xorR32Imm8Effect_components])

@[cfg_eval] theorem_by xorR64Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (xorR64Imm8Effect p dst imm t) t' = _ := by lift_value [xorR64Imm8Effect]

@[cfg_eval] theorem_by xorR64Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorR64Imm8Effect p dst imm t) t' = _ := by lift_value [xorR64Imm8Effect]

@[cfg_eval] theorem_by xorR64Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorR64Imm8Effect p dst imm t) t' = _ := by lift_value [xorR64Imm8Effect]

@[cfg_eval] theorem_by xorR64Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorR64Imm8Effect p dst imm t) t' = _ := by lift_value [xorR64Imm8Effect]

@[cfg_eval] theorem_by xorR64Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorR64Imm8Effect p dst imm t) t' = _ := by lift_value [xorR64Imm8Effect]

@[cfg_eval] theorem_by xorR64Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorR64Imm8Effect p dst imm t) t' = _ := by lift_value [xorR64Imm8Effect]

@[cfg_eval] theorem xorR64Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (xorR64Imm8Effect p dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [xorR64Imm8Effect_components])

@[cfg_eval] theorem_by xorR16Imm16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (xorR16Imm16Effect p len dst imm t) t' = _ := by lift_value [xorR16Imm16Effect]

@[cfg_eval] theorem_by xorR16Imm16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorR16Imm16Effect p len dst imm t) t' = _ := by lift_value [xorR16Imm16Effect]

@[cfg_eval] theorem_by xorR16Imm16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorR16Imm16Effect p len dst imm t) t' = _ := by lift_value [xorR16Imm16Effect]

@[cfg_eval] theorem_by xorR16Imm16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorR16Imm16Effect p len dst imm t) t' = _ := by lift_value [xorR16Imm16Effect]

@[cfg_eval] theorem_by xorR16Imm16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorR16Imm16Effect p len dst imm t) t' = _ := by lift_value [xorR16Imm16Effect]

@[cfg_eval] theorem_by xorR16Imm16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorR16Imm16Effect p len dst imm t) t' = _ := by lift_value [xorR16Imm16Effect]

@[cfg_eval] theorem xorR16Imm16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (xorR16Imm16Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [xorR16Imm16Effect_components])

@[cfg_eval] theorem_by xorR32Imm32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (xorR32Imm32Effect p len dst imm t) t' = _ := by lift_value [xorR32Imm32Effect]

@[cfg_eval] theorem_by xorR32Imm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorR32Imm32Effect p len dst imm t) t' = _ := by lift_value [xorR32Imm32Effect]

@[cfg_eval] theorem_by xorR32Imm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorR32Imm32Effect p len dst imm t) t' = _ := by lift_value [xorR32Imm32Effect]

@[cfg_eval] theorem_by xorR32Imm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorR32Imm32Effect p len dst imm t) t' = _ := by lift_value [xorR32Imm32Effect]

@[cfg_eval] theorem_by xorR32Imm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorR32Imm32Effect p len dst imm t) t' = _ := by lift_value [xorR32Imm32Effect]

@[cfg_eval] theorem_by xorR32Imm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorR32Imm32Effect p len dst imm t) t' = _ := by lift_value [xorR32Imm32Effect]

@[cfg_eval] theorem xorR32Imm32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (xorR32Imm32Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [xorR32Imm32Effect_components])

@[cfg_eval] theorem_by xorR64Imm32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (xorR64Imm32Effect p dst imm t) t' = _ := by lift_value [xorR64Imm32Effect]

@[cfg_eval] theorem_by xorR64Imm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorR64Imm32Effect p dst imm t) t' = _ := by lift_value [xorR64Imm32Effect]

@[cfg_eval] theorem_by xorR64Imm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorR64Imm32Effect p dst imm t) t' = _ := by lift_value [xorR64Imm32Effect]

@[cfg_eval] theorem_by xorR64Imm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorR64Imm32Effect p dst imm t) t' = _ := by lift_value [xorR64Imm32Effect]

@[cfg_eval] theorem_by xorR64Imm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorR64Imm32Effect p dst imm t) t' = _ := by lift_value [xorR64Imm32Effect]

@[cfg_eval] theorem_by xorR64Imm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorR64Imm32Effect p dst imm t) t' = _ := by lift_value [xorR64Imm32Effect]

@[cfg_eval] theorem xorR64Imm32Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (xorR64Imm32Effect p dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [xorR64Imm32Effect_components])

@[cfg_eval] theorem_by xorR8Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (xorR8Imm8Effect p len dst imm t) t' = _ := by lift_value [xorR8Imm8Effect]

@[cfg_eval] theorem_by xorR8Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorR8Imm8Effect p len dst imm t) t' = _ := by lift_value [xorR8Imm8Effect]

@[cfg_eval] theorem_by xorR8Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorR8Imm8Effect p len dst imm t) t' = _ := by lift_value [xorR8Imm8Effect]

@[cfg_eval] theorem_by xorR8Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorR8Imm8Effect p len dst imm t) t' = _ := by lift_value [xorR8Imm8Effect]

@[cfg_eval] theorem_by xorR8Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorR8Imm8Effect p len dst imm t) t' = _ := by lift_value [xorR8Imm8Effect]

@[cfg_eval] theorem_by xorR8Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorR8Imm8Effect p len dst imm t) t' = _ := by lift_value [xorR8Imm8Effect]

@[cfg_eval] theorem xorR8Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (xorR8Imm8Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [xorR8Imm8Effect_components])

@[cfg_eval] theorem_by xorR8Imm8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [xorR8Imm8NoRexEffect]

@[cfg_eval] theorem_by xorR8Imm8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [xorR8Imm8NoRexEffect]

@[cfg_eval] theorem_by xorR8Imm8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [xorR8Imm8NoRexEffect]

@[cfg_eval] theorem_by xorR8Imm8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [xorR8Imm8NoRexEffect]

@[cfg_eval] theorem_by xorR8Imm8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [xorR8Imm8NoRexEffect]

@[cfg_eval] theorem_by xorR8Imm8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (xorR8Imm8NoRexEffect p len 0 imm t) t' = _ := by lift_value [xorR8Imm8NoRexEffect, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by xorR8Imm8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (xorR8Imm8NoRexEffect p len 1 imm t) t' = _ := by lift_value [xorR8Imm8NoRexEffect, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by xorR8Imm8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (xorR8Imm8NoRexEffect p len 2 imm t) t' = _ := by lift_value [xorR8Imm8NoRexEffect, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by xorR8Imm8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (xorR8Imm8NoRexEffect p len 3 imm t) t' = _ := by lift_value [xorR8Imm8NoRexEffect, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by xorR8Imm8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (xorR8Imm8NoRexEffect p len 4 imm t) t' = _ := by lift_value [xorR8Imm8NoRexEffect, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by xorR8Imm8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (xorR8Imm8NoRexEffect p len 5 imm t) t' = _ := by lift_value [xorR8Imm8NoRexEffect, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by xorR8Imm8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (xorR8Imm8NoRexEffect p len 6 imm t) t' = _ := by lift_value [xorR8Imm8NoRexEffect, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by xorR8Imm8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (xorR8Imm8NoRexEffect p len 7 imm t) t' = _ := by lift_value [xorR8Imm8NoRexEffect, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem xorR8Imm8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (xorR8Imm8NoRexEffect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [xorR8Imm8NoRexEffect_components])

@[cfg_eval] theorem_by xorAlImm8Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (xorAlImm8Effect p imm t) t' = _ := by lift_value [xorAlImm8Effect]

@[cfg_eval] theorem_by xorAlImm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorAlImm8Effect p imm t) t' = _ := by lift_value [xorAlImm8Effect]

@[cfg_eval] theorem_by xorAlImm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorAlImm8Effect p imm t) t' = _ := by lift_value [xorAlImm8Effect]

@[cfg_eval] theorem_by xorAlImm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorAlImm8Effect p imm t) t' = _ := by lift_value [xorAlImm8Effect]

@[cfg_eval] theorem_by xorAlImm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorAlImm8Effect p imm t) t' = _ := by lift_value [xorAlImm8Effect]

@[cfg_eval] theorem_by xorAlImm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorAlImm8Effect p imm t) t' = _ := by lift_value [xorAlImm8Effect]

@[cfg_eval] theorem xorAlImm8Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (xorAlImm8Effect p imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [xorAlImm8Effect_components])

@[cfg_eval] theorem_by xorAxImm16Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (xorAxImm16Effect p imm t) t' = _ := by lift_value [xorAxImm16Effect]

@[cfg_eval] theorem_by xorAxImm16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorAxImm16Effect p imm t) t' = _ := by lift_value [xorAxImm16Effect]

@[cfg_eval] theorem_by xorAxImm16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorAxImm16Effect p imm t) t' = _ := by lift_value [xorAxImm16Effect]

@[cfg_eval] theorem_by xorAxImm16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorAxImm16Effect p imm t) t' = _ := by lift_value [xorAxImm16Effect]

@[cfg_eval] theorem_by xorAxImm16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorAxImm16Effect p imm t) t' = _ := by lift_value [xorAxImm16Effect]

@[cfg_eval] theorem_by xorAxImm16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorAxImm16Effect p imm t) t' = _ := by lift_value [xorAxImm16Effect]

@[cfg_eval] theorem xorAxImm16Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 16) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (xorAxImm16Effect p imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [xorAxImm16Effect_components])

@[cfg_eval] theorem_by xorEaxImm32Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (xorEaxImm32Effect p imm t) t' = _ := by lift_value [xorEaxImm32Effect]

@[cfg_eval] theorem_by xorEaxImm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorEaxImm32Effect p imm t) t' = _ := by lift_value [xorEaxImm32Effect]

@[cfg_eval] theorem_by xorEaxImm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorEaxImm32Effect p imm t) t' = _ := by lift_value [xorEaxImm32Effect]

@[cfg_eval] theorem_by xorEaxImm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorEaxImm32Effect p imm t) t' = _ := by lift_value [xorEaxImm32Effect]

@[cfg_eval] theorem_by xorEaxImm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorEaxImm32Effect p imm t) t' = _ := by lift_value [xorEaxImm32Effect]

@[cfg_eval] theorem_by xorEaxImm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorEaxImm32Effect p imm t) t' = _ := by lift_value [xorEaxImm32Effect]

@[cfg_eval] theorem xorEaxImm32Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (xorEaxImm32Effect p imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [xorEaxImm32Effect_components])

@[cfg_eval] theorem_by xorRaxImm32Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (xorRaxImm32Effect p imm t) t' = _ := by lift_value [xorRaxImm32Effect]

@[cfg_eval] theorem_by xorRaxImm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorRaxImm32Effect p imm t) t' = _ := by lift_value [xorRaxImm32Effect]

@[cfg_eval] theorem_by xorRaxImm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorRaxImm32Effect p imm t) t' = _ := by lift_value [xorRaxImm32Effect]

@[cfg_eval] theorem_by xorRaxImm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorRaxImm32Effect p imm t) t' = _ := by lift_value [xorRaxImm32Effect]

@[cfg_eval] theorem_by xorRaxImm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorRaxImm32Effect p imm t) t' = _ := by lift_value [xorRaxImm32Effect]

@[cfg_eval] theorem_by xorRaxImm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorRaxImm32Effect p imm t) t' = _ := by lift_value [xorRaxImm32Effect]

@[cfg_eval] theorem xorRaxImm32Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (xorRaxImm32Effect p imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [xorRaxImm32Effect_components])

@[cfg_eval] theorem_by xorR16M16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (xorR16M16Effect p len dst am t) t' = _ := by lift_value [xorR16M16Effect]

@[cfg_eval] theorem_by xorR16M16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorR16M16Effect p len dst am t) t' = _ := by lift_value [xorR16M16Effect]

@[cfg_eval] theorem_by xorR16M16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorR16M16Effect p len dst am t) t' = _ := by lift_value [xorR16M16Effect]

@[cfg_eval] theorem_by xorR16M16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorR16M16Effect p len dst am t) t' = _ := by lift_value [xorR16M16Effect]

@[cfg_eval] theorem_by xorR16M16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorR16M16Effect p len dst am t) t' = _ := by lift_value [xorR16M16Effect]

@[cfg_eval] theorem_by xorR16M16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorR16M16Effect p len dst am t) t' = _ := by lift_value [xorR16M16Effect]

@[cfg_eval ↓] theorem xorR16M16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 2) (xorR16M16Effect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 2 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [xorR16M16Effect_components])

@[cfg_eval] theorem_by xorR32M32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (xorR32M32Effect p dst am t) t' = _ := by lift_value [xorR32M32Effect, movLoadLen]

@[cfg_eval] theorem_by xorR32M32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorR32M32Effect p dst am t) t' = _ := by lift_value [xorR32M32Effect, movLoadLen]

@[cfg_eval] theorem_by xorR32M32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorR32M32Effect p dst am t) t' = _ := by lift_value [xorR32M32Effect, movLoadLen]

@[cfg_eval] theorem_by xorR32M32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorR32M32Effect p dst am t) t' = _ := by lift_value [xorR32M32Effect, movLoadLen]

@[cfg_eval] theorem_by xorR32M32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorR32M32Effect p dst am t) t' = _ := by lift_value [xorR32M32Effect, movLoadLen]

@[cfg_eval] theorem_by xorR32M32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorR32M32Effect p dst am t) t' = _ := by lift_value [xorR32M32Effect, movLoadLen]

@[cfg_eval ↓] theorem xorR32M32Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 4) (xorR32M32Effect p dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 4 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [xorR32M32Effect_components])

@[cfg_eval] theorem_by xorR32M32LowEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (xorR32M32LowEffect p dst am t) t' = _ := by lift_value [xorR32M32LowEffect]

@[cfg_eval] theorem_by xorR32M32LowEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorR32M32LowEffect p dst am t) t' = _ := by lift_value [xorR32M32LowEffect]

@[cfg_eval] theorem_by xorR32M32LowEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorR32M32LowEffect p dst am t) t' = _ := by lift_value [xorR32M32LowEffect]

@[cfg_eval] theorem_by xorR32M32LowEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorR32M32LowEffect p dst am t) t' = _ := by lift_value [xorR32M32LowEffect]

@[cfg_eval] theorem_by xorR32M32LowEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorR32M32LowEffect p dst am t) t' = _ := by lift_value [xorR32M32LowEffect]

@[cfg_eval] theorem_by xorR32M32LowEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorR32M32LowEffect p dst am t) t' = _ := by lift_value [xorR32M32LowEffect]

@[cfg_eval ↓] theorem xorR32M32LowEffect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 4) (xorR32M32LowEffect p dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 4 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [xorR32M32LowEffect_components])

@[cfg_eval] theorem_by xorR64M64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (xorR64M64Effect p dst am t) t' = _ := by lift_value [xorR64M64Effect, movLoadLen]

@[cfg_eval] theorem_by xorR64M64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorR64M64Effect p dst am t) t' = _ := by lift_value [xorR64M64Effect, movLoadLen]

@[cfg_eval] theorem_by xorR64M64Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorR64M64Effect p dst am t) t' = _ := by lift_value [xorR64M64Effect, movLoadLen]

@[cfg_eval] theorem_by xorR64M64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorR64M64Effect p dst am t) t' = _ := by lift_value [xorR64M64Effect, movLoadLen]

@[cfg_eval] theorem_by xorR64M64Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorR64M64Effect p dst am t) t' = _ := by lift_value [xorR64M64Effect, movLoadLen]

@[cfg_eval] theorem_by xorR64M64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorR64M64Effect p dst am t) t' = _ := by lift_value [xorR64M64Effect, movLoadLen]

@[cfg_eval ↓] theorem xorR64M64Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 8) (xorR64M64Effect p dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 8 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [xorR64M64Effect_components])

@[cfg_eval] theorem_by xorR8M8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (xorR8M8Effect p len dst am t) t' = _ := by lift_value [xorR8M8Effect]

@[cfg_eval] theorem_by xorR8M8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorR8M8Effect p len dst am t) t' = _ := by lift_value [xorR8M8Effect]

@[cfg_eval] theorem_by xorR8M8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorR8M8Effect p len dst am t) t' = _ := by lift_value [xorR8M8Effect]

@[cfg_eval] theorem_by xorR8M8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorR8M8Effect p len dst am t) t' = _ := by lift_value [xorR8M8Effect]

@[cfg_eval] theorem_by xorR8M8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorR8M8Effect p len dst am t) t' = _ := by lift_value [xorR8M8Effect]

@[cfg_eval] theorem_by xorR8M8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorR8M8Effect p len dst am t) t' = _ := by lift_value [xorR8M8Effect]

@[cfg_eval ↓] theorem xorR8M8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 1) (xorR8M8Effect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 1 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [xorR8M8Effect_components])

@[cfg_eval] theorem_by xorR8M8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [xorR8M8NoRexEffect]

@[cfg_eval] theorem_by xorR8M8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [xorR8M8NoRexEffect]

@[cfg_eval] theorem_by xorR8M8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [xorR8M8NoRexEffect]

@[cfg_eval] theorem_by xorR8M8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [xorR8M8NoRexEffect]

@[cfg_eval] theorem_by xorR8M8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [xorR8M8NoRexEffect]

@[cfg_eval] theorem_by xorR8M8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (xorR8M8NoRexEffect p len 0 am t) t' = _ := by lift_value [xorR8M8NoRexEffect, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by xorR8M8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (xorR8M8NoRexEffect p len 1 am t) t' = _ := by lift_value [xorR8M8NoRexEffect, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by xorR8M8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (xorR8M8NoRexEffect p len 2 am t) t' = _ := by lift_value [xorR8M8NoRexEffect, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by xorR8M8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (xorR8M8NoRexEffect p len 3 am t) t' = _ := by lift_value [xorR8M8NoRexEffect, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by xorR8M8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (xorR8M8NoRexEffect p len 4 am t) t' = _ := by lift_value [xorR8M8NoRexEffect, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by xorR8M8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (xorR8M8NoRexEffect p len 5 am t) t' = _ := by lift_value [xorR8M8NoRexEffect, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by xorR8M8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (xorR8M8NoRexEffect p len 6 am t) t' = _ := by lift_value [xorR8M8NoRexEffect, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by xorR8M8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (xorR8M8NoRexEffect p len 7 am t) t' = _ := by lift_value [xorR8M8NoRexEffect, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval ↓] theorem xorR8M8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 1) (xorR8M8NoRexEffect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 1 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [xorR8M8NoRexEffect_components])

@[cfg_eval] theorem_by xorMREffect16_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorMREffect p len 16 src am t) t' = _ := by lift_value [xorMREffect]

@[cfg_eval] theorem_by xorMREffect16_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorMREffect p len 16 src am t) t' = _ := by lift_value [xorMREffect]

@[cfg_eval] theorem_by xorMREffect16_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorMREffect p len 16 src am t) t' = _ := by lift_value [xorMREffect]

@[cfg_eval] theorem_by xorMREffect16_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorMREffect p len 16 src am t) t' = _ := by lift_value [xorMREffect]

@[cfg_eval] theorem_by xorMREffect16_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorMREffect p len 16 src am t) t' = _ := by lift_value [xorMREffect]

@[cfg_eval ↓] theorem_by xorMREffect16_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (xorMREffect p len 16 src am t).writes).external = _ := by lift_value [xorMREffect]

@[cfg_eval ↓] theorem_by xorMREffect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (xorMREffect p len 16 src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [xorMREffect]
  · simp only [xorMREffect_components]; rfl

@[cfg_eval] theorem_by xorMREffect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorMREffect p len 32 src am t) t' = _ := by lift_value [xorMREffect]

@[cfg_eval] theorem_by xorMREffect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorMREffect p len 32 src am t) t' = _ := by lift_value [xorMREffect]

@[cfg_eval] theorem_by xorMREffect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorMREffect p len 32 src am t) t' = _ := by lift_value [xorMREffect]

@[cfg_eval] theorem_by xorMREffect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorMREffect p len 32 src am t) t' = _ := by lift_value [xorMREffect]

@[cfg_eval] theorem_by xorMREffect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorMREffect p len 32 src am t) t' = _ := by lift_value [xorMREffect]

@[cfg_eval ↓] theorem_by xorMREffect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (xorMREffect p len 32 src am t).writes).external = _ := by lift_value [xorMREffect]

@[cfg_eval ↓] theorem_by xorMREffect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (xorMREffect p len 32 src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [xorMREffect]
  · simp only [xorMREffect_components]; rfl

@[cfg_eval] theorem_by xorMREffect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorMREffect p len 64 src am t) t' = _ := by lift_value [xorMREffect]

@[cfg_eval] theorem_by xorMREffect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorMREffect p len 64 src am t) t' = _ := by lift_value [xorMREffect]

@[cfg_eval] theorem_by xorMREffect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorMREffect p len 64 src am t) t' = _ := by lift_value [xorMREffect]

@[cfg_eval] theorem_by xorMREffect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorMREffect p len 64 src am t) t' = _ := by lift_value [xorMREffect]

@[cfg_eval] theorem_by xorMREffect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorMREffect p len 64 src am t) t' = _ := by lift_value [xorMREffect]

@[cfg_eval ↓] theorem_by xorMREffect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (xorMREffect p len 64 src am t).writes).external = _ := by lift_value [xorMREffect]

@[cfg_eval ↓] theorem_by xorMREffect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (xorMREffect p len 64 src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [xorMREffect]
  · simp only [xorMREffect_components]; rfl

@[cfg_eval] theorem_by xorMREffect8_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorMREffect p len 8 src am t) t' = _ := by lift_value [xorMREffect]

@[cfg_eval] theorem_by xorMREffect8_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorMREffect p len 8 src am t) t' = _ := by lift_value [xorMREffect]

@[cfg_eval] theorem_by xorMREffect8_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorMREffect p len 8 src am t) t' = _ := by lift_value [xorMREffect]

@[cfg_eval] theorem_by xorMREffect8_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorMREffect p len 8 src am t) t' = _ := by lift_value [xorMREffect]

@[cfg_eval] theorem_by xorMREffect8_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorMREffect p len 8 src am t) t' = _ := by lift_value [xorMREffect]

@[cfg_eval ↓] theorem_by xorMREffect8_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (xorMREffect p len 8 src am t).writes).external = _ := by lift_value [xorMREffect]

@[cfg_eval ↓] theorem_by xorMREffect8_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (xorMREffect p len 8 src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [xorMREffect]
  · simp only [xorMREffect_components]; rfl

@[cfg_eval] theorem_by xorM8R8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorM8R8NoRexEffect p len src am t) t' = _ := by lift_value [xorM8R8NoRexEffect]

@[cfg_eval] theorem_by xorM8R8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorM8R8NoRexEffect p len src am t) t' = _ := by lift_value [xorM8R8NoRexEffect]

@[cfg_eval] theorem_by xorM8R8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorM8R8NoRexEffect p len src am t) t' = _ := by lift_value [xorM8R8NoRexEffect]

@[cfg_eval] theorem_by xorM8R8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorM8R8NoRexEffect p len src am t) t' = _ := by lift_value [xorM8R8NoRexEffect]

@[cfg_eval] theorem_by xorM8R8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorM8R8NoRexEffect p len src am t) t' = _ := by lift_value [xorM8R8NoRexEffect]

@[cfg_eval ↓] theorem_by xorM8R8NoRexEffect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (xorM8R8NoRexEffect p len src am t).writes).external = _ := by lift_value [xorM8R8NoRexEffect]

@[cfg_eval ↓] theorem_by xorM8R8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (xorM8R8NoRexEffect p len src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [xorM8R8NoRexEffect]
  · simp only [xorM8R8NoRexEffect_components]; rfl

@[cfg_eval] theorem_by xorM8Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorM8Imm8Effect p len am imm t) t' = _ := by lift_value [xorM8Imm8Effect]

@[cfg_eval] theorem_by xorM8Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorM8Imm8Effect p len am imm t) t' = _ := by lift_value [xorM8Imm8Effect]

@[cfg_eval] theorem_by xorM8Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorM8Imm8Effect p len am imm t) t' = _ := by lift_value [xorM8Imm8Effect]

@[cfg_eval] theorem_by xorM8Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorM8Imm8Effect p len am imm t) t' = _ := by lift_value [xorM8Imm8Effect]

@[cfg_eval] theorem_by xorM8Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorM8Imm8Effect p len am imm t) t' = _ := by lift_value [xorM8Imm8Effect]

@[cfg_eval ↓] theorem_by xorM8Imm8Effect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t : X86.State σ) :
    (applyWrites t (xorM8Imm8Effect p len am imm t).writes).external = _ := by lift_value [xorM8Imm8Effect]

@[cfg_eval ↓] theorem_by xorM8Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (xorM8Imm8Effect p len am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [xorM8Imm8Effect]
  · simp only [xorM8Imm8Effect_components]; rfl

@[cfg_eval] theorem_by xorMImm8Effect16_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorMImm8Effect p len 16 am imm t) t' = _ := by lift_value [xorMImm8Effect]

@[cfg_eval] theorem_by xorMImm8Effect16_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorMImm8Effect p len 16 am imm t) t' = _ := by lift_value [xorMImm8Effect]

@[cfg_eval] theorem_by xorMImm8Effect16_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorMImm8Effect p len 16 am imm t) t' = _ := by lift_value [xorMImm8Effect]

@[cfg_eval] theorem_by xorMImm8Effect16_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorMImm8Effect p len 16 am imm t) t' = _ := by lift_value [xorMImm8Effect]

@[cfg_eval] theorem_by xorMImm8Effect16_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorMImm8Effect p len 16 am imm t) t' = _ := by lift_value [xorMImm8Effect]

@[cfg_eval ↓] theorem_by xorMImm8Effect16_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t : X86.State σ) :
    (applyWrites t (xorMImm8Effect p len 16 am imm t).writes).external = _ := by lift_value [xorMImm8Effect]

@[cfg_eval ↓] theorem_by xorMImm8Effect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (xorMImm8Effect p len 16 am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [xorMImm8Effect]
  · simp only [xorMImm8Effect_components]; rfl

@[cfg_eval] theorem_by xorMImm8Effect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorMImm8Effect p len 32 am imm t) t' = _ := by lift_value [xorMImm8Effect]

@[cfg_eval] theorem_by xorMImm8Effect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorMImm8Effect p len 32 am imm t) t' = _ := by lift_value [xorMImm8Effect]

@[cfg_eval] theorem_by xorMImm8Effect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorMImm8Effect p len 32 am imm t) t' = _ := by lift_value [xorMImm8Effect]

@[cfg_eval] theorem_by xorMImm8Effect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorMImm8Effect p len 32 am imm t) t' = _ := by lift_value [xorMImm8Effect]

@[cfg_eval] theorem_by xorMImm8Effect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorMImm8Effect p len 32 am imm t) t' = _ := by lift_value [xorMImm8Effect]

@[cfg_eval ↓] theorem_by xorMImm8Effect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t : X86.State σ) :
    (applyWrites t (xorMImm8Effect p len 32 am imm t).writes).external = _ := by lift_value [xorMImm8Effect]

@[cfg_eval ↓] theorem_by xorMImm8Effect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (xorMImm8Effect p len 32 am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [xorMImm8Effect]
  · simp only [xorMImm8Effect_components]; rfl

@[cfg_eval] theorem_by xorMImm8Effect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorMImm8Effect p len 64 am imm t) t' = _ := by lift_value [xorMImm8Effect]

@[cfg_eval] theorem_by xorMImm8Effect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorMImm8Effect p len 64 am imm t) t' = _ := by lift_value [xorMImm8Effect]

@[cfg_eval] theorem_by xorMImm8Effect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorMImm8Effect p len 64 am imm t) t' = _ := by lift_value [xorMImm8Effect]

@[cfg_eval] theorem_by xorMImm8Effect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorMImm8Effect p len 64 am imm t) t' = _ := by lift_value [xorMImm8Effect]

@[cfg_eval] theorem_by xorMImm8Effect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorMImm8Effect p len 64 am imm t) t' = _ := by lift_value [xorMImm8Effect]

@[cfg_eval ↓] theorem_by xorMImm8Effect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t : X86.State σ) :
    (applyWrites t (xorMImm8Effect p len 64 am imm t).writes).external = _ := by lift_value [xorMImm8Effect]

@[cfg_eval ↓] theorem_by xorMImm8Effect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (xorMImm8Effect p len 64 am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [xorMImm8Effect]
  · simp only [xorMImm8Effect_components]; rfl

@[cfg_eval] theorem_by xorM16Imm16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorM16Imm16Effect p len am imm t) t' = _ := by lift_value [xorM16Imm16Effect]

@[cfg_eval] theorem_by xorM16Imm16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorM16Imm16Effect p len am imm t) t' = _ := by lift_value [xorM16Imm16Effect]

@[cfg_eval] theorem_by xorM16Imm16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorM16Imm16Effect p len am imm t) t' = _ := by lift_value [xorM16Imm16Effect]

@[cfg_eval] theorem_by xorM16Imm16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorM16Imm16Effect p len am imm t) t' = _ := by lift_value [xorM16Imm16Effect]

@[cfg_eval] theorem_by xorM16Imm16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorM16Imm16Effect p len am imm t) t' = _ := by lift_value [xorM16Imm16Effect]

@[cfg_eval ↓] theorem_by xorM16Imm16Effect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t : X86.State σ) :
    (applyWrites t (xorM16Imm16Effect p len am imm t).writes).external = _ := by lift_value [xorM16Imm16Effect]

@[cfg_eval ↓] theorem_by xorM16Imm16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (xorM16Imm16Effect p len am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [xorM16Imm16Effect]
  · simp only [xorM16Imm16Effect_components]; rfl

@[cfg_eval] theorem_by xorMImm32Effect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorMImm32Effect p len 32 am imm t) t' = _ := by lift_value [xorMImm32Effect]

@[cfg_eval] theorem_by xorMImm32Effect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorMImm32Effect p len 32 am imm t) t' = _ := by lift_value [xorMImm32Effect]

@[cfg_eval] theorem_by xorMImm32Effect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorMImm32Effect p len 32 am imm t) t' = _ := by lift_value [xorMImm32Effect]

@[cfg_eval] theorem_by xorMImm32Effect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorMImm32Effect p len 32 am imm t) t' = _ := by lift_value [xorMImm32Effect]

@[cfg_eval] theorem_by xorMImm32Effect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorMImm32Effect p len 32 am imm t) t' = _ := by lift_value [xorMImm32Effect]

@[cfg_eval ↓] theorem_by xorMImm32Effect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t : X86.State σ) :
    (applyWrites t (xorMImm32Effect p len 32 am imm t).writes).external = _ := by lift_value [xorMImm32Effect]

@[cfg_eval ↓] theorem_by xorMImm32Effect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (xorMImm32Effect p len 32 am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [xorMImm32Effect]
  · simp only [xorMImm32Effect_components]; rfl

@[cfg_eval] theorem_by xorMImm32Effect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (xorMImm32Effect p len 64 am imm t) t' = _ := by lift_value [xorMImm32Effect]

@[cfg_eval] theorem_by xorMImm32Effect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (xorMImm32Effect p len 64 am imm t) t' = _ := by lift_value [xorMImm32Effect]

@[cfg_eval] theorem_by xorMImm32Effect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (xorMImm32Effect p len 64 am imm t) t' = _ := by lift_value [xorMImm32Effect]

@[cfg_eval] theorem_by xorMImm32Effect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (xorMImm32Effect p len 64 am imm t) t' = _ := by lift_value [xorMImm32Effect]

@[cfg_eval] theorem_by xorMImm32Effect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (xorMImm32Effect p len 64 am imm t) t' = _ := by lift_value [xorMImm32Effect]

@[cfg_eval ↓] theorem_by xorMImm32Effect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t : X86.State σ) :
    (applyWrites t (xorMImm32Effect p len 64 am imm t).writes).external = _ := by lift_value [xorMImm32Effect]

@[cfg_eval ↓] theorem_by xorMImm32Effect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (xorMImm32Effect p len 64 am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [xorMImm32Effect]
  · simp only [xorMImm32Effect_components]; rfl

end X86Proofs.Lift
