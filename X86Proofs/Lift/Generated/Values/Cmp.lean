import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Cmp.Generated.AccImm32.Triple
import X86Proofs.Instructions.Cmp.Generated.AccImm8.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.M8R8.Triple
import X86Proofs.Instructions.Cmp.Generated.MImm32.Triple
import X86Proofs.Instructions.Cmp.Generated.MImm8.Triple
import X86Proofs.Instructions.Cmp.Generated.MR.Triple
import X86Proofs.Instructions.Cmp.Generated.R8.Triple
import X86Proofs.Instructions.Cmp.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.R8M8.Triple
import X86Proofs.Instructions.Cmp.Generated.RM.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.MovLoad.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by cmpR16R16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpR16R16Effect p len dst src t) t' = _ := by lift_value [cmpR16R16Effect]

@[cfg_eval] theorem_by cmpR16R16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpR16R16Effect p len dst src t) t' = _ := by lift_value [cmpR16R16Effect]

@[cfg_eval] theorem_by cmpR16R16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpR16R16Effect p len dst src t) t' = _ := by lift_value [cmpR16R16Effect]

@[cfg_eval] theorem_by cmpR16R16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpR16R16Effect p len dst src t) t' = _ := by lift_value [cmpR16R16Effect]

@[cfg_eval] theorem_by cmpR16R16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpR16R16Effect p len dst src t) t' = _ := by lift_value [cmpR16R16Effect]

@[cfg_eval] theorem_by cmpR16R16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpR16R16Effect p len dst src t) t' = _ := by lift_value [cmpR16R16Effect]

@[cfg_eval] theorem cmpR16R16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (cmpR16R16Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [cmpR16R16Effect_components])

@[cfg_eval] theorem_by cmpR32R32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpR32R32Effect p len dst src t) t' = _ := by lift_value [cmpR32R32Effect]

@[cfg_eval] theorem_by cmpR32R32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpR32R32Effect p len dst src t) t' = _ := by lift_value [cmpR32R32Effect]

@[cfg_eval] theorem_by cmpR32R32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpR32R32Effect p len dst src t) t' = _ := by lift_value [cmpR32R32Effect]

@[cfg_eval] theorem_by cmpR32R32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpR32R32Effect p len dst src t) t' = _ := by lift_value [cmpR32R32Effect]

@[cfg_eval] theorem_by cmpR32R32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpR32R32Effect p len dst src t) t' = _ := by lift_value [cmpR32R32Effect]

@[cfg_eval] theorem_by cmpR32R32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpR32R32Effect p len dst src t) t' = _ := by lift_value [cmpR32R32Effect]

@[cfg_eval] theorem cmpR32R32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (cmpR32R32Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [cmpR32R32Effect_components])

@[cfg_eval] theorem_by cmpR64R64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpR64R64Effect p dst src t) t' = _ := by lift_value [cmpR64R64Effect]

@[cfg_eval] theorem_by cmpR64R64Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpR64R64Effect p dst src t) t' = _ := by lift_value [cmpR64R64Effect]

@[cfg_eval] theorem_by cmpR64R64Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpR64R64Effect p dst src t) t' = _ := by lift_value [cmpR64R64Effect]

@[cfg_eval] theorem_by cmpR64R64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpR64R64Effect p dst src t) t' = _ := by lift_value [cmpR64R64Effect]

@[cfg_eval] theorem_by cmpR64R64Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpR64R64Effect p dst src t) t' = _ := by lift_value [cmpR64R64Effect]

@[cfg_eval] theorem_by cmpR64R64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpR64R64Effect p dst src t) t' = _ := by lift_value [cmpR64R64Effect]

@[cfg_eval] theorem cmpR64R64Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (cmpR64R64Effect p dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [cmpR64R64Effect_components])

@[cfg_eval] theorem_by cmpR8R8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpR8R8Effect p len dst src t) t' = _ := by lift_value [cmpR8R8Effect]

@[cfg_eval] theorem_by cmpR8R8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpR8R8Effect p len dst src t) t' = _ := by lift_value [cmpR8R8Effect]

@[cfg_eval] theorem_by cmpR8R8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpR8R8Effect p len dst src t) t' = _ := by lift_value [cmpR8R8Effect]

@[cfg_eval] theorem_by cmpR8R8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpR8R8Effect p len dst src t) t' = _ := by lift_value [cmpR8R8Effect]

@[cfg_eval] theorem_by cmpR8R8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpR8R8Effect p len dst src t) t' = _ := by lift_value [cmpR8R8Effect]

@[cfg_eval] theorem_by cmpR8R8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpR8R8Effect p len dst src t) t' = _ := by lift_value [cmpR8R8Effect]

@[cfg_eval] theorem cmpR8R8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (cmpR8R8Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [cmpR8R8Effect_components])

@[cfg_eval] theorem_by cmpR8R8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [cmpR8R8NoRexEffect]

@[cfg_eval] theorem_by cmpR8R8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [cmpR8R8NoRexEffect]

@[cfg_eval] theorem_by cmpR8R8NoRexEffect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [cmpR8R8NoRexEffect]

@[cfg_eval] theorem_by cmpR8R8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [cmpR8R8NoRexEffect]

@[cfg_eval] theorem_by cmpR8R8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [cmpR8R8NoRexEffect]

@[cfg_eval] theorem_by cmpR8R8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [cmpR8R8NoRexEffect]

@[cfg_eval] theorem cmpR8R8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (cmpR8R8NoRexEffect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [cmpR8R8NoRexEffect_components])

@[cfg_eval] theorem_by cmpR16Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpR16Imm8Effect p len dst imm t) t' = _ := by lift_value [cmpR16Imm8Effect]

@[cfg_eval] theorem_by cmpR16Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpR16Imm8Effect p len dst imm t) t' = _ := by lift_value [cmpR16Imm8Effect]

@[cfg_eval] theorem_by cmpR16Imm8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpR16Imm8Effect p len dst imm t) t' = _ := by lift_value [cmpR16Imm8Effect]

@[cfg_eval] theorem_by cmpR16Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpR16Imm8Effect p len dst imm t) t' = _ := by lift_value [cmpR16Imm8Effect]

@[cfg_eval] theorem_by cmpR16Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpR16Imm8Effect p len dst imm t) t' = _ := by lift_value [cmpR16Imm8Effect]

@[cfg_eval] theorem_by cmpR16Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpR16Imm8Effect p len dst imm t) t' = _ := by lift_value [cmpR16Imm8Effect]

@[cfg_eval] theorem cmpR16Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (cmpR16Imm8Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [cmpR16Imm8Effect_components])

@[cfg_eval] theorem_by cmpR32Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpR32Imm8Effect p len dst imm t) t' = _ := by lift_value [cmpR32Imm8Effect]

@[cfg_eval] theorem_by cmpR32Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpR32Imm8Effect p len dst imm t) t' = _ := by lift_value [cmpR32Imm8Effect]

@[cfg_eval] theorem_by cmpR32Imm8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpR32Imm8Effect p len dst imm t) t' = _ := by lift_value [cmpR32Imm8Effect]

@[cfg_eval] theorem_by cmpR32Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpR32Imm8Effect p len dst imm t) t' = _ := by lift_value [cmpR32Imm8Effect]

@[cfg_eval] theorem_by cmpR32Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpR32Imm8Effect p len dst imm t) t' = _ := by lift_value [cmpR32Imm8Effect]

@[cfg_eval] theorem_by cmpR32Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpR32Imm8Effect p len dst imm t) t' = _ := by lift_value [cmpR32Imm8Effect]

@[cfg_eval] theorem cmpR32Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (cmpR32Imm8Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [cmpR32Imm8Effect_components])

@[cfg_eval] theorem_by cmpR64Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpR64Imm8Effect p dst imm t) t' = _ := by lift_value [cmpR64Imm8Effect]

@[cfg_eval] theorem_by cmpR64Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpR64Imm8Effect p dst imm t) t' = _ := by lift_value [cmpR64Imm8Effect]

@[cfg_eval] theorem_by cmpR64Imm8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpR64Imm8Effect p dst imm t) t' = _ := by lift_value [cmpR64Imm8Effect]

@[cfg_eval] theorem_by cmpR64Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpR64Imm8Effect p dst imm t) t' = _ := by lift_value [cmpR64Imm8Effect]

@[cfg_eval] theorem_by cmpR64Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpR64Imm8Effect p dst imm t) t' = _ := by lift_value [cmpR64Imm8Effect]

@[cfg_eval] theorem_by cmpR64Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpR64Imm8Effect p dst imm t) t' = _ := by lift_value [cmpR64Imm8Effect]

@[cfg_eval] theorem cmpR64Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (cmpR64Imm8Effect p dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [cmpR64Imm8Effect_components])

@[cfg_eval] theorem_by cmpR16Imm16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpR16Imm16Effect p len dst imm t) t' = _ := by lift_value [cmpR16Imm16Effect]

@[cfg_eval] theorem_by cmpR16Imm16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpR16Imm16Effect p len dst imm t) t' = _ := by lift_value [cmpR16Imm16Effect]

@[cfg_eval] theorem_by cmpR16Imm16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpR16Imm16Effect p len dst imm t) t' = _ := by lift_value [cmpR16Imm16Effect]

@[cfg_eval] theorem_by cmpR16Imm16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpR16Imm16Effect p len dst imm t) t' = _ := by lift_value [cmpR16Imm16Effect]

@[cfg_eval] theorem_by cmpR16Imm16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpR16Imm16Effect p len dst imm t) t' = _ := by lift_value [cmpR16Imm16Effect]

@[cfg_eval] theorem_by cmpR16Imm16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpR16Imm16Effect p len dst imm t) t' = _ := by lift_value [cmpR16Imm16Effect]

@[cfg_eval] theorem cmpR16Imm16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (cmpR16Imm16Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [cmpR16Imm16Effect_components])

@[cfg_eval] theorem_by cmpR32Imm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpR32Imm32Effect p len dst imm t) t' = _ := by lift_value [cmpR32Imm32Effect]

@[cfg_eval] theorem_by cmpR32Imm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpR32Imm32Effect p len dst imm t) t' = _ := by lift_value [cmpR32Imm32Effect]

@[cfg_eval] theorem_by cmpR32Imm32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpR32Imm32Effect p len dst imm t) t' = _ := by lift_value [cmpR32Imm32Effect]

@[cfg_eval] theorem_by cmpR32Imm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpR32Imm32Effect p len dst imm t) t' = _ := by lift_value [cmpR32Imm32Effect]

@[cfg_eval] theorem_by cmpR32Imm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpR32Imm32Effect p len dst imm t) t' = _ := by lift_value [cmpR32Imm32Effect]

@[cfg_eval] theorem_by cmpR32Imm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpR32Imm32Effect p len dst imm t) t' = _ := by lift_value [cmpR32Imm32Effect]

@[cfg_eval] theorem cmpR32Imm32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (cmpR32Imm32Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [cmpR32Imm32Effect_components])

@[cfg_eval] theorem_by cmpR64Imm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpR64Imm32Effect p dst imm t) t' = _ := by lift_value [cmpR64Imm32Effect]

@[cfg_eval] theorem_by cmpR64Imm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpR64Imm32Effect p dst imm t) t' = _ := by lift_value [cmpR64Imm32Effect]

@[cfg_eval] theorem_by cmpR64Imm32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpR64Imm32Effect p dst imm t) t' = _ := by lift_value [cmpR64Imm32Effect]

@[cfg_eval] theorem_by cmpR64Imm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpR64Imm32Effect p dst imm t) t' = _ := by lift_value [cmpR64Imm32Effect]

@[cfg_eval] theorem_by cmpR64Imm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpR64Imm32Effect p dst imm t) t' = _ := by lift_value [cmpR64Imm32Effect]

@[cfg_eval] theorem_by cmpR64Imm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpR64Imm32Effect p dst imm t) t' = _ := by lift_value [cmpR64Imm32Effect]

@[cfg_eval] theorem cmpR64Imm32Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (cmpR64Imm32Effect p dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [cmpR64Imm32Effect_components])

@[cfg_eval] theorem_by cmpR8Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpR8Imm8Effect p len dst imm t) t' = _ := by lift_value [cmpR8Imm8Effect]

@[cfg_eval] theorem_by cmpR8Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpR8Imm8Effect p len dst imm t) t' = _ := by lift_value [cmpR8Imm8Effect]

@[cfg_eval] theorem_by cmpR8Imm8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpR8Imm8Effect p len dst imm t) t' = _ := by lift_value [cmpR8Imm8Effect]

@[cfg_eval] theorem_by cmpR8Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpR8Imm8Effect p len dst imm t) t' = _ := by lift_value [cmpR8Imm8Effect]

@[cfg_eval] theorem_by cmpR8Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpR8Imm8Effect p len dst imm t) t' = _ := by lift_value [cmpR8Imm8Effect]

@[cfg_eval] theorem_by cmpR8Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpR8Imm8Effect p len dst imm t) t' = _ := by lift_value [cmpR8Imm8Effect]

@[cfg_eval] theorem cmpR8Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (cmpR8Imm8Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [cmpR8Imm8Effect_components])

@[cfg_eval] theorem_by cmpR8Imm8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [cmpR8Imm8NoRexEffect]

@[cfg_eval] theorem_by cmpR8Imm8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [cmpR8Imm8NoRexEffect]

@[cfg_eval] theorem_by cmpR8Imm8NoRexEffect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [cmpR8Imm8NoRexEffect]

@[cfg_eval] theorem_by cmpR8Imm8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [cmpR8Imm8NoRexEffect]

@[cfg_eval] theorem_by cmpR8Imm8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [cmpR8Imm8NoRexEffect]

@[cfg_eval] theorem_by cmpR8Imm8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [cmpR8Imm8NoRexEffect]

@[cfg_eval] theorem cmpR8Imm8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (cmpR8Imm8NoRexEffect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [cmpR8Imm8NoRexEffect_components])

@[cfg_eval] theorem_by cmpAlImm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpAlImm8Effect p imm t) t' = _ := by lift_value [cmpAlImm8Effect]

@[cfg_eval] theorem_by cmpAlImm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpAlImm8Effect p imm t) t' = _ := by lift_value [cmpAlImm8Effect]

@[cfg_eval] theorem_by cmpAlImm8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpAlImm8Effect p imm t) t' = _ := by lift_value [cmpAlImm8Effect]

@[cfg_eval] theorem_by cmpAlImm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpAlImm8Effect p imm t) t' = _ := by lift_value [cmpAlImm8Effect]

@[cfg_eval] theorem_by cmpAlImm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpAlImm8Effect p imm t) t' = _ := by lift_value [cmpAlImm8Effect]

@[cfg_eval] theorem_by cmpAlImm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpAlImm8Effect p imm t) t' = _ := by lift_value [cmpAlImm8Effect]

@[cfg_eval] theorem cmpAlImm8Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (cmpAlImm8Effect p imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [cmpAlImm8Effect_components])

@[cfg_eval] theorem_by cmpAxImm16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpAxImm16Effect p imm t) t' = _ := by lift_value [cmpAxImm16Effect]

@[cfg_eval] theorem_by cmpAxImm16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpAxImm16Effect p imm t) t' = _ := by lift_value [cmpAxImm16Effect]

@[cfg_eval] theorem_by cmpAxImm16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpAxImm16Effect p imm t) t' = _ := by lift_value [cmpAxImm16Effect]

@[cfg_eval] theorem_by cmpAxImm16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpAxImm16Effect p imm t) t' = _ := by lift_value [cmpAxImm16Effect]

@[cfg_eval] theorem_by cmpAxImm16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpAxImm16Effect p imm t) t' = _ := by lift_value [cmpAxImm16Effect]

@[cfg_eval] theorem_by cmpAxImm16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpAxImm16Effect p imm t) t' = _ := by lift_value [cmpAxImm16Effect]

@[cfg_eval] theorem cmpAxImm16Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 16) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (cmpAxImm16Effect p imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [cmpAxImm16Effect_components])

@[cfg_eval] theorem_by cmpEaxImm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpEaxImm32Effect p imm t) t' = _ := by lift_value [cmpEaxImm32Effect]

@[cfg_eval] theorem_by cmpEaxImm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpEaxImm32Effect p imm t) t' = _ := by lift_value [cmpEaxImm32Effect]

@[cfg_eval] theorem_by cmpEaxImm32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpEaxImm32Effect p imm t) t' = _ := by lift_value [cmpEaxImm32Effect]

@[cfg_eval] theorem_by cmpEaxImm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpEaxImm32Effect p imm t) t' = _ := by lift_value [cmpEaxImm32Effect]

@[cfg_eval] theorem_by cmpEaxImm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpEaxImm32Effect p imm t) t' = _ := by lift_value [cmpEaxImm32Effect]

@[cfg_eval] theorem_by cmpEaxImm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpEaxImm32Effect p imm t) t' = _ := by lift_value [cmpEaxImm32Effect]

@[cfg_eval] theorem cmpEaxImm32Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (cmpEaxImm32Effect p imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [cmpEaxImm32Effect_components])

@[cfg_eval] theorem_by cmpRaxImm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpRaxImm32Effect p imm t) t' = _ := by lift_value [cmpRaxImm32Effect]

@[cfg_eval] theorem_by cmpRaxImm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpRaxImm32Effect p imm t) t' = _ := by lift_value [cmpRaxImm32Effect]

@[cfg_eval] theorem_by cmpRaxImm32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpRaxImm32Effect p imm t) t' = _ := by lift_value [cmpRaxImm32Effect]

@[cfg_eval] theorem_by cmpRaxImm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpRaxImm32Effect p imm t) t' = _ := by lift_value [cmpRaxImm32Effect]

@[cfg_eval] theorem_by cmpRaxImm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpRaxImm32Effect p imm t) t' = _ := by lift_value [cmpRaxImm32Effect]

@[cfg_eval] theorem_by cmpRaxImm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpRaxImm32Effect p imm t) t' = _ := by lift_value [cmpRaxImm32Effect]

@[cfg_eval] theorem cmpRaxImm32Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (cmpRaxImm32Effect p imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [cmpRaxImm32Effect_components])

@[cfg_eval] theorem_by cmpR16M16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpR16M16Effect p len dst am t) t' = _ := by lift_value [cmpR16M16Effect]

@[cfg_eval] theorem_by cmpR16M16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpR16M16Effect p len dst am t) t' = _ := by lift_value [cmpR16M16Effect]

@[cfg_eval] theorem_by cmpR16M16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpR16M16Effect p len dst am t) t' = _ := by lift_value [cmpR16M16Effect]

@[cfg_eval] theorem_by cmpR16M16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpR16M16Effect p len dst am t) t' = _ := by lift_value [cmpR16M16Effect]

@[cfg_eval] theorem_by cmpR16M16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpR16M16Effect p len dst am t) t' = _ := by lift_value [cmpR16M16Effect]

@[cfg_eval] theorem_by cmpR16M16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpR16M16Effect p len dst am t) t' = _ := by lift_value [cmpR16M16Effect]

@[cfg_eval ↓] theorem cmpR16M16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 2) (cmpR16M16Effect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 2 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [cmpR16M16Effect_components])

@[cfg_eval] theorem_by cmpR32M32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpR32M32Effect p len dst am t) t' = _ := by lift_value [cmpR32M32Effect]

@[cfg_eval] theorem_by cmpR32M32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpR32M32Effect p len dst am t) t' = _ := by lift_value [cmpR32M32Effect]

@[cfg_eval] theorem_by cmpR32M32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpR32M32Effect p len dst am t) t' = _ := by lift_value [cmpR32M32Effect]

@[cfg_eval] theorem_by cmpR32M32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpR32M32Effect p len dst am t) t' = _ := by lift_value [cmpR32M32Effect]

@[cfg_eval] theorem_by cmpR32M32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpR32M32Effect p len dst am t) t' = _ := by lift_value [cmpR32M32Effect]

@[cfg_eval] theorem_by cmpR32M32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpR32M32Effect p len dst am t) t' = _ := by lift_value [cmpR32M32Effect]

@[cfg_eval ↓] theorem cmpR32M32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 4) (cmpR32M32Effect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 4 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [cmpR32M32Effect_components])

@[cfg_eval] theorem_by cmpR64M64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpR64M64Effect p dst am t) t' = _ := by lift_value [cmpR64M64Effect, movLoadLen]

@[cfg_eval] theorem_by cmpR64M64Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpR64M64Effect p dst am t) t' = _ := by lift_value [cmpR64M64Effect, movLoadLen]

@[cfg_eval] theorem_by cmpR64M64Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpR64M64Effect p dst am t) t' = _ := by lift_value [cmpR64M64Effect, movLoadLen]

@[cfg_eval] theorem_by cmpR64M64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpR64M64Effect p dst am t) t' = _ := by lift_value [cmpR64M64Effect, movLoadLen]

@[cfg_eval] theorem_by cmpR64M64Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpR64M64Effect p dst am t) t' = _ := by lift_value [cmpR64M64Effect, movLoadLen]

@[cfg_eval] theorem_by cmpR64M64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpR64M64Effect p dst am t) t' = _ := by lift_value [cmpR64M64Effect, movLoadLen]

@[cfg_eval ↓] theorem cmpR64M64Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 8) (cmpR64M64Effect p dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 8 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [cmpR64M64Effect_components])

@[cfg_eval] theorem_by cmpR8M8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpR8M8Effect p len dst am t) t' = _ := by lift_value [cmpR8M8Effect]

@[cfg_eval] theorem_by cmpR8M8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpR8M8Effect p len dst am t) t' = _ := by lift_value [cmpR8M8Effect]

@[cfg_eval] theorem_by cmpR8M8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpR8M8Effect p len dst am t) t' = _ := by lift_value [cmpR8M8Effect]

@[cfg_eval] theorem_by cmpR8M8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpR8M8Effect p len dst am t) t' = _ := by lift_value [cmpR8M8Effect]

@[cfg_eval] theorem_by cmpR8M8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpR8M8Effect p len dst am t) t' = _ := by lift_value [cmpR8M8Effect]

@[cfg_eval] theorem_by cmpR8M8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpR8M8Effect p len dst am t) t' = _ := by lift_value [cmpR8M8Effect]

@[cfg_eval ↓] theorem cmpR8M8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 1) (cmpR8M8Effect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 1 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [cmpR8M8Effect_components])

@[cfg_eval] theorem_by cmpR8M8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [cmpR8M8NoRexEffect]

@[cfg_eval] theorem_by cmpR8M8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [cmpR8M8NoRexEffect]

@[cfg_eval] theorem_by cmpR8M8NoRexEffect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [cmpR8M8NoRexEffect]

@[cfg_eval] theorem_by cmpR8M8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [cmpR8M8NoRexEffect]

@[cfg_eval] theorem_by cmpR8M8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [cmpR8M8NoRexEffect]

@[cfg_eval] theorem_by cmpR8M8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpR8M8NoRexEffect p len dst am t) t' = _ := by lift_value [cmpR8M8NoRexEffect]

@[cfg_eval ↓] theorem cmpR8M8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 1) (cmpR8M8NoRexEffect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 1 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [cmpR8M8NoRexEffect_components])

@[cfg_eval] theorem_by cmpMREffect16_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpMREffect p len 16 src am t) t' = _ := by lift_value [cmpMREffect]

@[cfg_eval] theorem_by cmpMREffect16_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpMREffect p len 16 src am t) t' = _ := by lift_value [cmpMREffect]

@[cfg_eval] theorem_by cmpMREffect16_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpMREffect p len 16 src am t) t' = _ := by lift_value [cmpMREffect]

@[cfg_eval] theorem_by cmpMREffect16_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpMREffect p len 16 src am t) t' = _ := by lift_value [cmpMREffect]

@[cfg_eval] theorem_by cmpMREffect16_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpMREffect p len 16 src am t) t' = _ := by lift_value [cmpMREffect]

@[cfg_eval] theorem_by cmpMREffect16_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpMREffect p len 16 src am t) t' = _ := by lift_value [cmpMREffect]

@[cfg_eval ↓] theorem cmpMREffect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 2) (cmpMREffect p len 16 src am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 2 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [cmpMREffect_components])

@[cfg_eval] theorem_by cmpMREffect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpMREffect p len 32 src am t) t' = _ := by lift_value [cmpMREffect]

@[cfg_eval] theorem_by cmpMREffect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpMREffect p len 32 src am t) t' = _ := by lift_value [cmpMREffect]

@[cfg_eval] theorem_by cmpMREffect32_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpMREffect p len 32 src am t) t' = _ := by lift_value [cmpMREffect]

@[cfg_eval] theorem_by cmpMREffect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpMREffect p len 32 src am t) t' = _ := by lift_value [cmpMREffect]

@[cfg_eval] theorem_by cmpMREffect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpMREffect p len 32 src am t) t' = _ := by lift_value [cmpMREffect]

@[cfg_eval] theorem_by cmpMREffect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpMREffect p len 32 src am t) t' = _ := by lift_value [cmpMREffect]

@[cfg_eval ↓] theorem cmpMREffect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 4) (cmpMREffect p len 32 src am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 4 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [cmpMREffect_components])

@[cfg_eval] theorem_by cmpMREffect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpMREffect p len 64 src am t) t' = _ := by lift_value [cmpMREffect]

@[cfg_eval] theorem_by cmpMREffect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpMREffect p len 64 src am t) t' = _ := by lift_value [cmpMREffect]

@[cfg_eval] theorem_by cmpMREffect64_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpMREffect p len 64 src am t) t' = _ := by lift_value [cmpMREffect]

@[cfg_eval] theorem_by cmpMREffect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpMREffect p len 64 src am t) t' = _ := by lift_value [cmpMREffect]

@[cfg_eval] theorem_by cmpMREffect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpMREffect p len 64 src am t) t' = _ := by lift_value [cmpMREffect]

@[cfg_eval] theorem_by cmpMREffect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpMREffect p len 64 src am t) t' = _ := by lift_value [cmpMREffect]

@[cfg_eval ↓] theorem cmpMREffect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 8) (cmpMREffect p len 64 src am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 8 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [cmpMREffect_components])

@[cfg_eval] theorem_by cmpMREffect8_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpMREffect p len 8 src am t) t' = _ := by lift_value [cmpMREffect]

@[cfg_eval] theorem_by cmpMREffect8_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpMREffect p len 8 src am t) t' = _ := by lift_value [cmpMREffect]

@[cfg_eval] theorem_by cmpMREffect8_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpMREffect p len 8 src am t) t' = _ := by lift_value [cmpMREffect]

@[cfg_eval] theorem_by cmpMREffect8_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpMREffect p len 8 src am t) t' = _ := by lift_value [cmpMREffect]

@[cfg_eval] theorem_by cmpMREffect8_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpMREffect p len 8 src am t) t' = _ := by lift_value [cmpMREffect]

@[cfg_eval] theorem_by cmpMREffect8_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpMREffect p len 8 src am t) t' = _ := by lift_value [cmpMREffect]

@[cfg_eval ↓] theorem cmpMREffect8_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 1) (cmpMREffect p len 8 src am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 1 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [cmpMREffect_components])

@[cfg_eval] theorem_by cmpM8R8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpM8R8NoRexEffect p len src am t) t' = _ := by lift_value [cmpM8R8NoRexEffect]

@[cfg_eval] theorem_by cmpM8R8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpM8R8NoRexEffect p len src am t) t' = _ := by lift_value [cmpM8R8NoRexEffect]

@[cfg_eval] theorem_by cmpM8R8NoRexEffect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpM8R8NoRexEffect p len src am t) t' = _ := by lift_value [cmpM8R8NoRexEffect]

@[cfg_eval] theorem_by cmpM8R8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpM8R8NoRexEffect p len src am t) t' = _ := by lift_value [cmpM8R8NoRexEffect]

@[cfg_eval] theorem_by cmpM8R8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpM8R8NoRexEffect p len src am t) t' = _ := by lift_value [cmpM8R8NoRexEffect]

@[cfg_eval] theorem_by cmpM8R8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpM8R8NoRexEffect p len src am t) t' = _ := by lift_value [cmpM8R8NoRexEffect]

@[cfg_eval ↓] theorem cmpM8R8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 1) (cmpM8R8NoRexEffect p len src am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 1 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [cmpM8R8NoRexEffect_components])

@[cfg_eval] theorem_by cmpM8Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpM8Imm8Effect p len am imm t) t' = _ := by lift_value [cmpM8Imm8Effect]

@[cfg_eval] theorem_by cmpM8Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpM8Imm8Effect p len am imm t) t' = _ := by lift_value [cmpM8Imm8Effect]

@[cfg_eval] theorem_by cmpM8Imm8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpM8Imm8Effect p len am imm t) t' = _ := by lift_value [cmpM8Imm8Effect]

@[cfg_eval] theorem_by cmpM8Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpM8Imm8Effect p len am imm t) t' = _ := by lift_value [cmpM8Imm8Effect]

@[cfg_eval] theorem_by cmpM8Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpM8Imm8Effect p len am imm t) t' = _ := by lift_value [cmpM8Imm8Effect]

@[cfg_eval] theorem_by cmpM8Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpM8Imm8Effect p len am imm t) t' = _ := by lift_value [cmpM8Imm8Effect]

@[cfg_eval ↓] theorem cmpM8Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 1) (cmpM8Imm8Effect p len am imm) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 1 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [cmpM8Imm8Effect_components])

@[cfg_eval] theorem_by cmpMImm8Effect16_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpMImm8Effect p len 16 am imm t) t' = _ := by lift_value [cmpMImm8Effect]

@[cfg_eval] theorem_by cmpMImm8Effect16_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpMImm8Effect p len 16 am imm t) t' = _ := by lift_value [cmpMImm8Effect]

@[cfg_eval] theorem_by cmpMImm8Effect16_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpMImm8Effect p len 16 am imm t) t' = _ := by lift_value [cmpMImm8Effect]

@[cfg_eval] theorem_by cmpMImm8Effect16_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpMImm8Effect p len 16 am imm t) t' = _ := by lift_value [cmpMImm8Effect]

@[cfg_eval] theorem_by cmpMImm8Effect16_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpMImm8Effect p len 16 am imm t) t' = _ := by lift_value [cmpMImm8Effect]

@[cfg_eval] theorem_by cmpMImm8Effect16_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpMImm8Effect p len 16 am imm t) t' = _ := by lift_value [cmpMImm8Effect]

@[cfg_eval ↓] theorem cmpMImm8Effect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 2) (cmpMImm8Effect p len 16 am imm) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 2 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [cmpMImm8Effect_components])

@[cfg_eval] theorem_by cmpMImm8Effect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpMImm8Effect p len 32 am imm t) t' = _ := by lift_value [cmpMImm8Effect]

@[cfg_eval] theorem_by cmpMImm8Effect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpMImm8Effect p len 32 am imm t) t' = _ := by lift_value [cmpMImm8Effect]

@[cfg_eval] theorem_by cmpMImm8Effect32_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpMImm8Effect p len 32 am imm t) t' = _ := by lift_value [cmpMImm8Effect]

@[cfg_eval] theorem_by cmpMImm8Effect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpMImm8Effect p len 32 am imm t) t' = _ := by lift_value [cmpMImm8Effect]

@[cfg_eval] theorem_by cmpMImm8Effect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpMImm8Effect p len 32 am imm t) t' = _ := by lift_value [cmpMImm8Effect]

@[cfg_eval] theorem_by cmpMImm8Effect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpMImm8Effect p len 32 am imm t) t' = _ := by lift_value [cmpMImm8Effect]

@[cfg_eval ↓] theorem cmpMImm8Effect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 4) (cmpMImm8Effect p len 32 am imm) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 4 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [cmpMImm8Effect_components])

@[cfg_eval] theorem_by cmpMImm8Effect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpMImm8Effect p len 64 am imm t) t' = _ := by lift_value [cmpMImm8Effect]

@[cfg_eval] theorem_by cmpMImm8Effect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpMImm8Effect p len 64 am imm t) t' = _ := by lift_value [cmpMImm8Effect]

@[cfg_eval] theorem_by cmpMImm8Effect64_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpMImm8Effect p len 64 am imm t) t' = _ := by lift_value [cmpMImm8Effect]

@[cfg_eval] theorem_by cmpMImm8Effect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpMImm8Effect p len 64 am imm t) t' = _ := by lift_value [cmpMImm8Effect]

@[cfg_eval] theorem_by cmpMImm8Effect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpMImm8Effect p len 64 am imm t) t' = _ := by lift_value [cmpMImm8Effect]

@[cfg_eval] theorem_by cmpMImm8Effect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpMImm8Effect p len 64 am imm t) t' = _ := by lift_value [cmpMImm8Effect]

@[cfg_eval ↓] theorem cmpMImm8Effect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 8) (cmpMImm8Effect p len 64 am imm) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 8 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [cmpMImm8Effect_components])

@[cfg_eval] theorem_by cmpM16Imm16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpM16Imm16Effect p len am imm t) t' = _ := by lift_value [cmpM16Imm16Effect]

@[cfg_eval] theorem_by cmpM16Imm16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpM16Imm16Effect p len am imm t) t' = _ := by lift_value [cmpM16Imm16Effect]

@[cfg_eval] theorem_by cmpM16Imm16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpM16Imm16Effect p len am imm t) t' = _ := by lift_value [cmpM16Imm16Effect]

@[cfg_eval] theorem_by cmpM16Imm16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpM16Imm16Effect p len am imm t) t' = _ := by lift_value [cmpM16Imm16Effect]

@[cfg_eval] theorem_by cmpM16Imm16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpM16Imm16Effect p len am imm t) t' = _ := by lift_value [cmpM16Imm16Effect]

@[cfg_eval] theorem_by cmpM16Imm16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpM16Imm16Effect p len am imm t) t' = _ := by lift_value [cmpM16Imm16Effect]

@[cfg_eval ↓] theorem cmpM16Imm16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 2) (cmpM16Imm16Effect p len am imm) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 2 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [cmpM16Imm16Effect_components])

@[cfg_eval] theorem_by cmpMImm32Effect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpMImm32Effect p len 32 am imm t) t' = _ := by lift_value [cmpMImm32Effect]

@[cfg_eval] theorem_by cmpMImm32Effect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpMImm32Effect p len 32 am imm t) t' = _ := by lift_value [cmpMImm32Effect]

@[cfg_eval] theorem_by cmpMImm32Effect32_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpMImm32Effect p len 32 am imm t) t' = _ := by lift_value [cmpMImm32Effect]

@[cfg_eval] theorem_by cmpMImm32Effect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpMImm32Effect p len 32 am imm t) t' = _ := by lift_value [cmpMImm32Effect]

@[cfg_eval] theorem_by cmpMImm32Effect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpMImm32Effect p len 32 am imm t) t' = _ := by lift_value [cmpMImm32Effect]

@[cfg_eval] theorem_by cmpMImm32Effect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpMImm32Effect p len 32 am imm t) t' = _ := by lift_value [cmpMImm32Effect]

@[cfg_eval ↓] theorem cmpMImm32Effect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 4) (cmpMImm32Effect p len 32 am imm) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 4 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [cmpMImm32Effect_components])

@[cfg_eval] theorem_by cmpMImm32Effect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpMImm32Effect p len 64 am imm t) t' = _ := by lift_value [cmpMImm32Effect]

@[cfg_eval] theorem_by cmpMImm32Effect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpMImm32Effect p len 64 am imm t) t' = _ := by lift_value [cmpMImm32Effect]

@[cfg_eval] theorem_by cmpMImm32Effect64_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpMImm32Effect p len 64 am imm t) t' = _ := by lift_value [cmpMImm32Effect]

@[cfg_eval] theorem_by cmpMImm32Effect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpMImm32Effect p len 64 am imm t) t' = _ := by lift_value [cmpMImm32Effect]

@[cfg_eval] theorem_by cmpMImm32Effect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpMImm32Effect p len 64 am imm t) t' = _ := by lift_value [cmpMImm32Effect]

@[cfg_eval] theorem_by cmpMImm32Effect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpMImm32Effect p len 64 am imm t) t' = _ := by lift_value [cmpMImm32Effect]

@[cfg_eval ↓] theorem cmpMImm32Effect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 8) (cmpMImm32Effect p len 64 am imm) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 8 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [cmpMImm32Effect_components])

end X86Proofs.Lift
