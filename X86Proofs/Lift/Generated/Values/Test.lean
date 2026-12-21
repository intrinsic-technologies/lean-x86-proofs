import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Test.Generated.AccImm32.Triple
import X86Proofs.Instructions.Test.Generated.AccImm8.Triple
import X86Proofs.Instructions.Test.Generated.Imm32.Triple
import X86Proofs.Instructions.Test.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Test.Generated.M8R8.Triple
import X86Proofs.Instructions.Test.Generated.MImm32.Triple
import X86Proofs.Instructions.Test.Generated.MR.Triple
import X86Proofs.Instructions.Test.Generated.R8.Triple
import X86Proofs.Instructions.Test.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by testR16R16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (testR16R16Effect p len dst src t) t' = _ := by lift_value [testR16R16Effect]

@[cfg_eval] theorem_by testR16R16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (testR16R16Effect p len dst src t) t' = _ := by lift_value [testR16R16Effect]

@[cfg_eval] theorem_by testR16R16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (testR16R16Effect p len dst src t) t' = _ := by lift_value [testR16R16Effect]

@[cfg_eval] theorem_by testR16R16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (testR16R16Effect p len dst src t) t' = _ := by lift_value [testR16R16Effect]

@[cfg_eval] theorem_by testR16R16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (testR16R16Effect p len dst src t) t' = _ := by lift_value [testR16R16Effect]

@[cfg_eval] theorem testR16R16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (testR16R16Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [testR16R16Effect_components])

@[cfg_eval] theorem_by testR32R32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (testR32R32Effect p len dst src t) t' = _ := by lift_value [testR32R32Effect]

@[cfg_eval] theorem_by testR32R32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (testR32R32Effect p len dst src t) t' = _ := by lift_value [testR32R32Effect]

@[cfg_eval] theorem_by testR32R32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (testR32R32Effect p len dst src t) t' = _ := by lift_value [testR32R32Effect]

@[cfg_eval] theorem_by testR32R32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (testR32R32Effect p len dst src t) t' = _ := by lift_value [testR32R32Effect]

@[cfg_eval] theorem_by testR32R32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (testR32R32Effect p len dst src t) t' = _ := by lift_value [testR32R32Effect]

@[cfg_eval] theorem testR32R32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (testR32R32Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [testR32R32Effect_components])

@[cfg_eval] theorem_by testR64R64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (testR64R64Effect p dst src t) t' = _ := by lift_value [testR64R64Effect]

@[cfg_eval] theorem_by testR64R64Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (testR64R64Effect p dst src t) t' = _ := by lift_value [testR64R64Effect]

@[cfg_eval] theorem_by testR64R64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (testR64R64Effect p dst src t) t' = _ := by lift_value [testR64R64Effect]

@[cfg_eval] theorem_by testR64R64Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (testR64R64Effect p dst src t) t' = _ := by lift_value [testR64R64Effect]

@[cfg_eval] theorem_by testR64R64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (testR64R64Effect p dst src t) t' = _ := by lift_value [testR64R64Effect]

@[cfg_eval] theorem testR64R64Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (testR64R64Effect p dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [testR64R64Effect_components])

@[cfg_eval] theorem_by testR8R8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (testR8R8Effect p len dst src t) t' = _ := by lift_value [testR8R8Effect]

@[cfg_eval] theorem_by testR8R8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (testR8R8Effect p len dst src t) t' = _ := by lift_value [testR8R8Effect]

@[cfg_eval] theorem_by testR8R8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (testR8R8Effect p len dst src t) t' = _ := by lift_value [testR8R8Effect]

@[cfg_eval] theorem_by testR8R8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (testR8R8Effect p len dst src t) t' = _ := by lift_value [testR8R8Effect]

@[cfg_eval] theorem_by testR8R8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (testR8R8Effect p len dst src t) t' = _ := by lift_value [testR8R8Effect]

@[cfg_eval] theorem testR8R8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (testR8R8Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [testR8R8Effect_components])

@[cfg_eval] theorem_by testR8R8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (testR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [testR8R8NoRexEffect]

@[cfg_eval] theorem_by testR8R8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (testR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [testR8R8NoRexEffect]

@[cfg_eval] theorem_by testR8R8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (testR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [testR8R8NoRexEffect]

@[cfg_eval] theorem_by testR8R8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (testR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [testR8R8NoRexEffect]

@[cfg_eval] theorem_by testR8R8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (testR8R8NoRexEffect p len dst src t) t' = _ := by lift_value [testR8R8NoRexEffect]

@[cfg_eval] theorem testR8R8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (testR8R8NoRexEffect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [testR8R8NoRexEffect_components])

@[cfg_eval] theorem_by testR16Imm16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (testR16Imm16Effect p len dst imm t) t' = _ := by lift_value [testR16Imm16Effect]

@[cfg_eval] theorem_by testR16Imm16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (testR16Imm16Effect p len dst imm t) t' = _ := by lift_value [testR16Imm16Effect]

@[cfg_eval] theorem_by testR16Imm16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (testR16Imm16Effect p len dst imm t) t' = _ := by lift_value [testR16Imm16Effect]

@[cfg_eval] theorem_by testR16Imm16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (testR16Imm16Effect p len dst imm t) t' = _ := by lift_value [testR16Imm16Effect]

@[cfg_eval] theorem_by testR16Imm16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (testR16Imm16Effect p len dst imm t) t' = _ := by lift_value [testR16Imm16Effect]

@[cfg_eval] theorem testR16Imm16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (testR16Imm16Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [testR16Imm16Effect_components])

@[cfg_eval] theorem_by testR32Imm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (testR32Imm32Effect p len dst imm t) t' = _ := by lift_value [testR32Imm32Effect]

@[cfg_eval] theorem_by testR32Imm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (testR32Imm32Effect p len dst imm t) t' = _ := by lift_value [testR32Imm32Effect]

@[cfg_eval] theorem_by testR32Imm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (testR32Imm32Effect p len dst imm t) t' = _ := by lift_value [testR32Imm32Effect]

@[cfg_eval] theorem_by testR32Imm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (testR32Imm32Effect p len dst imm t) t' = _ := by lift_value [testR32Imm32Effect]

@[cfg_eval] theorem_by testR32Imm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (testR32Imm32Effect p len dst imm t) t' = _ := by lift_value [testR32Imm32Effect]

@[cfg_eval] theorem testR32Imm32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (testR32Imm32Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [testR32Imm32Effect_components])

@[cfg_eval] theorem_by testR64Imm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (testR64Imm32Effect p dst imm t) t' = _ := by lift_value [testR64Imm32Effect]

@[cfg_eval] theorem_by testR64Imm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (testR64Imm32Effect p dst imm t) t' = _ := by lift_value [testR64Imm32Effect]

@[cfg_eval] theorem_by testR64Imm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (testR64Imm32Effect p dst imm t) t' = _ := by lift_value [testR64Imm32Effect]

@[cfg_eval] theorem_by testR64Imm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (testR64Imm32Effect p dst imm t) t' = _ := by lift_value [testR64Imm32Effect]

@[cfg_eval] theorem_by testR64Imm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (testR64Imm32Effect p dst imm t) t' = _ := by lift_value [testR64Imm32Effect]

@[cfg_eval] theorem testR64Imm32Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (testR64Imm32Effect p dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [testR64Imm32Effect_components])

@[cfg_eval] theorem_by testR8Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (testR8Imm8Effect p dst imm t) t' = _ := by lift_value [testR8Imm8Effect]

@[cfg_eval] theorem_by testR8Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (testR8Imm8Effect p dst imm t) t' = _ := by lift_value [testR8Imm8Effect]

@[cfg_eval] theorem_by testR8Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (testR8Imm8Effect p dst imm t) t' = _ := by lift_value [testR8Imm8Effect]

@[cfg_eval] theorem_by testR8Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (testR8Imm8Effect p dst imm t) t' = _ := by lift_value [testR8Imm8Effect]

@[cfg_eval] theorem_by testR8Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (testR8Imm8Effect p dst imm t) t' = _ := by lift_value [testR8Imm8Effect]

@[cfg_eval] theorem testR8Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (testR8Imm8Effect p dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [testR8Imm8Effect_components])

@[cfg_eval] theorem_by testR8Imm8LowEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (testR8Imm8LowEffect p dst imm t) t' = _ := by lift_value [testR8Imm8LowEffect]

@[cfg_eval] theorem_by testR8Imm8LowEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (testR8Imm8LowEffect p dst imm t) t' = _ := by lift_value [testR8Imm8LowEffect]

@[cfg_eval] theorem_by testR8Imm8LowEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (testR8Imm8LowEffect p dst imm t) t' = _ := by lift_value [testR8Imm8LowEffect]

@[cfg_eval] theorem_by testR8Imm8LowEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (testR8Imm8LowEffect p dst imm t) t' = _ := by lift_value [testR8Imm8LowEffect]

@[cfg_eval] theorem_by testR8Imm8LowEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (testR8Imm8LowEffect p dst imm t) t' = _ := by lift_value [testR8Imm8LowEffect]

@[cfg_eval] theorem testR8Imm8LowEffect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (testR8Imm8LowEffect p dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [testR8Imm8LowEffect_components])

@[cfg_eval] theorem_by testR8Imm8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (testR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [testR8Imm8NoRexEffect]

@[cfg_eval] theorem_by testR8Imm8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (testR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [testR8Imm8NoRexEffect]

@[cfg_eval] theorem_by testR8Imm8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (testR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [testR8Imm8NoRexEffect]

@[cfg_eval] theorem_by testR8Imm8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (testR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [testR8Imm8NoRexEffect]

@[cfg_eval] theorem_by testR8Imm8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (testR8Imm8NoRexEffect p len dst imm t) t' = _ := by lift_value [testR8Imm8NoRexEffect]

@[cfg_eval] theorem testR8Imm8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (testR8Imm8NoRexEffect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [testR8Imm8NoRexEffect_components])

@[cfg_eval] theorem_by testAlImm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (testAlImm8Effect p imm t) t' = _ := by lift_value [testAlImm8Effect]

@[cfg_eval] theorem_by testAlImm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (testAlImm8Effect p imm t) t' = _ := by lift_value [testAlImm8Effect]

@[cfg_eval] theorem_by testAlImm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (testAlImm8Effect p imm t) t' = _ := by lift_value [testAlImm8Effect]

@[cfg_eval] theorem_by testAlImm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (testAlImm8Effect p imm t) t' = _ := by lift_value [testAlImm8Effect]

@[cfg_eval] theorem_by testAlImm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (testAlImm8Effect p imm t) t' = _ := by lift_value [testAlImm8Effect]

@[cfg_eval] theorem testAlImm8Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (testAlImm8Effect p imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [testAlImm8Effect_components])

@[cfg_eval] theorem_by testAxImm16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (testAxImm16Effect p imm t) t' = _ := by lift_value [testAxImm16Effect]

@[cfg_eval] theorem_by testAxImm16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (testAxImm16Effect p imm t) t' = _ := by lift_value [testAxImm16Effect]

@[cfg_eval] theorem_by testAxImm16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (testAxImm16Effect p imm t) t' = _ := by lift_value [testAxImm16Effect]

@[cfg_eval] theorem_by testAxImm16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (testAxImm16Effect p imm t) t' = _ := by lift_value [testAxImm16Effect]

@[cfg_eval] theorem_by testAxImm16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (testAxImm16Effect p imm t) t' = _ := by lift_value [testAxImm16Effect]

@[cfg_eval] theorem testAxImm16Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 16) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (testAxImm16Effect p imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [testAxImm16Effect_components])

@[cfg_eval] theorem_by testEaxImm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (testEaxImm32Effect p imm t) t' = _ := by lift_value [testEaxImm32Effect]

@[cfg_eval] theorem_by testEaxImm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (testEaxImm32Effect p imm t) t' = _ := by lift_value [testEaxImm32Effect]

@[cfg_eval] theorem_by testEaxImm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (testEaxImm32Effect p imm t) t' = _ := by lift_value [testEaxImm32Effect]

@[cfg_eval] theorem_by testEaxImm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (testEaxImm32Effect p imm t) t' = _ := by lift_value [testEaxImm32Effect]

@[cfg_eval] theorem_by testEaxImm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (testEaxImm32Effect p imm t) t' = _ := by lift_value [testEaxImm32Effect]

@[cfg_eval] theorem testEaxImm32Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (testEaxImm32Effect p imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [testEaxImm32Effect_components])

@[cfg_eval] theorem_by testRaxImm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (testRaxImm32Effect p imm t) t' = _ := by lift_value [testRaxImm32Effect]

@[cfg_eval] theorem_by testRaxImm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (testRaxImm32Effect p imm t) t' = _ := by lift_value [testRaxImm32Effect]

@[cfg_eval] theorem_by testRaxImm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (testRaxImm32Effect p imm t) t' = _ := by lift_value [testRaxImm32Effect]

@[cfg_eval] theorem_by testRaxImm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (testRaxImm32Effect p imm t) t' = _ := by lift_value [testRaxImm32Effect]

@[cfg_eval] theorem_by testRaxImm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (testRaxImm32Effect p imm t) t' = _ := by lift_value [testRaxImm32Effect]

@[cfg_eval] theorem testRaxImm32Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (testRaxImm32Effect p imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [testRaxImm32Effect_components])

@[cfg_eval] theorem_by testMREffect16_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (testMREffect p len 16 src am t) t' = _ := by lift_value [testMREffect]

@[cfg_eval] theorem_by testMREffect16_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (testMREffect p len 16 src am t) t' = _ := by lift_value [testMREffect]

@[cfg_eval] theorem_by testMREffect16_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (testMREffect p len 16 src am t) t' = _ := by lift_value [testMREffect]

@[cfg_eval] theorem_by testMREffect16_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (testMREffect p len 16 src am t) t' = _ := by lift_value [testMREffect]

@[cfg_eval] theorem_by testMREffect16_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (testMREffect p len 16 src am t) t' = _ := by lift_value [testMREffect]

@[cfg_eval ↓] theorem testMREffect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 2) (testMREffect p len 16 src am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 2 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [testMREffect_components])

@[cfg_eval] theorem_by testMREffect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (testMREffect p len 32 src am t) t' = _ := by lift_value [testMREffect]

@[cfg_eval] theorem_by testMREffect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (testMREffect p len 32 src am t) t' = _ := by lift_value [testMREffect]

@[cfg_eval] theorem_by testMREffect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (testMREffect p len 32 src am t) t' = _ := by lift_value [testMREffect]

@[cfg_eval] theorem_by testMREffect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (testMREffect p len 32 src am t) t' = _ := by lift_value [testMREffect]

@[cfg_eval] theorem_by testMREffect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (testMREffect p len 32 src am t) t' = _ := by lift_value [testMREffect]

@[cfg_eval ↓] theorem testMREffect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 4) (testMREffect p len 32 src am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 4 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [testMREffect_components])

@[cfg_eval] theorem_by testMREffect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (testMREffect p len 64 src am t) t' = _ := by lift_value [testMREffect]

@[cfg_eval] theorem_by testMREffect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (testMREffect p len 64 src am t) t' = _ := by lift_value [testMREffect]

@[cfg_eval] theorem_by testMREffect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (testMREffect p len 64 src am t) t' = _ := by lift_value [testMREffect]

@[cfg_eval] theorem_by testMREffect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (testMREffect p len 64 src am t) t' = _ := by lift_value [testMREffect]

@[cfg_eval] theorem_by testMREffect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (testMREffect p len 64 src am t) t' = _ := by lift_value [testMREffect]

@[cfg_eval ↓] theorem testMREffect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 8) (testMREffect p len 64 src am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 8 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [testMREffect_components])

@[cfg_eval] theorem_by testMREffect8_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (testMREffect p len 8 src am t) t' = _ := by lift_value [testMREffect]

@[cfg_eval] theorem_by testMREffect8_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (testMREffect p len 8 src am t) t' = _ := by lift_value [testMREffect]

@[cfg_eval] theorem_by testMREffect8_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (testMREffect p len 8 src am t) t' = _ := by lift_value [testMREffect]

@[cfg_eval] theorem_by testMREffect8_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (testMREffect p len 8 src am t) t' = _ := by lift_value [testMREffect]

@[cfg_eval] theorem_by testMREffect8_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (testMREffect p len 8 src am t) t' = _ := by lift_value [testMREffect]

@[cfg_eval ↓] theorem testMREffect8_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 1) (testMREffect p len 8 src am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 1 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [testMREffect_components])

@[cfg_eval] theorem_by testM8R8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (testM8R8NoRexEffect p len src am t) t' = _ := by lift_value [testM8R8NoRexEffect]

@[cfg_eval] theorem_by testM8R8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (testM8R8NoRexEffect p len src am t) t' = _ := by lift_value [testM8R8NoRexEffect]

@[cfg_eval] theorem_by testM8R8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (testM8R8NoRexEffect p len src am t) t' = _ := by lift_value [testM8R8NoRexEffect]

@[cfg_eval] theorem_by testM8R8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (testM8R8NoRexEffect p len src am t) t' = _ := by lift_value [testM8R8NoRexEffect]

@[cfg_eval] theorem_by testM8R8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (testM8R8NoRexEffect p len src am t) t' = _ := by lift_value [testM8R8NoRexEffect]

@[cfg_eval ↓] theorem testM8R8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 1) (testM8R8NoRexEffect p len src am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 1 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [testM8R8NoRexEffect_components])

@[cfg_eval] theorem_by testM8Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (testM8Imm8Effect p len am imm t) t' = _ := by lift_value [testM8Imm8Effect]

@[cfg_eval] theorem_by testM8Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (testM8Imm8Effect p len am imm t) t' = _ := by lift_value [testM8Imm8Effect]

@[cfg_eval] theorem_by testM8Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (testM8Imm8Effect p len am imm t) t' = _ := by lift_value [testM8Imm8Effect]

@[cfg_eval] theorem_by testM8Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (testM8Imm8Effect p len am imm t) t' = _ := by lift_value [testM8Imm8Effect]

@[cfg_eval] theorem_by testM8Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (testM8Imm8Effect p len am imm t) t' = _ := by lift_value [testM8Imm8Effect]

@[cfg_eval ↓] theorem testM8Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 1) (testM8Imm8Effect p len am imm) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 1 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [testM8Imm8Effect_components])

@[cfg_eval] theorem_by testM16Imm16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (testM16Imm16Effect p len am imm t) t' = _ := by lift_value [testM16Imm16Effect]

@[cfg_eval] theorem_by testM16Imm16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (testM16Imm16Effect p len am imm t) t' = _ := by lift_value [testM16Imm16Effect]

@[cfg_eval] theorem_by testM16Imm16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (testM16Imm16Effect p len am imm t) t' = _ := by lift_value [testM16Imm16Effect]

@[cfg_eval] theorem_by testM16Imm16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (testM16Imm16Effect p len am imm t) t' = _ := by lift_value [testM16Imm16Effect]

@[cfg_eval] theorem_by testM16Imm16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (testM16Imm16Effect p len am imm t) t' = _ := by lift_value [testM16Imm16Effect]

@[cfg_eval ↓] theorem testM16Imm16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 2) (testM16Imm16Effect p len am imm) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 2 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [testM16Imm16Effect_components])

@[cfg_eval] theorem_by testMImm32Effect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (testMImm32Effect p len 32 am imm t) t' = _ := by lift_value [testMImm32Effect]

@[cfg_eval] theorem_by testMImm32Effect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (testMImm32Effect p len 32 am imm t) t' = _ := by lift_value [testMImm32Effect]

@[cfg_eval] theorem_by testMImm32Effect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (testMImm32Effect p len 32 am imm t) t' = _ := by lift_value [testMImm32Effect]

@[cfg_eval] theorem_by testMImm32Effect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (testMImm32Effect p len 32 am imm t) t' = _ := by lift_value [testMImm32Effect]

@[cfg_eval] theorem_by testMImm32Effect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (testMImm32Effect p len 32 am imm t) t' = _ := by lift_value [testMImm32Effect]

@[cfg_eval ↓] theorem testMImm32Effect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 4) (testMImm32Effect p len 32 am imm) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 4 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [testMImm32Effect_components])

@[cfg_eval] theorem_by testMImm32Effect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (testMImm32Effect p len 64 am imm t) t' = _ := by lift_value [testMImm32Effect]

@[cfg_eval] theorem_by testMImm32Effect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (testMImm32Effect p len 64 am imm t) t' = _ := by lift_value [testMImm32Effect]

@[cfg_eval] theorem_by testMImm32Effect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (testMImm32Effect p len 64 am imm t) t' = _ := by lift_value [testMImm32Effect]

@[cfg_eval] theorem_by testMImm32Effect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (testMImm32Effect p len 64 am imm t) t' = _ := by lift_value [testMImm32Effect]

@[cfg_eval] theorem_by testMImm32Effect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (testMImm32Effect p len 64 am imm t) t' = _ := by lift_value [testMImm32Effect]

@[cfg_eval ↓] theorem testMImm32Effect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 8) (testMImm32Effect p len 64 am imm) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 8 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [testMImm32Effect_components])

end X86Proofs.Lift
