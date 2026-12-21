import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Xchg.Generated.Acc.Triple
import X86Proofs.Instructions.Xchg.Generated.R8.Triple
import X86Proofs.Instructions.Xchg.Generated.RR.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by xchgR16R16Effect_src {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr src)).value (xchgR16R16Effect p len dst src t) t' = _ := by lift_value [xchgR16R16Effect]

@[cfg_eval] theorem_by xchgR16R16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (xchgR16R16Effect p len dst src t) t' = _ := by lift_value [xchgR16R16Effect]

@[cfg_eval] theorem xchgR16R16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (xchgR16R16Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [xchgR16R16Effect_components])

@[cfg_eval] theorem_by xchgR32R32Effect_src {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr src)).value (xchgR32R32Effect p len dst src t) t' = _ := by lift_value [xchgR32R32Effect]

@[cfg_eval] theorem_by xchgR32R32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (xchgR32R32Effect p len dst src t) t' = _ := by lift_value [xchgR32R32Effect]

@[cfg_eval] theorem xchgR32R32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (xchgR32R32Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [xchgR32R32Effect_components])

@[cfg_eval] theorem_by xchgR64R64Effect_src {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr src)).value (xchgR64R64Effect p len dst src t) t' = _ := by lift_value [xchgR64R64Effect]

@[cfg_eval] theorem_by xchgR64R64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (xchgR64R64Effect p len dst src t) t' = _ := by lift_value [xchgR64R64Effect]

@[cfg_eval] theorem xchgR64R64Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (xchgR64R64Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [xchgR64R64Effect_components])

@[cfg_eval] theorem_by xchgR8R8Effect_src {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr src)).value (xchgR8R8Effect p len dst src t) t' = _ := by lift_value [xchgR8R8Effect]

@[cfg_eval] theorem_by xchgR8R8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (xchgR8R8Effect p len dst src t) t' = _ := by lift_value [xchgR8R8Effect]

@[cfg_eval] theorem xchgR8R8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (xchgR8R8Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [xchgR8R8Effect_components])

@[cfg_eval] theorem_by xchgR8R8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (xchgR8R8NoRexEffect p len 0 src t) t' = _ := by lift_value [xchgR8R8NoRexEffect, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by xchgR8R8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (xchgR8R8NoRexEffect p len 1 src t) t' = _ := by lift_value [xchgR8R8NoRexEffect, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by xchgR8R8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (xchgR8R8NoRexEffect p len 2 src t) t' = _ := by lift_value [xchgR8R8NoRexEffect, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by xchgR8R8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (xchgR8R8NoRexEffect p len 3 src t) t' = _ := by lift_value [xchgR8R8NoRexEffect, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by xchgR8R8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (xchgR8R8NoRexEffect p len 4 src t) t' = _ := by lift_value [xchgR8R8NoRexEffect, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by xchgR8R8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (xchgR8R8NoRexEffect p len 5 src t) t' = _ := by lift_value [xchgR8R8NoRexEffect, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by xchgR8R8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (xchgR8R8NoRexEffect p len 6 src t) t' = _ := by lift_value [xchgR8R8NoRexEffect, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by xchgR8R8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (xchgR8R8NoRexEffect p len 7 src t) t' = _ := by lift_value [xchgR8R8NoRexEffect, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem_by xchgR8R8NoRexEffect_src0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (xchgR8R8NoRexEffect p len dst 0 t) t' = _ := by lift_value [xchgR8R8NoRexEffect, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by xchgR8R8NoRexEffect_src1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (xchgR8R8NoRexEffect p len dst 1 t) t' = _ := by lift_value [xchgR8R8NoRexEffect, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by xchgR8R8NoRexEffect_src2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (xchgR8R8NoRexEffect p len dst 2 t) t' = _ := by lift_value [xchgR8R8NoRexEffect, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by xchgR8R8NoRexEffect_src3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (xchgR8R8NoRexEffect p len dst 3 t) t' = _ := by lift_value [xchgR8R8NoRexEffect, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by xchgR8R8NoRexEffect_src4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (xchgR8R8NoRexEffect p len dst 4 t) t' = _ := by lift_value [xchgR8R8NoRexEffect, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by xchgR8R8NoRexEffect_src5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (xchgR8R8NoRexEffect p len dst 5 t) t' = _ := by lift_value [xchgR8R8NoRexEffect, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by xchgR8R8NoRexEffect_src6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (xchgR8R8NoRexEffect p len dst 6 t) t' = _ := by lift_value [xchgR8R8NoRexEffect, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by xchgR8R8NoRexEffect_src7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (xchgR8R8NoRexEffect p len dst 7 t) t' = _ := by lift_value [xchgR8R8NoRexEffect, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem xchgR8R8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (xchgR8R8NoRexEffect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [xchgR8R8NoRexEffect_components])

@[cfg_eval] theorem_by xchgR16AxEffect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (r : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (xchgR16AxEffect p len r t) t' = _ := by lift_value [xchgR16AxEffect]

@[cfg_eval] theorem_by xchgR16AxEffect_r {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (r : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr r)).value (xchgR16AxEffect p len r t) t' = _ := by lift_value [xchgR16AxEffect]

@[cfg_eval] theorem xchgR16AxEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (r : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (xchgR16AxEffect p len r) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [xchgR16AxEffect_components])

@[cfg_eval] theorem_by xchgR32EaxEffect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (r : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (xchgR32EaxEffect p len r t) t' = _ := by lift_value [xchgR32EaxEffect]

@[cfg_eval] theorem_by xchgR32EaxEffect_r {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (r : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr r)).value (xchgR32EaxEffect p len r t) t' = _ := by lift_value [xchgR32EaxEffect]

@[cfg_eval] theorem xchgR32EaxEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (r : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (xchgR32EaxEffect p len r) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [xchgR32EaxEffect_components])

@[cfg_eval] theorem_by xchgR64RaxEffect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (r : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (xchgR64RaxEffect p len r t) t' = _ := by lift_value [xchgR64RaxEffect]

@[cfg_eval] theorem_by xchgR64RaxEffect_r {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (r : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr r)).value (xchgR64RaxEffect p len r t) t' = _ := by lift_value [xchgR64RaxEffect]

@[cfg_eval] theorem xchgR64RaxEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (r : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (xchgR64RaxEffect p len r) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [xchgR64RaxEffect_components])

end X86Proofs.Lift
