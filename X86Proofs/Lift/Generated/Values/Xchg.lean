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
