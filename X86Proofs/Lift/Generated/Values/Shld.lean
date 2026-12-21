import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Shld.Generated.MRCl.Triple
import X86Proofs.Instructions.Shld.Generated.MRImm8.Triple
import X86Proofs.Instructions.Shld.Generated.RRCl.Triple
import X86Proofs.Instructions.Shld.Generated.RRImm8.Triple
import X86Proofs.Instructions.Shld.Operation

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by shldR16R16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (shldR16R16Effect p len dst src c t) t' = _ := by lift_value [shldR16R16Effect, shldFlags]

@[cfg_eval] theorem_by shldR16R16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (shldR16R16Effect p len dst src c t) t' = _ := by lift_value [shldR16R16Effect, shldFlags]

@[cfg_eval] theorem_by shldR16R16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (shldR16R16Effect p len dst src c t) t' = _ := by lift_value [shldR16R16Effect, shldFlags]

@[cfg_eval] theorem_by shldR16R16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (shldR16R16Effect p len dst src c t) t' = _ := by lift_value [shldR16R16Effect, shldFlags]

@[cfg_eval] theorem_by shldR16R16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (shldR16R16Effect p len dst src c t) t' = _ := by lift_value [shldR16R16Effect, shldFlags]

@[cfg_eval] theorem_by shldR16R16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (shldR16R16Effect p len dst src c t) t' = _ := by lift_value [shldR16R16Effect, shldFlags]

@[cfg_eval] theorem_by shldR16R16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (shldR16R16Effect p len dst src c t) t' = _ := by lift_value [shldR16R16Effect, shldFlags]

@[cfg_eval] theorem shldR16R16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (shldR16R16Effect p len dst src c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [shldR16R16Effect_components])

@[cfg_eval] theorem_by shldR32R32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (shldR32R32Effect p len dst src c t) t' = _ := by lift_value [shldR32R32Effect, shldFlags]

@[cfg_eval] theorem_by shldR32R32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (shldR32R32Effect p len dst src c t) t' = _ := by lift_value [shldR32R32Effect, shldFlags]

@[cfg_eval] theorem_by shldR32R32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (shldR32R32Effect p len dst src c t) t' = _ := by lift_value [shldR32R32Effect, shldFlags]

@[cfg_eval] theorem_by shldR32R32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (shldR32R32Effect p len dst src c t) t' = _ := by lift_value [shldR32R32Effect, shldFlags]

@[cfg_eval] theorem_by shldR32R32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (shldR32R32Effect p len dst src c t) t' = _ := by lift_value [shldR32R32Effect, shldFlags]

@[cfg_eval] theorem_by shldR32R32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (shldR32R32Effect p len dst src c t) t' = _ := by lift_value [shldR32R32Effect, shldFlags]

@[cfg_eval] theorem_by shldR32R32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (shldR32R32Effect p len dst src c t) t' = _ := by lift_value [shldR32R32Effect, shldFlags]

@[cfg_eval] theorem shldR32R32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (shldR32R32Effect p len dst src c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [shldR32R32Effect_components])

@[cfg_eval] theorem_by shldR64R64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (shldR64R64Effect p len dst src c t) t' = _ := by lift_value [shldR64R64Effect, shldFlags]

@[cfg_eval] theorem_by shldR64R64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (shldR64R64Effect p len dst src c t) t' = _ := by lift_value [shldR64R64Effect, shldFlags]

@[cfg_eval] theorem_by shldR64R64Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (shldR64R64Effect p len dst src c t) t' = _ := by lift_value [shldR64R64Effect, shldFlags]

@[cfg_eval] theorem_by shldR64R64Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (shldR64R64Effect p len dst src c t) t' = _ := by lift_value [shldR64R64Effect, shldFlags]

@[cfg_eval] theorem_by shldR64R64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (shldR64R64Effect p len dst src c t) t' = _ := by lift_value [shldR64R64Effect, shldFlags]

@[cfg_eval] theorem_by shldR64R64Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (shldR64R64Effect p len dst src c t) t' = _ := by lift_value [shldR64R64Effect, shldFlags]

@[cfg_eval] theorem_by shldR64R64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (shldR64R64Effect p len dst src c t) t' = _ := by lift_value [shldR64R64Effect, shldFlags]

@[cfg_eval] theorem shldR64R64Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (shldR64R64Effect p len dst src c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [shldR64R64Effect_components])

@[cfg_eval] theorem_by shldR32R32ClEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (shldR32R32ClEffect p len dst src t) t' = _ := by lift_value [shldR32R32ClEffect, shldR32R32Effect, shldFlags]

@[cfg_eval] theorem shldR32R32ClEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (shldR32R32ClEffect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [shldR32R32ClEffect_components])

@[cfg_eval] theorem_by shldR64R64ClEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (shldR64R64ClEffect p len dst src t) t' = _ := by lift_value [shldR64R64ClEffect, shldR64R64Effect, shldFlags]

@[cfg_eval] theorem shldR64R64ClEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (shldR64R64ClEffect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [shldR64R64ClEffect_components])

@[cfg_eval] theorem_by shldM16R16Effect_CF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .CF).value (shldM16R16Effect p len am src c t) t' = _ := by lift_value [shldM16R16Effect, shldFlags]

@[cfg_eval] theorem_by shldM16R16Effect_PF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .PF).value (shldM16R16Effect p len am src c t) t' = _ := by lift_value [shldM16R16Effect, shldFlags]

@[cfg_eval] theorem_by shldM16R16Effect_AF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .AF).value (shldM16R16Effect p len am src c t) t' = _ := by lift_value [shldM16R16Effect, shldFlags]

@[cfg_eval] theorem_by shldM16R16Effect_ZF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .ZF).value (shldM16R16Effect p len am src c t) t' = _ := by lift_value [shldM16R16Effect, shldFlags]

@[cfg_eval] theorem_by shldM16R16Effect_SF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .SF).value (shldM16R16Effect p len am src c t) t' = _ := by lift_value [shldM16R16Effect, shldFlags]

@[cfg_eval] theorem_by shldM16R16Effect_OF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .OF).value (shldM16R16Effect p len am src c t) t' = _ := by lift_value [shldM16R16Effect, shldFlags]

@[cfg_eval ↓] theorem_by shldM16R16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (shldM16R16Effect p len am src c) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [shldM16R16Effect, shldFlags]
  · simp only [shldM16R16Effect_components]; rfl

@[cfg_eval] theorem_by shldM32R32Effect_CF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .CF).value (shldM32R32Effect p len am src c t) t' = _ := by lift_value [shldM32R32Effect, shldFlags]

@[cfg_eval] theorem_by shldM32R32Effect_PF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .PF).value (shldM32R32Effect p len am src c t) t' = _ := by lift_value [shldM32R32Effect, shldFlags]

@[cfg_eval] theorem_by shldM32R32Effect_AF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .AF).value (shldM32R32Effect p len am src c t) t' = _ := by lift_value [shldM32R32Effect, shldFlags]

@[cfg_eval] theorem_by shldM32R32Effect_ZF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .ZF).value (shldM32R32Effect p len am src c t) t' = _ := by lift_value [shldM32R32Effect, shldFlags]

@[cfg_eval] theorem_by shldM32R32Effect_SF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .SF).value (shldM32R32Effect p len am src c t) t' = _ := by lift_value [shldM32R32Effect, shldFlags]

@[cfg_eval] theorem_by shldM32R32Effect_OF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .OF).value (shldM32R32Effect p len am src c t) t' = _ := by lift_value [shldM32R32Effect, shldFlags]

@[cfg_eval ↓] theorem_by shldM32R32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (shldM32R32Effect p len am src c) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [shldM32R32Effect, shldFlags]
  · simp only [shldM32R32Effect_components]; rfl

@[cfg_eval] theorem_by shldM64R64Effect_CF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .CF).value (shldM64R64Effect p len am src c t) t' = _ := by lift_value [shldM64R64Effect, shldFlags]

@[cfg_eval] theorem_by shldM64R64Effect_PF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .PF).value (shldM64R64Effect p len am src c t) t' = _ := by lift_value [shldM64R64Effect, shldFlags]

@[cfg_eval] theorem_by shldM64R64Effect_AF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .AF).value (shldM64R64Effect p len am src c t) t' = _ := by lift_value [shldM64R64Effect, shldFlags]

@[cfg_eval] theorem_by shldM64R64Effect_ZF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .ZF).value (shldM64R64Effect p len am src c t) t' = _ := by lift_value [shldM64R64Effect, shldFlags]

@[cfg_eval] theorem_by shldM64R64Effect_SF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .SF).value (shldM64R64Effect p len am src c t) t' = _ := by lift_value [shldM64R64Effect, shldFlags]

@[cfg_eval] theorem_by shldM64R64Effect_OF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .OF).value (shldM64R64Effect p len am src c t) t' = _ := by lift_value [shldM64R64Effect, shldFlags]

@[cfg_eval ↓] theorem_by shldM64R64Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (shldM64R64Effect p len am src c) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [shldM64R64Effect, shldFlags]
  · simp only [shldM64R64Effect_components]; rfl

@[cfg_eval ↓] theorem_by shldM32R32ClEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (shldM32R32ClEffect p len am src) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [shldM32R32ClEffect, shldM32R32Effect, shldFlags]
  · simp only [shldM32R32ClEffect_components]; rfl

@[cfg_eval ↓] theorem_by shldM64R64ClEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (shldM64R64ClEffect p len am src) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [shldM64R64ClEffect, shldM64R64Effect, shldFlags]
  · simp only [shldM64R64ClEffect_components]; rfl

end X86Proofs.Lift
