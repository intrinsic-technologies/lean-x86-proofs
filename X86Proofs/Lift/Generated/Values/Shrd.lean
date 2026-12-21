import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Shrd.Generated.MRCl.Triple
import X86Proofs.Instructions.Shrd.Generated.MRImm8.Triple
import X86Proofs.Instructions.Shrd.Generated.RRCl.Triple
import X86Proofs.Instructions.Shrd.Generated.RRImm8.Triple
import X86Proofs.Instructions.Shrd.Operation

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by shrdR16R16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (shrdR16R16Effect p len dst src c t) t' = _ := by lift_value [shrdR16R16Effect, shrdFlags]

@[cfg_eval] theorem_by shrdR16R16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (shrdR16R16Effect p len dst src c t) t' = _ := by lift_value [shrdR16R16Effect, shrdFlags]

@[cfg_eval] theorem_by shrdR16R16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (shrdR16R16Effect p len dst src c t) t' = _ := by lift_value [shrdR16R16Effect, shrdFlags]

@[cfg_eval] theorem_by shrdR16R16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (shrdR16R16Effect p len dst src c t) t' = _ := by lift_value [shrdR16R16Effect, shrdFlags]

@[cfg_eval] theorem_by shrdR16R16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (shrdR16R16Effect p len dst src c t) t' = _ := by lift_value [shrdR16R16Effect, shrdFlags]

@[cfg_eval] theorem_by shrdR16R16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (shrdR16R16Effect p len dst src c t) t' = _ := by lift_value [shrdR16R16Effect, shrdFlags]

@[cfg_eval] theorem_by shrdR16R16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (shrdR16R16Effect p len dst src c t) t' = _ := by lift_value [shrdR16R16Effect, shrdFlags]

@[cfg_eval] theorem shrdR16R16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (shrdR16R16Effect p len dst src c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [shrdR16R16Effect_components])

@[cfg_eval] theorem_by shrdR32R32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (shrdR32R32Effect p len dst src c t) t' = _ := by lift_value [shrdR32R32Effect, shrdFlags]

@[cfg_eval] theorem_by shrdR32R32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (shrdR32R32Effect p len dst src c t) t' = _ := by lift_value [shrdR32R32Effect, shrdFlags]

@[cfg_eval] theorem_by shrdR32R32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (shrdR32R32Effect p len dst src c t) t' = _ := by lift_value [shrdR32R32Effect, shrdFlags]

@[cfg_eval] theorem_by shrdR32R32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (shrdR32R32Effect p len dst src c t) t' = _ := by lift_value [shrdR32R32Effect, shrdFlags]

@[cfg_eval] theorem_by shrdR32R32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (shrdR32R32Effect p len dst src c t) t' = _ := by lift_value [shrdR32R32Effect, shrdFlags]

@[cfg_eval] theorem_by shrdR32R32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (shrdR32R32Effect p len dst src c t) t' = _ := by lift_value [shrdR32R32Effect, shrdFlags]

@[cfg_eval] theorem_by shrdR32R32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (shrdR32R32Effect p len dst src c t) t' = _ := by lift_value [shrdR32R32Effect, shrdFlags]

@[cfg_eval] theorem shrdR32R32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (shrdR32R32Effect p len dst src c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [shrdR32R32Effect_components])

@[cfg_eval] theorem_by shrdR64R64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (shrdR64R64Effect p len dst src c t) t' = _ := by lift_value [shrdR64R64Effect, shrdFlags]

@[cfg_eval] theorem_by shrdR64R64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (shrdR64R64Effect p len dst src c t) t' = _ := by lift_value [shrdR64R64Effect, shrdFlags]

@[cfg_eval] theorem_by shrdR64R64Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (shrdR64R64Effect p len dst src c t) t' = _ := by lift_value [shrdR64R64Effect, shrdFlags]

@[cfg_eval] theorem_by shrdR64R64Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (shrdR64R64Effect p len dst src c t) t' = _ := by lift_value [shrdR64R64Effect, shrdFlags]

@[cfg_eval] theorem_by shrdR64R64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (shrdR64R64Effect p len dst src c t) t' = _ := by lift_value [shrdR64R64Effect, shrdFlags]

@[cfg_eval] theorem_by shrdR64R64Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (shrdR64R64Effect p len dst src c t) t' = _ := by lift_value [shrdR64R64Effect, shrdFlags]

@[cfg_eval] theorem_by shrdR64R64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (shrdR64R64Effect p len dst src c t) t' = _ := by lift_value [shrdR64R64Effect, shrdFlags]

@[cfg_eval] theorem shrdR64R64Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (shrdR64R64Effect p len dst src c) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [shrdR64R64Effect_components])

@[cfg_eval] theorem_by shrdR32R32ClEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (shrdR32R32ClEffect p len dst src t) t' = _ := by lift_value [shrdR32R32ClEffect, shrdR32R32Effect, shrdFlags]

@[cfg_eval] theorem shrdR32R32ClEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (shrdR32R32ClEffect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [shrdR32R32ClEffect_components])

@[cfg_eval] theorem_by shrdR64R64ClEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (shrdR64R64ClEffect p len dst src t) t' = _ := by lift_value [shrdR64R64ClEffect, shrdR64R64Effect, shrdFlags]

@[cfg_eval] theorem shrdR64R64ClEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (shrdR64R64ClEffect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [shrdR64R64ClEffect_components])

@[cfg_eval] theorem_by shrdM16R16Effect_CF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .CF).value (shrdM16R16Effect p len am src c t) t' = _ := by lift_value [shrdM16R16Effect, shrdFlags]

@[cfg_eval] theorem_by shrdM16R16Effect_PF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .PF).value (shrdM16R16Effect p len am src c t) t' = _ := by lift_value [shrdM16R16Effect, shrdFlags]

@[cfg_eval] theorem_by shrdM16R16Effect_AF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .AF).value (shrdM16R16Effect p len am src c t) t' = _ := by lift_value [shrdM16R16Effect, shrdFlags]

@[cfg_eval] theorem_by shrdM16R16Effect_ZF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .ZF).value (shrdM16R16Effect p len am src c t) t' = _ := by lift_value [shrdM16R16Effect, shrdFlags]

@[cfg_eval] theorem_by shrdM16R16Effect_SF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .SF).value (shrdM16R16Effect p len am src c t) t' = _ := by lift_value [shrdM16R16Effect, shrdFlags]

@[cfg_eval] theorem_by shrdM16R16Effect_OF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .OF).value (shrdM16R16Effect p len am src c t) t' = _ := by lift_value [shrdM16R16Effect, shrdFlags]

@[cfg_eval ↓] theorem_by shrdM16R16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (shrdM16R16Effect p len am src c) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [shrdM16R16Effect, shrdFlags]
  · simp only [shrdM16R16Effect_components]; rfl

@[cfg_eval] theorem_by shrdM32R32Effect_CF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .CF).value (shrdM32R32Effect p len am src c t) t' = _ := by lift_value [shrdM32R32Effect, shrdFlags]

@[cfg_eval] theorem_by shrdM32R32Effect_PF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .PF).value (shrdM32R32Effect p len am src c t) t' = _ := by lift_value [shrdM32R32Effect, shrdFlags]

@[cfg_eval] theorem_by shrdM32R32Effect_AF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .AF).value (shrdM32R32Effect p len am src c t) t' = _ := by lift_value [shrdM32R32Effect, shrdFlags]

@[cfg_eval] theorem_by shrdM32R32Effect_ZF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .ZF).value (shrdM32R32Effect p len am src c t) t' = _ := by lift_value [shrdM32R32Effect, shrdFlags]

@[cfg_eval] theorem_by shrdM32R32Effect_SF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .SF).value (shrdM32R32Effect p len am src c t) t' = _ := by lift_value [shrdM32R32Effect, shrdFlags]

@[cfg_eval] theorem_by shrdM32R32Effect_OF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .OF).value (shrdM32R32Effect p len am src c t) t' = _ := by lift_value [shrdM32R32Effect, shrdFlags]

@[cfg_eval ↓] theorem_by shrdM32R32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (shrdM32R32Effect p len am src c) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [shrdM32R32Effect, shrdFlags]
  · simp only [shrdM32R32Effect_components]; rfl

@[cfg_eval] theorem_by shrdM64R64Effect_CF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .CF).value (shrdM64R64Effect p len am src c t) t' = _ := by lift_value [shrdM64R64Effect, shrdFlags]

@[cfg_eval] theorem_by shrdM64R64Effect_PF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .PF).value (shrdM64R64Effect p len am src c t) t' = _ := by lift_value [shrdM64R64Effect, shrdFlags]

@[cfg_eval] theorem_by shrdM64R64Effect_AF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .AF).value (shrdM64R64Effect p len am src c t) t' = _ := by lift_value [shrdM64R64Effect, shrdFlags]

@[cfg_eval] theorem_by shrdM64R64Effect_ZF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .ZF).value (shrdM64R64Effect p len am src c t) t' = _ := by lift_value [shrdM64R64Effect, shrdFlags]

@[cfg_eval] theorem_by shrdM64R64Effect_SF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .SF).value (shrdM64R64Effect p len am src c t) t' = _ := by lift_value [shrdM64R64Effect, shrdFlags]

@[cfg_eval] theorem_by shrdM64R64Effect_OF (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (t t' : RamState) :
    (EffectPart.flag .OF).value (shrdM64R64Effect p len am src c t) t' = _ := by lift_value [shrdM64R64Effect, shrdFlags]

@[cfg_eval ↓] theorem_by shrdM64R64Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (c : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (shrdM64R64Effect p len am src c) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [shrdM64R64Effect, shrdFlags]
  · simp only [shrdM64R64Effect_components]; rfl

@[cfg_eval ↓] theorem_by shrdM32R32ClEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (shrdM32R32ClEffect p len am src) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [shrdM32R32ClEffect, shrdM32R32Effect, shrdFlags]
  · simp only [shrdM32R32ClEffect_components]; rfl

@[cfg_eval ↓] theorem_by shrdM64R64ClEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (shrdM64R64ClEffect p len am src) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [shrdM64R64ClEffect, shrdM64R64Effect, shrdFlags]
  · simp only [shrdM64R64ClEffect_components]; rfl

end X86Proofs.Lift
