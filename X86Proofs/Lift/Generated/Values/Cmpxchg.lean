import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Cmpxchg.Generated.MR.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by cmpxchgMRAtEffect16_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (cmpxchgMRAtEffect p len 16 src am t) t' = _ := by lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]

@[cfg_eval] theorem_by cmpxchgMRAtEffect16_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpxchgMRAtEffect p len 16 src am t) t' = _ := by lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]

@[cfg_eval] theorem_by cmpxchgMRAtEffect16_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpxchgMRAtEffect p len 16 src am t) t' = _ := by lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]

@[cfg_eval] theorem_by cmpxchgMRAtEffect16_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpxchgMRAtEffect p len 16 src am t) t' = _ := by lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]

@[cfg_eval] theorem_by cmpxchgMRAtEffect16_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpxchgMRAtEffect p len 16 src am t) t' = _ := by lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]

@[cfg_eval] theorem_by cmpxchgMRAtEffect16_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpxchgMRAtEffect p len 16 src am t) t' = _ := by lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]

@[cfg_eval] theorem_by cmpxchgMRAtEffect16_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpxchgMRAtEffect p len 16 src am t) t' = _ := by lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]

@[cfg_eval ↓] theorem_by cmpxchgMRAtEffect16_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (cmpxchgMRAtEffect p len 16 src am t).writes).external = _ := by lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]

@[cfg_eval ↓] theorem_by cmpxchgMRAtEffect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (cmpxchgMRAtEffect p len 16 src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]
  · simp only [cmpxchgMRAtEffect_components]; rfl

@[cfg_eval] theorem_by cmpxchgMRAtEffect32_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (cmpxchgMRAtEffect p len 32 src am t) t' = _ := by lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]

@[cfg_eval] theorem_by cmpxchgMRAtEffect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpxchgMRAtEffect p len 32 src am t) t' = _ := by lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]

@[cfg_eval] theorem_by cmpxchgMRAtEffect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpxchgMRAtEffect p len 32 src am t) t' = _ := by lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]

@[cfg_eval] theorem_by cmpxchgMRAtEffect32_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpxchgMRAtEffect p len 32 src am t) t' = _ := by lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]

@[cfg_eval] theorem_by cmpxchgMRAtEffect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpxchgMRAtEffect p len 32 src am t) t' = _ := by lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]

@[cfg_eval] theorem_by cmpxchgMRAtEffect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpxchgMRAtEffect p len 32 src am t) t' = _ := by lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]

@[cfg_eval] theorem_by cmpxchgMRAtEffect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpxchgMRAtEffect p len 32 src am t) t' = _ := by lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]

@[cfg_eval ↓] theorem_by cmpxchgMRAtEffect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (cmpxchgMRAtEffect p len 32 src am t).writes).external = _ := by lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]

@[cfg_eval ↓] theorem_by cmpxchgMRAtEffect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (cmpxchgMRAtEffect p len 32 src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]
  · simp only [cmpxchgMRAtEffect_components]; rfl

@[cfg_eval] theorem_by cmpxchgMRAtEffect64_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (cmpxchgMRAtEffect p len 64 src am t) t' = _ := by lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]

@[cfg_eval] theorem_by cmpxchgMRAtEffect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpxchgMRAtEffect p len 64 src am t) t' = _ := by lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]

@[cfg_eval] theorem_by cmpxchgMRAtEffect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpxchgMRAtEffect p len 64 src am t) t' = _ := by lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]

@[cfg_eval] theorem_by cmpxchgMRAtEffect64_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpxchgMRAtEffect p len 64 src am t) t' = _ := by lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]

@[cfg_eval] theorem_by cmpxchgMRAtEffect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpxchgMRAtEffect p len 64 src am t) t' = _ := by lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]

@[cfg_eval] theorem_by cmpxchgMRAtEffect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpxchgMRAtEffect p len 64 src am t) t' = _ := by lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]

@[cfg_eval] theorem_by cmpxchgMRAtEffect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpxchgMRAtEffect p len 64 src am t) t' = _ := by lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]

@[cfg_eval ↓] theorem_by cmpxchgMRAtEffect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (cmpxchgMRAtEffect p len 64 src am t).writes).external = _ := by lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]

@[cfg_eval ↓] theorem_by cmpxchgMRAtEffect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (cmpxchgMRAtEffect p len 64 src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]
  · simp only [cmpxchgMRAtEffect_components]; rfl

@[cfg_eval] theorem_by cmpxchgMRAtEffect8_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (cmpxchgMRAtEffect p len 8 src am t) t' = _ := by lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]

@[cfg_eval] theorem_by cmpxchgMRAtEffect8_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (cmpxchgMRAtEffect p len 8 src am t) t' = _ := by lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]

@[cfg_eval] theorem_by cmpxchgMRAtEffect8_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (cmpxchgMRAtEffect p len 8 src am t) t' = _ := by lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]

@[cfg_eval] theorem_by cmpxchgMRAtEffect8_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (cmpxchgMRAtEffect p len 8 src am t) t' = _ := by lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]

@[cfg_eval] theorem_by cmpxchgMRAtEffect8_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (cmpxchgMRAtEffect p len 8 src am t) t' = _ := by lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]

@[cfg_eval] theorem_by cmpxchgMRAtEffect8_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (cmpxchgMRAtEffect p len 8 src am t) t' = _ := by lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]

@[cfg_eval] theorem_by cmpxchgMRAtEffect8_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (cmpxchgMRAtEffect p len 8 src am t) t' = _ := by lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]

@[cfg_eval ↓] theorem_by cmpxchgMRAtEffect8_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (cmpxchgMRAtEffect p len 8 src am t).writes).external = _ := by lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]

@[cfg_eval ↓] theorem_by cmpxchgMRAtEffect8_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (cmpxchgMRAtEffect p len 8 src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [cmpxchgMRAtEffect, cmpxchgMREffect]
  · simp only [cmpxchgMRAtEffect_components]; rfl

end X86Proofs.Lift
