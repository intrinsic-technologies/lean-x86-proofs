import X86Proofs.Lift.Eval
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Program.ReadWrite.Store

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval ↓] theorem_by movM16Imm16Effect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (am : AddrMode) (imm : BitVec 16) (t : X86.State σ) :
    (applyWrites t (movM16Imm16Effect p am imm t).writes).external = _ := by lift_value [movM16Imm16Effect, storeEffect, storeAddrAt]

@[cfg_eval ↓] theorem_by movM16Imm16Effect_exec (code : CodeMap) (p : BitVec 64) (am : AddrMode) (imm : BitVec 16) (L : Nat) (hL : 5 + am.tail.length = L) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p L (fun s => am.addr s (p + BitVec.ofNat 64 L)) 2) (movM16Imm16Effect p am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [movM16Imm16Effect, storeEffect, storeAddrAt, hL]
  · subst hL; simp only [movM16Imm16Effect_components]; rfl

@[cfg_eval ↓] theorem_by movM16Imm16RexEffect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (am : AddrMode) (imm : BitVec 16) (t : X86.State σ) :
    (applyWrites t (movM16Imm16RexEffect p am imm t).writes).external = _ := by lift_value [movM16Imm16RexEffect, storeEffect, storeAddrAt]

@[cfg_eval ↓] theorem_by movM16Imm16RexEffect_exec (code : CodeMap) (p : BitVec 64) (am : AddrMode) (imm : BitVec 16) (L : Nat) (hL : 6 + am.tail.length = L) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p L (fun s => am.addr s (p + BitVec.ofNat 64 L)) 2) (movM16Imm16RexEffect p am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [movM16Imm16RexEffect, storeEffect, storeAddrAt, hL]
  · subst hL; simp only [movM16Imm16RexEffect_components]; rfl

@[cfg_eval ↓] theorem_by movM32R32Effect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (movM32R32Effect p src am t).writes).external = _ := by lift_value [movM32R32Effect, storeEffect, storeAddrAt]

@[cfg_eval ↓] theorem_by movM32R32Effect_exec (code : CodeMap) (p : BitVec 64) (src : BitVec 5) (am : AddrMode) (L : Nat) (hL : 3 + am.tail.length = L) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p L (fun s => am.addr s (p + BitVec.ofNat 64 L)) 4) (movM32R32Effect p src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [movM32R32Effect, storeEffect, storeAddrAt, hL]
  · subst hL; simp only [movM32R32Effect_components]; rfl

@[cfg_eval ↓] theorem_by movM64Imm32Effect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (am : AddrMode) (imm : BitVec 32) (t : X86.State σ) :
    (applyWrites t (movM64Imm32Effect p am imm t).writes).external = _ := by lift_value [movM64Imm32Effect, storeEffect, storeAddrAt]

@[cfg_eval ↓] theorem_by movM64Imm32Effect_exec (code : CodeMap) (p : BitVec 64) (am : AddrMode) (imm : BitVec 32) (L : Nat) (hL : 7 + am.tail.length = L) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p L (fun s => am.addr s (p + BitVec.ofNat 64 L)) 8) (movM64Imm32Effect p am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [movM64Imm32Effect, storeEffect, storeAddrAt, hL]
  · subst hL; simp only [movM64Imm32Effect_components]; rfl

@[cfg_eval ↓] theorem_by movM64R64Effect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (movM64R64Effect p src am t).writes).external = _ := by lift_value [movM64R64Effect, storeEffect, storeAddrAt]

@[cfg_eval ↓] theorem_by movM64R64Effect_exec (code : CodeMap) (p : BitVec 64) (src : BitVec 5) (am : AddrMode) (L : Nat) (hL : 3 + am.tail.length = L) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p L (fun s => am.addr s (p + BitVec.ofNat 64 L)) 8) (movM64R64Effect p src am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [movM64R64Effect, storeEffect, storeAddrAt, hL]
  · subst hL; simp only [movM64R64Effect_components]; rfl

@[cfg_eval ↓] theorem_by movM8Imm8Effect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (am : AddrMode) (imm : BitVec 8) (t : X86.State σ) :
    (applyWrites t (movM8Imm8Effect p am imm t).writes).external = _ := by lift_value [movM8Imm8Effect, storeEffect, storeAddrAt]

@[cfg_eval ↓] theorem_by movM8Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (am : AddrMode) (imm : BitVec 8) (L : Nat) (hL : 3 + am.tail.length = L) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p L (fun s => am.addr s (p + BitVec.ofNat 64 L)) 1) (movM8Imm8Effect p am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [movM8Imm8Effect, storeEffect, storeAddrAt, hL]
  · subst hL; simp only [movM8Imm8Effect_components]; rfl

@[cfg_eval ↓] theorem_by movM8Imm8RexEffect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (am : AddrMode) (imm : BitVec 8) (t : X86.State σ) :
    (applyWrites t (movM8Imm8RexEffect p am imm t).writes).external = _ := by lift_value [movM8Imm8RexEffect, storeEffect, storeAddrAt]

@[cfg_eval ↓] theorem_by movM8Imm8RexEffect_exec (code : CodeMap) (p : BitVec 64) (am : AddrMode) (imm : BitVec 8) (L : Nat) (hL : 4 + am.tail.length = L) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p L (fun s => am.addr s (p + BitVec.ofNat 64 L)) 1) (movM8Imm8RexEffect p am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [movM8Imm8RexEffect, storeEffect, storeAddrAt, hL]
  · subst hL; simp only [movM8Imm8RexEffect_components]; rfl

end X86Proofs.Lift
