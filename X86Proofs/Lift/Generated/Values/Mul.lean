import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Mul.Generated.M.Triple
import X86Proofs.Instructions.Mul.Generated.M8.Triple
import X86Proofs.Instructions.Mul.Generated.R.Triple
import X86Proofs.Instructions.Mul.Generated.R8.Triple
import X86Proofs.Instructions.Mul.Operation

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by mulR16Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (mulR16Effect p len src t) t' = _ := by lift_value [mulR16Effect, mulFlags, mulResult_fst]

@[cfg_eval] theorem_by mulR16Effect_rdx {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (mulR16Effect p len src t) t' = _ := by lift_value [mulR16Effect, mulFlags, mulResult_fst]

@[cfg_eval] theorem_by mulR16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (mulR16Effect p len src t) t' = _ := by lift_value [mulR16Effect, mulFlags, mulResult_fst]

@[cfg_eval] theorem_by mulR16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (mulR16Effect p len src t) t' = _ := by lift_value [mulR16Effect, mulFlags, mulResult_fst]

@[cfg_eval] theorem mulR16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (mulR16Effect p len src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [mulR16Effect_components])

@[cfg_eval] theorem_by mulR32Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (mulR32Effect p len src t) t' = _ := by lift_value [mulR32Effect, mulFlags, mulResult_fst]

@[cfg_eval] theorem_by mulR32Effect_rdx {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (mulR32Effect p len src t) t' = _ := by lift_value [mulR32Effect, mulFlags, mulResult_fst]

@[cfg_eval] theorem_by mulR32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (mulR32Effect p len src t) t' = _ := by lift_value [mulR32Effect, mulFlags, mulResult_fst]

@[cfg_eval] theorem_by mulR32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (mulR32Effect p len src t) t' = _ := by lift_value [mulR32Effect, mulFlags, mulResult_fst]

@[cfg_eval] theorem mulR32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (mulR32Effect p len src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [mulR32Effect_components])

@[cfg_eval] theorem_by mulR64Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (mulR64Effect p src t) t' = _ := by lift_value [mulR64Effect, mulFlags, mulResult_fst]

@[cfg_eval] theorem_by mulR64Effect_rdx {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (mulR64Effect p src t) t' = _ := by lift_value [mulR64Effect, mulFlags, mulResult_fst]

@[cfg_eval] theorem_by mulR64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (mulR64Effect p src t) t' = _ := by lift_value [mulR64Effect, mulFlags, mulResult_fst]

@[cfg_eval] theorem_by mulR64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (mulR64Effect p src t) t' = _ := by lift_value [mulR64Effect, mulFlags, mulResult_fst]

@[cfg_eval] theorem mulR64Effect_exec (code : CodeMap) (p : BitVec 64) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (mulR64Effect p src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [mulR64Effect_components])

@[cfg_eval] theorem_by mulR8Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (mulR8Effect p len src t) t' = _ := by lift_value [mulR8Effect, mulFlags, mulResult_fst]

@[cfg_eval] theorem_by mulR8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (mulR8Effect p len src t) t' = _ := by lift_value [mulR8Effect, mulFlags, mulResult_fst]

@[cfg_eval] theorem_by mulR8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (mulR8Effect p len src t) t' = _ := by lift_value [mulR8Effect, mulFlags, mulResult_fst]

@[cfg_eval] theorem mulR8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (mulR8Effect p len src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [mulR8Effect_components])

@[cfg_eval] theorem_by mulR8NoRexEffect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (mulR8NoRexEffect p len src t) t' = _ := by lift_value [mulR8NoRexEffect, mulFlags, mulResult_fst]

@[cfg_eval] theorem_by mulR8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (mulR8NoRexEffect p len src t) t' = _ := by lift_value [mulR8NoRexEffect, mulFlags, mulResult_fst]

@[cfg_eval] theorem_by mulR8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (mulR8NoRexEffect p len src t) t' = _ := by lift_value [mulR8NoRexEffect, mulFlags, mulResult_fst]

@[cfg_eval] theorem mulR8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 3) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (mulR8NoRexEffect p len src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [mulR8NoRexEffect_components])

@[cfg_eval] theorem_by mulM16Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (mulM16Effect p len am t) t' = _ := by lift_value [mulM16Effect, mulFlags, mulResult_fst]

@[cfg_eval] theorem_by mulM16Effect_rdx {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (mulM16Effect p len am t) t' = _ := by lift_value [mulM16Effect, mulFlags, mulResult_fst]

@[cfg_eval] theorem_by mulM16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (mulM16Effect p len am t) t' = _ := by lift_value [mulM16Effect, mulFlags, mulResult_fst]

@[cfg_eval] theorem_by mulM16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (mulM16Effect p len am t) t' = _ := by lift_value [mulM16Effect, mulFlags, mulResult_fst]

@[cfg_eval ↓] theorem mulM16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 2) (mulM16Effect p len am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 2 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [mulM16Effect_components])

@[cfg_eval] theorem_by mulM32Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (mulM32Effect p len am t) t' = _ := by lift_value [mulM32Effect, mulFlags, mulResult_fst]

@[cfg_eval] theorem_by mulM32Effect_rdx {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (mulM32Effect p len am t) t' = _ := by lift_value [mulM32Effect, mulFlags, mulResult_fst]

@[cfg_eval] theorem_by mulM32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (mulM32Effect p len am t) t' = _ := by lift_value [mulM32Effect, mulFlags, mulResult_fst]

@[cfg_eval] theorem_by mulM32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (mulM32Effect p len am t) t' = _ := by lift_value [mulM32Effect, mulFlags, mulResult_fst]

@[cfg_eval ↓] theorem mulM32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 4) (mulM32Effect p len am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 4 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [mulM32Effect_components])

@[cfg_eval] theorem_by mulM64Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (mulM64Effect p len am t) t' = _ := by lift_value [mulM64Effect, mulFlags, mulResult_fst]

@[cfg_eval] theorem_by mulM64Effect_rdx {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (mulM64Effect p len am t) t' = _ := by lift_value [mulM64Effect, mulFlags, mulResult_fst]

@[cfg_eval] theorem_by mulM64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (mulM64Effect p len am t) t' = _ := by lift_value [mulM64Effect, mulFlags, mulResult_fst]

@[cfg_eval] theorem_by mulM64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (mulM64Effect p len am t) t' = _ := by lift_value [mulM64Effect, mulFlags, mulResult_fst]

@[cfg_eval ↓] theorem mulM64Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 8) (mulM64Effect p len am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 8 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [mulM64Effect_components])

@[cfg_eval] theorem_by mulM8Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (mulM8Effect p len am t) t' = _ := by lift_value [mulM8Effect, mulFlags, mulResult_fst]

@[cfg_eval] theorem_by mulM8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (mulM8Effect p len am t) t' = _ := by lift_value [mulM8Effect, mulFlags, mulResult_fst]

@[cfg_eval] theorem_by mulM8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (mulM8Effect p len am t) t' = _ := by lift_value [mulM8Effect, mulFlags, mulResult_fst]

@[cfg_eval ↓] theorem mulM8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 1) (mulM8Effect p len am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 1 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [mulM8Effect_components])

end X86Proofs.Lift
