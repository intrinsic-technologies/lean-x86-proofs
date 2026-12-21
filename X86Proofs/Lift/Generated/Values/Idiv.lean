import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Idiv.Generated.M.Triple
import X86Proofs.Instructions.Idiv.Generated.M8.Triple
import X86Proofs.Instructions.Idiv.Generated.R.Triple
import X86Proofs.Instructions.Idiv.Generated.R8.Triple
import X86Proofs.Lift.Div

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by idivR16Effect_rdx {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (idivR16Effect p len src t) t' = _ := by lift_value [idivR16Effect]

@[cfg_eval] theorem_by idivR16Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (idivR16Effect p len src t) t' = _ := by lift_value [idivR16Effect]

@[cfg_eval] theorem idivR16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (idivR16Effect p len src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [idivR16Effect_components])

@[cfg_eval] theorem_by idivR32Effect_rdx {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (idivR32Effect p len src t) t' = _ := by lift_value [idivR32Effect]

@[cfg_eval] theorem_by idivR32Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (idivR32Effect p len src t) t' = _ := by lift_value [idivR32Effect]

@[cfg_eval] theorem idivR32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (idivR32Effect p len src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [idivR32Effect_components])

@[cfg_eval] theorem_by idivR64Effect_rdx {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (idivR64Effect p src t) t' = _ := by lift_value [idivR64Effect]

@[cfg_eval] theorem_by idivR64Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (idivR64Effect p src t) t' = _ := by lift_value [idivR64Effect]

@[cfg_eval] theorem idivR64Effect_exec (code : CodeMap) (p : BitVec 64) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (idivR64Effect p src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [idivR64Effect_components])

@[cfg_eval] theorem_by idivR8Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (idivR8Effect p len src t) t' = _ := by lift_value [idivR8Effect]

@[cfg_eval] theorem idivR8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (idivR8Effect p len src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [idivR8Effect_components])

@[cfg_eval] theorem_by idivR8NoRexEffect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (idivR8NoRexEffect p len src t) t' = _ := by lift_value [idivR8NoRexEffect]

@[cfg_eval] theorem idivR8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 3) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (idivR8NoRexEffect p len src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [idivR8NoRexEffect_components])

@[cfg_eval] theorem_by idivM16Effect_rdx {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (idivM16Effect p len am t) t' = _ := by lift_value [idivM16Effect]

@[cfg_eval] theorem_by idivM16Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (idivM16Effect p len am t) t' = _ := by lift_value [idivM16Effect]

@[cfg_eval ↓] theorem idivM16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 2) (idivM16Effect p len am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 2 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [idivM16Effect_components])

@[cfg_eval] theorem_by idivM32Effect_rdx {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (idivM32Effect p len am t) t' = _ := by lift_value [idivM32Effect]

@[cfg_eval] theorem_by idivM32Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (idivM32Effect p len am t) t' = _ := by lift_value [idivM32Effect]

@[cfg_eval ↓] theorem idivM32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 4) (idivM32Effect p len am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 4 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [idivM32Effect_components])

@[cfg_eval] theorem_by idivM64Effect_rdx {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (idivM64Effect p len am t) t' = _ := by lift_value [idivM64Effect]

@[cfg_eval] theorem_by idivM64Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (idivM64Effect p len am t) t' = _ := by lift_value [idivM64Effect]

@[cfg_eval ↓] theorem idivM64Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 8) (idivM64Effect p len am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 8 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [idivM64Effect_components])

@[cfg_eval] theorem_by idivM8Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (idivM8Effect p len am t) t' = _ := by lift_value [idivM8Effect]

@[cfg_eval ↓] theorem idivM8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 1) (idivM8Effect p len am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 1 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [idivM8Effect_components])

end X86Proofs.Lift
