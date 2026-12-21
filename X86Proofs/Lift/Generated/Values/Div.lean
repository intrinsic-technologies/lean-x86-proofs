import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Div.Generated.M.Triple
import X86Proofs.Instructions.Div.Generated.M8.Triple
import X86Proofs.Instructions.Div.Generated.R.Triple
import X86Proofs.Instructions.Div.Generated.R8.Triple
import X86Proofs.Lift.Div

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by divR16Effect_rdx {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (divR16Effect p len src t) t' = _ := by lift_value [divR16Effect]

@[cfg_eval] theorem_by divR16Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (divR16Effect p len src t) t' = _ := by lift_value [divR16Effect]

@[cfg_eval] theorem divR16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (divR16Effect p len src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [divR16Effect_components])

@[cfg_eval] theorem_by divR32Effect_rdx {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (divR32Effect p len src t) t' = _ := by lift_value [divR32Effect]

@[cfg_eval] theorem_by divR32Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (divR32Effect p len src t) t' = _ := by lift_value [divR32Effect]

@[cfg_eval] theorem divR32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (divR32Effect p len src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [divR32Effect_components])

@[cfg_eval] theorem_by divR64Effect_rdx {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (divR64Effect p src t) t' = _ := by lift_value [divR64Effect]

@[cfg_eval] theorem_by divR64Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (divR64Effect p src t) t' = _ := by lift_value [divR64Effect]

@[cfg_eval] theorem divR64Effect_exec (code : CodeMap) (p : BitVec 64) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (divR64Effect p src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [divR64Effect_components])

@[cfg_eval] theorem_by divR8Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (divR8Effect p len src t) t' = _ := by lift_value [divR8Effect]

@[cfg_eval] theorem divR8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (divR8Effect p len src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [divR8Effect_components])

@[cfg_eval] theorem_by divR8NoRexEffect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (divR8NoRexEffect p len src t) t' = _ := by lift_value [divR8NoRexEffect]

@[cfg_eval] theorem divR8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 3) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (divR8NoRexEffect p len src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [divR8NoRexEffect_components])

@[cfg_eval] theorem_by divM16Effect_rdx {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (divM16Effect p len am t) t' = _ := by lift_value [divM16Effect]

@[cfg_eval] theorem_by divM16Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (divM16Effect p len am t) t' = _ := by lift_value [divM16Effect]

@[cfg_eval ↓] theorem divM16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 2) (divM16Effect p len am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 2 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [divM16Effect_components])

@[cfg_eval] theorem_by divM32Effect_rdx {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (divM32Effect p len am t) t' = _ := by lift_value [divM32Effect]

@[cfg_eval] theorem_by divM32Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (divM32Effect p len am t) t' = _ := by lift_value [divM32Effect]

@[cfg_eval ↓] theorem divM32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 4) (divM32Effect p len am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 4 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [divM32Effect_components])

@[cfg_eval] theorem_by divM64Effect_rdx {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (divM64Effect p len am t) t' = _ := by lift_value [divM64Effect]

@[cfg_eval] theorem_by divM64Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (divM64Effect p len am t) t' = _ := by lift_value [divM64Effect]

@[cfg_eval ↓] theorem divM64Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 8) (divM64Effect p len am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 8 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [divM64Effect_components])

@[cfg_eval] theorem_by divM8Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (divM8Effect p len am t) t' = _ := by lift_value [divM8Effect]

@[cfg_eval ↓] theorem divM8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 1) (divM8Effect p len am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 1 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [divM8Effect_components])

end X86Proofs.Lift
