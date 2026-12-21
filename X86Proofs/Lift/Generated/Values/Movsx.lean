import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Movsx.Generated.RM16.Triple
import X86Proofs.Instructions.Movsx.Generated.RM8.Triple
import X86Proofs.Instructions.Movsx.Generated.RR16.Triple
import X86Proofs.Instructions.Movsx.Generated.RR8.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by movsxR16R8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (movsxR16R8Effect p len dst src t) t' = _ := by lift_value [movsxR16R8Effect]

@[cfg_eval] theorem movsxR16R8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (movsxR16R8Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [movsxR16R8Effect_components])

@[cfg_eval] theorem_by movsxR16R8NoRexEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (movsxR16R8NoRexEffect p len dst src t) t' = _ := by lift_value [movsxR16R8NoRexEffect]

@[cfg_eval] theorem movsxR16R8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 3) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (movsxR16R8NoRexEffect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [movsxR16R8NoRexEffect_components])

@[cfg_eval] theorem_by movsxR32R8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (movsxR32R8Effect p len dst src t) t' = _ := by lift_value [movsxR32R8Effect]

@[cfg_eval] theorem movsxR32R8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (movsxR32R8Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [movsxR32R8Effect_components])

@[cfg_eval] theorem_by movsxR32R8NoRexEffect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (movsxR32R8NoRexEffect p len dst src t) t' = _ := by lift_value [movsxR32R8NoRexEffect]

@[cfg_eval] theorem movsxR32R8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 3) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (movsxR32R8NoRexEffect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [movsxR32R8NoRexEffect_components])

@[cfg_eval] theorem_by movsxR64R8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (movsxR64R8Effect p len dst src t) t' = _ := by lift_value [movsxR64R8Effect]

@[cfg_eval] theorem movsxR64R8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (movsxR64R8Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [movsxR64R8Effect_components])

@[cfg_eval] theorem_by movsxR16M8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (movsxR16M8Effect p len dst am t) t' = _ := by lift_value [movsxR16M8Effect]

@[cfg_eval ↓] theorem movsxR16M8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 1) (movsxR16M8Effect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 1 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [movsxR16M8Effect_components])

@[cfg_eval] theorem_by movsxR32M8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (movsxR32M8Effect p len dst am t) t' = _ := by lift_value [movsxR32M8Effect]

@[cfg_eval ↓] theorem movsxR32M8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 1) (movsxR32M8Effect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 1 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [movsxR32M8Effect_components])

@[cfg_eval] theorem_by movsxR64M8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (movsxR64M8Effect p len dst am t) t' = _ := by lift_value [movsxR64M8Effect]

@[cfg_eval ↓] theorem movsxR64M8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 1) (movsxR64M8Effect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 1 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [movsxR64M8Effect_components])

@[cfg_eval] theorem_by movsxR16R16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (movsxR16R16Effect p len dst src t) t' = _ := by lift_value [movsxR16R16Effect]

@[cfg_eval] theorem movsxR16R16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (movsxR16R16Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [movsxR16R16Effect_components])

@[cfg_eval] theorem_by movsxR32R16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (movsxR32R16Effect p len dst src t) t' = _ := by lift_value [movsxR32R16Effect]

@[cfg_eval] theorem movsxR32R16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (movsxR32R16Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [movsxR32R16Effect_components])

@[cfg_eval] theorem_by movsxR64R16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (movsxR64R16Effect p len dst src t) t' = _ := by lift_value [movsxR64R16Effect]

@[cfg_eval] theorem movsxR64R16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (movsxR64R16Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [movsxR64R16Effect_components])

@[cfg_eval] theorem_by movsxR16M16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (movsxR16M16Effect p len dst am t) t' = _ := by lift_value [movsxR16M16Effect]

@[cfg_eval ↓] theorem movsxR16M16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 2) (movsxR16M16Effect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 2 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [movsxR16M16Effect_components])

@[cfg_eval] theorem_by movsxR32M16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (movsxR32M16Effect p len dst am t) t' = _ := by lift_value [movsxR32M16Effect]

@[cfg_eval ↓] theorem movsxR32M16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 2) (movsxR32M16Effect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 2 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [movsxR32M16Effect_components])

@[cfg_eval] theorem_by movsxR64M16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (movsxR64M16Effect p len dst am t) t' = _ := by lift_value [movsxR64M16Effect]

@[cfg_eval ↓] theorem movsxR64M16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 2) (movsxR64M16Effect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 2 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [movsxR64M16Effect_components])

end X86Proofs.Lift
