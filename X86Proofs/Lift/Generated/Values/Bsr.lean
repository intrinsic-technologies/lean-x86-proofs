import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Bsr.Generated.RM.Triple
import X86Proofs.Instructions.Bsr.Generated.RR.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by bsrR16R16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (bsrR16R16Effect p len dst src t) t' = _ := by lift_value [bsrR16R16Effect]

@[cfg_eval] theorem_by bsrR16R16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (bsrR16R16Effect p len dst src t) t' = _ := by lift_value [bsrR16R16Effect]

@[cfg_eval] theorem bsrR16R16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (bsrR16R16Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [bsrR16R16Effect_components])

@[cfg_eval] theorem_by bsrR32R32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (bsrR32R32Effect p len dst src t) t' = _ := by lift_value [bsrR32R32Effect]

@[cfg_eval] theorem_by bsrR32R32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (bsrR32R32Effect p len dst src t) t' = _ := by lift_value [bsrR32R32Effect]

@[cfg_eval] theorem bsrR32R32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (bsrR32R32Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [bsrR32R32Effect_components])

@[cfg_eval] theorem_by bsrR64R64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (bsrR64R64Effect p len dst src t) t' = _ := by lift_value [bsrR64R64Effect]

@[cfg_eval] theorem_by bsrR64R64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (bsrR64R64Effect p len dst src t) t' = _ := by lift_value [bsrR64R64Effect]

@[cfg_eval] theorem bsrR64R64Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (bsrR64R64Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [bsrR64R64Effect_components])

@[cfg_eval] theorem_by bsrR16M16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (bsrR16M16Effect p len dst am t) t' = _ := by lift_value [bsrR16M16Effect]

@[cfg_eval] theorem_by bsrR16M16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (bsrR16M16Effect p len dst am t) t' = _ := by lift_value [bsrR16M16Effect]

@[cfg_eval ↓] theorem bsrR16M16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 2) (bsrR16M16Effect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 2 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [bsrR16M16Effect_components])

@[cfg_eval] theorem_by bsrR32M32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (bsrR32M32Effect p len dst am t) t' = _ := by lift_value [bsrR32M32Effect]

@[cfg_eval] theorem_by bsrR32M32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (bsrR32M32Effect p len dst am t) t' = _ := by lift_value [bsrR32M32Effect]

@[cfg_eval ↓] theorem bsrR32M32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 4) (bsrR32M32Effect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 4 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [bsrR32M32Effect_components])

@[cfg_eval] theorem_by bsrR64M64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (bsrR64M64Effect p len dst am t) t' = _ := by lift_value [bsrR64M64Effect]

@[cfg_eval] theorem_by bsrR64M64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (bsrR64M64Effect p len dst am t) t' = _ := by lift_value [bsrR64M64Effect]

@[cfg_eval ↓] theorem bsrR64M64Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 8) (bsrR64M64Effect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 8 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [bsrR64M64Effect_components])

end X86Proofs.Lift
