import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Cmov.Generated.RM.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Lift.IR
import X86Proofs.Lift.Lemma.Lockstep

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by cmovR16R16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (cc : BitVec 4) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags (condHolds cc) (cmovR16R16Effect p len dst src) t) t' = _ := by lift_value [cmovR16R16Effect, atFlags]

@[cfg_eval] theorem cmovR16R16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (cc : BitVec 4) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags (condHolds cc) (cmovR16R16Effect p len dst src)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, cmovR16R16Effect_components])

@[cfg_eval] theorem_by cmovR32R32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (cc : BitVec 4) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags (condHolds cc) (cmovR32R32Effect p len dst src) t) t' = _ := by lift_value [cmovR32R32Effect, atFlags]

@[cfg_eval] theorem cmovR32R32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (cc : BitVec 4) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags (condHolds cc) (cmovR32R32Effect p len dst src)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, cmovR32R32Effect_components])

@[cfg_eval] theorem_by cmovR64R64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (cc : BitVec 4) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags (condHolds cc) (cmovR64R64Effect p len dst src) t) t' = _ := by lift_value [cmovR64R64Effect, atFlags]

@[cfg_eval] theorem cmovR64R64Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (cc : BitVec 4) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags (condHolds cc) (cmovR64R64Effect p len dst src)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, cmovR64R64Effect_components])

@[cfg_eval] theorem_by cmovR16M16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (cc : BitVec 4) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags (condHolds cc) (cmovR16M16Effect p len dst am) t) t' = _ := by lift_value [cmovR16M16Effect, atFlags]

@[cfg_eval ↓] theorem cmovR16M16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (cc : BitVec 4) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 2) (atFlags (condHolds cc) (cmovR16M16Effect p len dst am)) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 2 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [atFlags, cmovR16M16Effect_components])

@[cfg_eval] theorem_by cmovR32M32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (cc : BitVec 4) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags (condHolds cc) (cmovR32M32Effect p len dst am) t) t' = _ := by lift_value [cmovR32M32Effect, atFlags]

@[cfg_eval ↓] theorem cmovR32M32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (cc : BitVec 4) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 4) (atFlags (condHolds cc) (cmovR32M32Effect p len dst am)) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 4 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [atFlags, cmovR32M32Effect_components])

@[cfg_eval] theorem_by cmovR64M64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (cc : BitVec 4) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags (condHolds cc) (cmovR64M64Effect p len dst am) t) t' = _ := by lift_value [cmovR64M64Effect, atFlags]

@[cfg_eval ↓] theorem cmovR64M64Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (cc : BitVec 4) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 8) (atFlags (condHolds cc) (cmovR64M64Effect p len dst am)) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 8 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [atFlags, cmovR64M64Effect_components])

end X86Proofs.Lift
