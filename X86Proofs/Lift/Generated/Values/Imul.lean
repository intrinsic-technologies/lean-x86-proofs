import X86Proofs.Lift.Eval
import X86Proofs.Core.Bits
import X86Proofs.Instructions.Imul.Generated.M.Triple
import X86Proofs.Instructions.Imul.Generated.M8.Triple
import X86Proofs.Instructions.Imul.Generated.R.Triple
import X86Proofs.Instructions.Imul.Generated.R8.Triple
import X86Proofs.Instructions.Imul.Generated.RM.Triple
import X86Proofs.Instructions.Imul.Generated.RMImm32.Triple
import X86Proofs.Instructions.Imul.Generated.RMImm8.Triple
import X86Proofs.Instructions.Imul.Generated.RR.Triple
import X86Proofs.Instructions.Imul.Generated.RRImm32.Triple
import X86Proofs.Instructions.Imul.Generated.RRImm8.Triple
import X86Proofs.Instructions.Imul.Operation
import X86Proofs.Instructions.Mul.Operation

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by imulR16R16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (imulR16R16Effect p len dst src t) t' = _ := by lift_value [imulR16R16Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR16R16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (imulR16R16Effect p len dst src t) t' = _ := by lift_value [imulR16R16Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR16R16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (imulR16R16Effect p len dst src t) t' = _ := by lift_value [imulR16R16Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem imulR16R16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (imulR16R16Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [imulR16R16Effect_components])

@[cfg_eval] theorem_by imulR32R32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (imulR32R32Effect p len dst src t) t' = _ := by lift_value [imulR32R32Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR32R32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (imulR32R32Effect p len dst src t) t' = _ := by lift_value [imulR32R32Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR32R32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (imulR32R32Effect p len dst src t) t' = _ := by lift_value [imulR32R32Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem imulR32R32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (imulR32R32Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [imulR32R32Effect_components])

@[cfg_eval] theorem_by imulR64R64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (imulR64R64Effect p len dst src t) t' = _ := by lift_value [imulR64R64Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR64R64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (imulR64R64Effect p len dst src t) t' = _ := by lift_value [imulR64R64Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR64R64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (imulR64R64Effect p len dst src t) t' = _ := by lift_value [imulR64R64Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem imulR64R64Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (imulR64R64Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [imulR64R64Effect_components])

@[cfg_eval] theorem_by imulR16M16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (imulR16M16Effect p len dst am t) t' = _ := by lift_value [imulR16M16Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR16M16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (imulR16M16Effect p len dst am t) t' = _ := by lift_value [imulR16M16Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR16M16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (imulR16M16Effect p len dst am t) t' = _ := by lift_value [imulR16M16Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval ↓] theorem imulR16M16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 2) (imulR16M16Effect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 2 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [imulR16M16Effect_components])

@[cfg_eval] theorem_by imulR32M32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (imulR32M32Effect p len dst am t) t' = _ := by lift_value [imulR32M32Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR32M32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (imulR32M32Effect p len dst am t) t' = _ := by lift_value [imulR32M32Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR32M32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (imulR32M32Effect p len dst am t) t' = _ := by lift_value [imulR32M32Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval ↓] theorem imulR32M32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 4) (imulR32M32Effect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 4 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [imulR32M32Effect_components])

@[cfg_eval] theorem_by imulR64M64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (imulR64M64Effect p len dst am t) t' = _ := by lift_value [imulR64M64Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR64M64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (imulR64M64Effect p len dst am t) t' = _ := by lift_value [imulR64M64Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR64M64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (imulR64M64Effect p len dst am t) t' = _ := by lift_value [imulR64M64Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval ↓] theorem imulR64M64Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 8) (imulR64M64Effect p len dst am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 8 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [imulR64M64Effect_components])

@[cfg_eval] theorem_by imulR16R16Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (imulR16R16Imm8Effect p len dst src imm t) t' = _ := by lift_value [imulR16R16Imm8Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR16R16Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (imulR16R16Imm8Effect p len dst src imm t) t' = _ := by lift_value [imulR16R16Imm8Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR16R16Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (imulR16R16Imm8Effect p len dst src imm t) t' = _ := by lift_value [imulR16R16Imm8Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem imulR16R16Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (imulR16R16Imm8Effect p len dst src imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [imulR16R16Imm8Effect_components])

@[cfg_eval] theorem_by imulR32R32Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (imulR32R32Imm8Effect p len dst src imm t) t' = _ := by lift_value [imulR32R32Imm8Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR32R32Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (imulR32R32Imm8Effect p len dst src imm t) t' = _ := by lift_value [imulR32R32Imm8Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR32R32Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (imulR32R32Imm8Effect p len dst src imm t) t' = _ := by lift_value [imulR32R32Imm8Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem imulR32R32Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (imulR32R32Imm8Effect p len dst src imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [imulR32R32Imm8Effect_components])

@[cfg_eval] theorem_by imulR64R64Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (imulR64R64Imm8Effect p len dst src imm t) t' = _ := by lift_value [imulR64R64Imm8Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR64R64Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (imulR64R64Imm8Effect p len dst src imm t) t' = _ := by lift_value [imulR64R64Imm8Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR64R64Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (imulR64R64Imm8Effect p len dst src imm t) t' = _ := by lift_value [imulR64R64Imm8Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem imulR64R64Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (imulR64R64Imm8Effect p len dst src imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [imulR64R64Imm8Effect_components])

@[cfg_eval] theorem_by imulR16M16Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (imulR16M16Imm8Effect p len dst am imm t) t' = _ := by lift_value [imulR16M16Imm8Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR16M16Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (imulR16M16Imm8Effect p len dst am imm t) t' = _ := by lift_value [imulR16M16Imm8Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR16M16Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (imulR16M16Imm8Effect p len dst am imm t) t' = _ := by lift_value [imulR16M16Imm8Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval ↓] theorem imulR16M16Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 8) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 2) (imulR16M16Imm8Effect p len dst am imm) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 2 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [imulR16M16Imm8Effect_components])

@[cfg_eval] theorem_by imulR32M32Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (imulR32M32Imm8Effect p len dst am imm t) t' = _ := by lift_value [imulR32M32Imm8Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR32M32Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (imulR32M32Imm8Effect p len dst am imm t) t' = _ := by lift_value [imulR32M32Imm8Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR32M32Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (imulR32M32Imm8Effect p len dst am imm t) t' = _ := by lift_value [imulR32M32Imm8Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval ↓] theorem imulR32M32Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 8) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 4) (imulR32M32Imm8Effect p len dst am imm) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 4 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [imulR32M32Imm8Effect_components])

@[cfg_eval] theorem_by imulR64M64Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (imulR64M64Imm8Effect p len dst am imm t) t' = _ := by lift_value [imulR64M64Imm8Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR64M64Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (imulR64M64Imm8Effect p len dst am imm t) t' = _ := by lift_value [imulR64M64Imm8Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR64M64Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (imulR64M64Imm8Effect p len dst am imm t) t' = _ := by lift_value [imulR64M64Imm8Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval ↓] theorem imulR64M64Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 8) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 8) (imulR64M64Imm8Effect p len dst am imm) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 8 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [imulR64M64Imm8Effect_components])

@[cfg_eval] theorem_by imulR16R16Imm16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (imulR16R16Imm16Effect p len dst src imm t) t' = _ := by lift_value [imulR16R16Imm16Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR16R16Imm16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (imulR16R16Imm16Effect p len dst src imm t) t' = _ := by lift_value [imulR16R16Imm16Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR16R16Imm16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (imulR16R16Imm16Effect p len dst src imm t) t' = _ := by lift_value [imulR16R16Imm16Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem imulR16R16Imm16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 16) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (imulR16R16Imm16Effect p len dst src imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [imulR16R16Imm16Effect_components])

@[cfg_eval] theorem_by imulR32R32Imm32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (imulR32R32Imm32Effect p len dst src imm t) t' = _ := by lift_value [imulR32R32Imm32Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR32R32Imm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (imulR32R32Imm32Effect p len dst src imm t) t' = _ := by lift_value [imulR32R32Imm32Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR32R32Imm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (imulR32R32Imm32Effect p len dst src imm t) t' = _ := by lift_value [imulR32R32Imm32Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem imulR32R32Imm32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (imulR32R32Imm32Effect p len dst src imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [imulR32R32Imm32Effect_components])

@[cfg_eval] theorem_by imulR64R64Imm32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (imulR64R64Imm32Effect p len dst src imm t) t' = _ := by lift_value [imulR64R64Imm32Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR64R64Imm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (imulR64R64Imm32Effect p len dst src imm t) t' = _ := by lift_value [imulR64R64Imm32Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR64R64Imm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (imulR64R64Imm32Effect p len dst src imm t) t' = _ := by lift_value [imulR64R64Imm32Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem imulR64R64Imm32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (imulR64R64Imm32Effect p len dst src imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [imulR64R64Imm32Effect_components])

@[cfg_eval] theorem_by imulR16M16Imm16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (imulR16M16Imm16Effect p len dst am imm t) t' = _ := by lift_value [imulR16M16Imm16Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR16M16Imm16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (imulR16M16Imm16Effect p len dst am imm t) t' = _ := by lift_value [imulR16M16Imm16Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR16M16Imm16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (imulR16M16Imm16Effect p len dst am imm t) t' = _ := by lift_value [imulR16M16Imm16Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval ↓] theorem imulR16M16Imm16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 16) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 2) (imulR16M16Imm16Effect p len dst am imm) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 2 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [imulR16M16Imm16Effect_components])

@[cfg_eval] theorem_by imulR32M32Imm32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (imulR32M32Imm32Effect p len dst am imm t) t' = _ := by lift_value [imulR32M32Imm32Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR32M32Imm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (imulR32M32Imm32Effect p len dst am imm t) t' = _ := by lift_value [imulR32M32Imm32Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR32M32Imm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (imulR32M32Imm32Effect p len dst am imm t) t' = _ := by lift_value [imulR32M32Imm32Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval ↓] theorem imulR32M32Imm32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 32) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 4) (imulR32M32Imm32Effect p len dst am imm) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 4 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [imulR32M32Imm32Effect_components])

@[cfg_eval] theorem_by imulR64M64Imm32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (imulR64M64Imm32Effect p len dst am imm t) t' = _ := by lift_value [imulR64M64Imm32Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR64M64Imm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (imulR64M64Imm32Effect p len dst am imm t) t' = _ := by lift_value [imulR64M64Imm32Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval] theorem_by imulR64M64Imm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (imulR64M64Imm32Effect p len dst am imm t) t' = _ := by lift_value [imulR64M64Imm32Effect, imulFlags, ofInt_toInt_mul]

@[cfg_eval ↓] theorem imulR64M64Imm32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (imm : BitVec 32) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 8) (imulR64M64Imm32Effect p len dst am imm) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 8 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [imulR64M64Imm32Effect_components])

@[cfg_eval] theorem_by imulR16Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (imulR16Effect p len src t) t' = _ := by lift_value [imulR16Effect, imulWideFlags, mulResult_fst]

@[cfg_eval] theorem_by imulR16Effect_rdx {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (imulR16Effect p len src t) t' = _ := by lift_value [imulR16Effect, imulWideFlags, mulResult_fst]

@[cfg_eval] theorem_by imulR16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (imulR16Effect p len src t) t' = _ := by lift_value [imulR16Effect, imulWideFlags, mulResult_fst]

@[cfg_eval] theorem_by imulR16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (imulR16Effect p len src t) t' = _ := by lift_value [imulR16Effect, imulWideFlags, mulResult_fst]

@[cfg_eval] theorem imulR16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (imulR16Effect p len src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [imulR16Effect_components])

@[cfg_eval] theorem_by imulR32Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (imulR32Effect p len src t) t' = _ := by lift_value [imulR32Effect, imulWideFlags, mulResult_fst]

@[cfg_eval] theorem_by imulR32Effect_rdx {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (imulR32Effect p len src t) t' = _ := by lift_value [imulR32Effect, imulWideFlags, mulResult_fst]

@[cfg_eval] theorem_by imulR32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (imulR32Effect p len src t) t' = _ := by lift_value [imulR32Effect, imulWideFlags, mulResult_fst]

@[cfg_eval] theorem_by imulR32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (imulR32Effect p len src t) t' = _ := by lift_value [imulR32Effect, imulWideFlags, mulResult_fst]

@[cfg_eval] theorem imulR32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (imulR32Effect p len src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [imulR32Effect_components])

@[cfg_eval] theorem_by imulR64Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (imulR64Effect p src t) t' = _ := by lift_value [imulR64Effect, imulWideFlags, mulResult_fst]

@[cfg_eval] theorem_by imulR64Effect_rdx {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (imulR64Effect p src t) t' = _ := by lift_value [imulR64Effect, imulWideFlags, mulResult_fst]

@[cfg_eval] theorem_by imulR64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (imulR64Effect p src t) t' = _ := by lift_value [imulR64Effect, imulWideFlags, mulResult_fst]

@[cfg_eval] theorem_by imulR64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (imulR64Effect p src t) t' = _ := by lift_value [imulR64Effect, imulWideFlags, mulResult_fst]

@[cfg_eval] theorem imulR64Effect_exec (code : CodeMap) (p : BitVec 64) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (imulR64Effect p src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [imulR64Effect_components])

@[cfg_eval] theorem_by imulR8Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (imulR8Effect p len src t) t' = _ := by lift_value [imulR8Effect, imulWideFlags, mulResult_fst]

@[cfg_eval] theorem_by imulR8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (imulR8Effect p len src t) t' = _ := by lift_value [imulR8Effect, imulWideFlags, mulResult_fst]

@[cfg_eval] theorem_by imulR8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (imulR8Effect p len src t) t' = _ := by lift_value [imulR8Effect, imulWideFlags, mulResult_fst]

@[cfg_eval] theorem imulR8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (imulR8Effect p len src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [imulR8Effect_components])

@[cfg_eval] theorem_by imulR8NoRexEffect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (imulR8NoRexEffect p len src t) t' = _ := by lift_value [imulR8NoRexEffect, imulWideFlags, mulResult_fst]

@[cfg_eval] theorem_by imulR8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (imulR8NoRexEffect p len src t) t' = _ := by lift_value [imulR8NoRexEffect, imulWideFlags, mulResult_fst]

@[cfg_eval] theorem_by imulR8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (imulR8NoRexEffect p len src t) t' = _ := by lift_value [imulR8NoRexEffect, imulWideFlags, mulResult_fst]

@[cfg_eval] theorem imulR8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 3) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (imulR8NoRexEffect p len src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [imulR8NoRexEffect_components])

@[cfg_eval] theorem_by imulM16Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (imulM16Effect p len am t) t' = _ := by lift_value [imulM16Effect, imulWideFlags, mulResult_fst]

@[cfg_eval] theorem_by imulM16Effect_rdx {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (imulM16Effect p len am t) t' = _ := by lift_value [imulM16Effect, imulWideFlags, mulResult_fst]

@[cfg_eval] theorem_by imulM16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (imulM16Effect p len am t) t' = _ := by lift_value [imulM16Effect, imulWideFlags, mulResult_fst]

@[cfg_eval] theorem_by imulM16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (imulM16Effect p len am t) t' = _ := by lift_value [imulM16Effect, imulWideFlags, mulResult_fst]

@[cfg_eval ↓] theorem imulM16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 2) (imulM16Effect p len am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 2 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [imulM16Effect_components])

@[cfg_eval] theorem_by imulM32Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (imulM32Effect p len am t) t' = _ := by lift_value [imulM32Effect, imulWideFlags, mulResult_fst]

@[cfg_eval] theorem_by imulM32Effect_rdx {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (imulM32Effect p len am t) t' = _ := by lift_value [imulM32Effect, imulWideFlags, mulResult_fst]

@[cfg_eval] theorem_by imulM32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (imulM32Effect p len am t) t' = _ := by lift_value [imulM32Effect, imulWideFlags, mulResult_fst]

@[cfg_eval] theorem_by imulM32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (imulM32Effect p len am t) t' = _ := by lift_value [imulM32Effect, imulWideFlags, mulResult_fst]

@[cfg_eval ↓] theorem imulM32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 4) (imulM32Effect p len am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 4 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [imulM32Effect_components])

@[cfg_eval] theorem_by imulM64Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (imulM64Effect p len am t) t' = _ := by lift_value [imulM64Effect, imulWideFlags, mulResult_fst]

@[cfg_eval] theorem_by imulM64Effect_rdx {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (imulM64Effect p len am t) t' = _ := by lift_value [imulM64Effect, imulWideFlags, mulResult_fst]

@[cfg_eval] theorem_by imulM64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (imulM64Effect p len am t) t' = _ := by lift_value [imulM64Effect, imulWideFlags, mulResult_fst]

@[cfg_eval] theorem_by imulM64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (imulM64Effect p len am t) t' = _ := by lift_value [imulM64Effect, imulWideFlags, mulResult_fst]

@[cfg_eval ↓] theorem imulM64Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 8) (imulM64Effect p len am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 8 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [imulM64Effect_components])

@[cfg_eval] theorem_by imulM8Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (imulM8Effect p len am t) t' = _ := by lift_value [imulM8Effect, imulWideFlags, mulResult_fst]

@[cfg_eval] theorem_by imulM8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (imulM8Effect p len am t) t' = _ := by lift_value [imulM8Effect, imulWideFlags, mulResult_fst]

@[cfg_eval] theorem_by imulM8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (imulM8Effect p len am t) t' = _ := by lift_value [imulM8Effect, imulWideFlags, mulResult_fst]

@[cfg_eval ↓] theorem imulM8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 1) (imulM8Effect p len am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 1 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [imulM8Effect_components])

end X86Proofs.Lift
