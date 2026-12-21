import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Bt.Operation
import X86Proofs.Instructions.Bts.Generated.Imm8.Triple
import X86Proofs.Instructions.Bts.Generated.MImm8.Triple
import X86Proofs.Instructions.Bts.Generated.RR.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by btsR16R16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (btsR16R16Effect p len dst src t) t' = _ := by lift_value [btsR16R16Effect, btFlags]

@[cfg_eval] theorem_by btsR16R16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (btsR16R16Effect p len dst src t) t' = _ := by lift_value [btsR16R16Effect, btFlags]

@[cfg_eval] theorem_by btsR16R16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (btsR16R16Effect p len dst src t) t' = _ := by lift_value [btsR16R16Effect, btFlags]

@[cfg_eval] theorem btsR16R16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (btsR16R16Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [btsR16R16Effect_components])

@[cfg_eval] theorem_by btsR32R32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (btsR32R32Effect p len dst src t) t' = _ := by lift_value [btsR32R32Effect, btFlags]

@[cfg_eval] theorem_by btsR32R32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (btsR32R32Effect p len dst src t) t' = _ := by lift_value [btsR32R32Effect, btFlags]

@[cfg_eval] theorem_by btsR32R32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (btsR32R32Effect p len dst src t) t' = _ := by lift_value [btsR32R32Effect, btFlags]

@[cfg_eval] theorem btsR32R32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (btsR32R32Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [btsR32R32Effect_components])

@[cfg_eval] theorem_by btsR64R64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (btsR64R64Effect p len dst src t) t' = _ := by lift_value [btsR64R64Effect, btFlags]

@[cfg_eval] theorem_by btsR64R64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (btsR64R64Effect p len dst src t) t' = _ := by lift_value [btsR64R64Effect, btFlags]

@[cfg_eval] theorem_by btsR64R64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (btsR64R64Effect p len dst src t) t' = _ := by lift_value [btsR64R64Effect, btFlags]

@[cfg_eval] theorem btsR64R64Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (btsR64R64Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [btsR64R64Effect_components])

@[cfg_eval] theorem_by btsR16Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (btsR16Imm8Effect p len dst imm t) t' = _ := by lift_value [btsR16Imm8Effect, btFlags]

@[cfg_eval] theorem_by btsR16Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (btsR16Imm8Effect p len dst imm t) t' = _ := by lift_value [btsR16Imm8Effect, btFlags]

@[cfg_eval] theorem_by btsR16Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (btsR16Imm8Effect p len dst imm t) t' = _ := by lift_value [btsR16Imm8Effect, btFlags]

@[cfg_eval] theorem btsR16Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (btsR16Imm8Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [btsR16Imm8Effect_components])

@[cfg_eval] theorem_by btsR32Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (btsR32Imm8Effect p len dst imm t) t' = _ := by lift_value [btsR32Imm8Effect, btFlags]

@[cfg_eval] theorem_by btsR32Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (btsR32Imm8Effect p len dst imm t) t' = _ := by lift_value [btsR32Imm8Effect, btFlags]

@[cfg_eval] theorem_by btsR32Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (btsR32Imm8Effect p len dst imm t) t' = _ := by lift_value [btsR32Imm8Effect, btFlags]

@[cfg_eval] theorem btsR32Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (btsR32Imm8Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [btsR32Imm8Effect_components])

@[cfg_eval] theorem_by btsR64Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (btsR64Imm8Effect p len dst imm t) t' = _ := by lift_value [btsR64Imm8Effect, btFlags]

@[cfg_eval] theorem_by btsR64Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (btsR64Imm8Effect p len dst imm t) t' = _ := by lift_value [btsR64Imm8Effect, btFlags]

@[cfg_eval] theorem_by btsR64Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (btsR64Imm8Effect p len dst imm t) t' = _ := by lift_value [btsR64Imm8Effect, btFlags]

@[cfg_eval] theorem btsR64Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (btsR64Imm8Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [btsR64Imm8Effect_components])

@[cfg_eval] theorem_by btsM16Imm8Effect_CF (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : RamState) :
    (EffectPart.flag .CF).value (btsM16Imm8Effect p len am imm t) t' = _ := by lift_value [btsM16Imm8Effect, btFlags]

@[cfg_eval] theorem_by btsM16Imm8Effect_ZF (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : RamState) :
    (EffectPart.flag .ZF).value (btsM16Imm8Effect p len am imm t) t' = _ := by lift_value [btsM16Imm8Effect, btFlags]

@[cfg_eval ↓] theorem_by btsM16Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (btsM16Imm8Effect p len am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [btsM16Imm8Effect, btFlags]
  · simp only [btsM16Imm8Effect_components]; rfl

@[cfg_eval] theorem_by btsM32Imm8Effect_CF (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : RamState) :
    (EffectPart.flag .CF).value (btsM32Imm8Effect p len am imm t) t' = _ := by lift_value [btsM32Imm8Effect, btFlags]

@[cfg_eval] theorem_by btsM32Imm8Effect_ZF (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : RamState) :
    (EffectPart.flag .ZF).value (btsM32Imm8Effect p len am imm t) t' = _ := by lift_value [btsM32Imm8Effect, btFlags]

@[cfg_eval ↓] theorem_by btsM32Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (btsM32Imm8Effect p len am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [btsM32Imm8Effect, btFlags]
  · simp only [btsM32Imm8Effect_components]; rfl

@[cfg_eval] theorem_by btsM64Imm8Effect_CF (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : RamState) :
    (EffectPart.flag .CF).value (btsM64Imm8Effect p len am imm t) t' = _ := by lift_value [btsM64Imm8Effect, btFlags]

@[cfg_eval] theorem_by btsM64Imm8Effect_ZF (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : RamState) :
    (EffectPart.flag .ZF).value (btsM64Imm8Effect p len am imm t) t' = _ := by lift_value [btsM64Imm8Effect, btFlags]

@[cfg_eval ↓] theorem_by btsM64Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (btsM64Imm8Effect p len am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [btsM64Imm8Effect, btFlags]
  · simp only [btsM64Imm8Effect_components]; rfl

end X86Proofs.Lift
