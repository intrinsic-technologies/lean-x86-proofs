import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Bt.Operation
import X86Proofs.Instructions.Btr.Generated.Imm8.Triple
import X86Proofs.Instructions.Btr.Generated.MImm8.Triple
import X86Proofs.Instructions.Btr.Generated.RR.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by btrR16R16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (btrR16R16Effect p len dst src t) t' = _ := by lift_value [btrR16R16Effect, btFlags]

@[cfg_eval] theorem_by btrR16R16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (btrR16R16Effect p len dst src t) t' = _ := by lift_value [btrR16R16Effect, btFlags]

@[cfg_eval] theorem_by btrR16R16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (btrR16R16Effect p len dst src t) t' = _ := by lift_value [btrR16R16Effect, btFlags]

@[cfg_eval] theorem btrR16R16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (btrR16R16Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [btrR16R16Effect_components])

@[cfg_eval] theorem_by btrR32R32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (btrR32R32Effect p len dst src t) t' = _ := by lift_value [btrR32R32Effect, btFlags]

@[cfg_eval] theorem_by btrR32R32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (btrR32R32Effect p len dst src t) t' = _ := by lift_value [btrR32R32Effect, btFlags]

@[cfg_eval] theorem_by btrR32R32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (btrR32R32Effect p len dst src t) t' = _ := by lift_value [btrR32R32Effect, btFlags]

@[cfg_eval] theorem btrR32R32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (btrR32R32Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [btrR32R32Effect_components])

@[cfg_eval] theorem_by btrR64R64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (btrR64R64Effect p len dst src t) t' = _ := by lift_value [btrR64R64Effect, btFlags]

@[cfg_eval] theorem_by btrR64R64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (btrR64R64Effect p len dst src t) t' = _ := by lift_value [btrR64R64Effect, btFlags]

@[cfg_eval] theorem_by btrR64R64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (btrR64R64Effect p len dst src t) t' = _ := by lift_value [btrR64R64Effect, btFlags]

@[cfg_eval] theorem btrR64R64Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (btrR64R64Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [btrR64R64Effect_components])

@[cfg_eval] theorem_by btrR16Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (btrR16Imm8Effect p len dst imm t) t' = _ := by lift_value [btrR16Imm8Effect, btFlags]

@[cfg_eval] theorem_by btrR16Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (btrR16Imm8Effect p len dst imm t) t' = _ := by lift_value [btrR16Imm8Effect, btFlags]

@[cfg_eval] theorem_by btrR16Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (btrR16Imm8Effect p len dst imm t) t' = _ := by lift_value [btrR16Imm8Effect, btFlags]

@[cfg_eval] theorem btrR16Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (btrR16Imm8Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [btrR16Imm8Effect_components])

@[cfg_eval] theorem_by btrR32Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (btrR32Imm8Effect p len dst imm t) t' = _ := by lift_value [btrR32Imm8Effect, btFlags]

@[cfg_eval] theorem_by btrR32Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (btrR32Imm8Effect p len dst imm t) t' = _ := by lift_value [btrR32Imm8Effect, btFlags]

@[cfg_eval] theorem_by btrR32Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (btrR32Imm8Effect p len dst imm t) t' = _ := by lift_value [btrR32Imm8Effect, btFlags]

@[cfg_eval] theorem btrR32Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (btrR32Imm8Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [btrR32Imm8Effect_components])

@[cfg_eval] theorem_by btrR64Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (btrR64Imm8Effect p len dst imm t) t' = _ := by lift_value [btrR64Imm8Effect, btFlags]

@[cfg_eval] theorem_by btrR64Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (btrR64Imm8Effect p len dst imm t) t' = _ := by lift_value [btrR64Imm8Effect, btFlags]

@[cfg_eval] theorem_by btrR64Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (btrR64Imm8Effect p len dst imm t) t' = _ := by lift_value [btrR64Imm8Effect, btFlags]

@[cfg_eval] theorem btrR64Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (btrR64Imm8Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [btrR64Imm8Effect_components])

@[cfg_eval] theorem_by btrM16Imm8Effect_CF (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : RamState) :
    (EffectPart.flag .CF).value (btrM16Imm8Effect p len am imm t) t' = _ := by lift_value [btrM16Imm8Effect, btFlags]

@[cfg_eval] theorem_by btrM16Imm8Effect_ZF (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : RamState) :
    (EffectPart.flag .ZF).value (btrM16Imm8Effect p len am imm t) t' = _ := by lift_value [btrM16Imm8Effect, btFlags]

@[cfg_eval ↓] theorem_by btrM16Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (btrM16Imm8Effect p len am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [btrM16Imm8Effect, btFlags]
  · simp only [btrM16Imm8Effect_components]; rfl

@[cfg_eval] theorem_by btrM32Imm8Effect_CF (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : RamState) :
    (EffectPart.flag .CF).value (btrM32Imm8Effect p len am imm t) t' = _ := by lift_value [btrM32Imm8Effect, btFlags]

@[cfg_eval] theorem_by btrM32Imm8Effect_ZF (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : RamState) :
    (EffectPart.flag .ZF).value (btrM32Imm8Effect p len am imm t) t' = _ := by lift_value [btrM32Imm8Effect, btFlags]

@[cfg_eval ↓] theorem_by btrM32Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (btrM32Imm8Effect p len am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [btrM32Imm8Effect, btFlags]
  · simp only [btrM32Imm8Effect_components]; rfl

@[cfg_eval] theorem_by btrM64Imm8Effect_CF (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : RamState) :
    (EffectPart.flag .CF).value (btrM64Imm8Effect p len am imm t) t' = _ := by lift_value [btrM64Imm8Effect, btFlags]

@[cfg_eval] theorem_by btrM64Imm8Effect_ZF (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : RamState) :
    (EffectPart.flag .ZF).value (btrM64Imm8Effect p len am imm t) t' = _ := by lift_value [btrM64Imm8Effect, btFlags]

@[cfg_eval ↓] theorem_by btrM64Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (btrM64Imm8Effect p len am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [btrM64Imm8Effect, btFlags]
  · simp only [btrM64Imm8Effect_components]; rfl

end X86Proofs.Lift
