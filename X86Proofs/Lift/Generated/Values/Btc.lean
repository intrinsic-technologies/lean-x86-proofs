import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Bt.Operation
import X86Proofs.Instructions.Btc.Generated.Imm8.Triple
import X86Proofs.Instructions.Btc.Generated.MImm8.Triple
import X86Proofs.Instructions.Btc.Generated.RR.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by btcR16R16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (btcR16R16Effect p len dst src t) t' = _ := by lift_value [btcR16R16Effect, btFlags]

@[cfg_eval] theorem_by btcR16R16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (btcR16R16Effect p len dst src t) t' = _ := by lift_value [btcR16R16Effect, btFlags]

@[cfg_eval] theorem_by btcR16R16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (btcR16R16Effect p len dst src t) t' = _ := by lift_value [btcR16R16Effect, btFlags]

@[cfg_eval] theorem btcR16R16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (btcR16R16Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [btcR16R16Effect_components])

@[cfg_eval] theorem_by btcR32R32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (btcR32R32Effect p len dst src t) t' = _ := by lift_value [btcR32R32Effect, btFlags]

@[cfg_eval] theorem_by btcR32R32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (btcR32R32Effect p len dst src t) t' = _ := by lift_value [btcR32R32Effect, btFlags]

@[cfg_eval] theorem_by btcR32R32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (btcR32R32Effect p len dst src t) t' = _ := by lift_value [btcR32R32Effect, btFlags]

@[cfg_eval] theorem btcR32R32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (btcR32R32Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [btcR32R32Effect_components])

@[cfg_eval] theorem_by btcR64R64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (btcR64R64Effect p len dst src t) t' = _ := by lift_value [btcR64R64Effect, btFlags]

@[cfg_eval] theorem_by btcR64R64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (btcR64R64Effect p len dst src t) t' = _ := by lift_value [btcR64R64Effect, btFlags]

@[cfg_eval] theorem_by btcR64R64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (btcR64R64Effect p len dst src t) t' = _ := by lift_value [btcR64R64Effect, btFlags]

@[cfg_eval] theorem btcR64R64Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (btcR64R64Effect p len dst src) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [btcR64R64Effect_components])

@[cfg_eval] theorem_by btcR16Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (btcR16Imm8Effect p len dst imm t) t' = _ := by lift_value [btcR16Imm8Effect, btFlags]

@[cfg_eval] theorem_by btcR16Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (btcR16Imm8Effect p len dst imm t) t' = _ := by lift_value [btcR16Imm8Effect, btFlags]

@[cfg_eval] theorem_by btcR16Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (btcR16Imm8Effect p len dst imm t) t' = _ := by lift_value [btcR16Imm8Effect, btFlags]

@[cfg_eval] theorem btcR16Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (btcR16Imm8Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [btcR16Imm8Effect_components])

@[cfg_eval] theorem_by btcR32Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (btcR32Imm8Effect p len dst imm t) t' = _ := by lift_value [btcR32Imm8Effect, btFlags]

@[cfg_eval] theorem_by btcR32Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (btcR32Imm8Effect p len dst imm t) t' = _ := by lift_value [btcR32Imm8Effect, btFlags]

@[cfg_eval] theorem_by btcR32Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (btcR32Imm8Effect p len dst imm t) t' = _ := by lift_value [btcR32Imm8Effect, btFlags]

@[cfg_eval] theorem btcR32Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (btcR32Imm8Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [btcR32Imm8Effect_components])

@[cfg_eval] theorem_by btcR64Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (btcR64Imm8Effect p len dst imm t) t' = _ := by lift_value [btcR64Imm8Effect, btFlags]

@[cfg_eval] theorem_by btcR64Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (btcR64Imm8Effect p len dst imm t) t' = _ := by lift_value [btcR64Imm8Effect, btFlags]

@[cfg_eval] theorem_by btcR64Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (btcR64Imm8Effect p len dst imm t) t' = _ := by lift_value [btcR64Imm8Effect, btFlags]

@[cfg_eval] theorem btcR64Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (btcR64Imm8Effect p len dst imm) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [btcR64Imm8Effect_components])

@[cfg_eval] theorem_by btcM16Imm8Effect_CF (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : RamState) :
    (EffectPart.flag .CF).value (btcM16Imm8Effect p len am imm t) t' = _ := by lift_value [btcM16Imm8Effect, btFlags]

@[cfg_eval] theorem_by btcM16Imm8Effect_ZF (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : RamState) :
    (EffectPart.flag .ZF).value (btcM16Imm8Effect p len am imm t) t' = _ := by lift_value [btcM16Imm8Effect, btFlags]

@[cfg_eval ↓] theorem_by btcM16Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (btcM16Imm8Effect p len am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [btcM16Imm8Effect, btFlags]
  · simp only [btcM16Imm8Effect_components]; rfl

@[cfg_eval] theorem_by btcM32Imm8Effect_CF (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : RamState) :
    (EffectPart.flag .CF).value (btcM32Imm8Effect p len am imm t) t' = _ := by lift_value [btcM32Imm8Effect, btFlags]

@[cfg_eval] theorem_by btcM32Imm8Effect_ZF (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : RamState) :
    (EffectPart.flag .ZF).value (btcM32Imm8Effect p len am imm t) t' = _ := by lift_value [btcM32Imm8Effect, btFlags]

@[cfg_eval ↓] theorem_by btcM32Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (btcM32Imm8Effect p len am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [btcM32Imm8Effect, btFlags]
  · simp only [btcM32Imm8Effect_components]; rfl

@[cfg_eval] theorem_by btcM64Imm8Effect_CF (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : RamState) :
    (EffectPart.flag .CF).value (btcM64Imm8Effect p len am imm t) t' = _ := by lift_value [btcM64Imm8Effect, btFlags]

@[cfg_eval] theorem_by btcM64Imm8Effect_ZF (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : RamState) :
    (EffectPart.flag .ZF).value (btcM64Imm8Effect p len am imm t) t' = _ := by lift_value [btcM64Imm8Effect, btFlags]

@[cfg_eval ↓] theorem_by btcM64Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (btcM64Imm8Effect p len am imm) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [btcM64Imm8Effect, btFlags]
  · simp only [btcM64Imm8Effect_components]; rfl

end X86Proofs.Lift
