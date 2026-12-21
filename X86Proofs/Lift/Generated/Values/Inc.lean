import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Inc.Generated.M.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Inc.Generated.R8.Triple
import X86Proofs.Instructions.Inc.Operation

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by incR16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (incR16Effect p len dst t) t' = _ := by lift_value [incR16Effect, incSpec]

@[cfg_eval] theorem_by incR16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (incR16Effect p len dst t) t' = _ := by lift_value [incR16Effect, incSpec]

@[cfg_eval] theorem_by incR16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (incR16Effect p len dst t) t' = _ := by lift_value [incR16Effect, incSpec]

@[cfg_eval] theorem_by incR16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (incR16Effect p len dst t) t' = _ := by lift_value [incR16Effect, incSpec]

@[cfg_eval] theorem_by incR16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (incR16Effect p len dst t) t' = _ := by lift_value [incR16Effect, incSpec]

@[cfg_eval] theorem_by incR16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (incR16Effect p len dst t) t' = _ := by lift_value [incR16Effect, incSpec]

@[cfg_eval] theorem_by incR16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (incR16Effect p len dst t) t' = _ := by lift_value [incR16Effect, incSpec]

@[cfg_eval] theorem incR16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (incR16Effect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [incR16Effect_components])

@[cfg_eval] theorem_by incR32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (incR32Effect p len dst t) t' = _ := by lift_value [incR32Effect, incSpec]

@[cfg_eval] theorem_by incR32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (incR32Effect p len dst t) t' = _ := by lift_value [incR32Effect, incSpec]

@[cfg_eval] theorem_by incR32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (incR32Effect p len dst t) t' = _ := by lift_value [incR32Effect, incSpec]

@[cfg_eval] theorem_by incR32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (incR32Effect p len dst t) t' = _ := by lift_value [incR32Effect, incSpec]

@[cfg_eval] theorem_by incR32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (incR32Effect p len dst t) t' = _ := by lift_value [incR32Effect, incSpec]

@[cfg_eval] theorem_by incR32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (incR32Effect p len dst t) t' = _ := by lift_value [incR32Effect, incSpec]

@[cfg_eval] theorem_by incR32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (incR32Effect p len dst t) t' = _ := by lift_value [incR32Effect, incSpec]

@[cfg_eval] theorem incR32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (incR32Effect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [incR32Effect_components])

@[cfg_eval] theorem_by incR64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (incR64Effect p dst t) t' = _ := by lift_value [incR64Effect, incSpec]

@[cfg_eval] theorem_by incR64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (incR64Effect p dst t) t' = _ := by lift_value [incR64Effect, incSpec]

@[cfg_eval] theorem_by incR64Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (incR64Effect p dst t) t' = _ := by lift_value [incR64Effect, incSpec]

@[cfg_eval] theorem_by incR64Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (incR64Effect p dst t) t' = _ := by lift_value [incR64Effect, incSpec]

@[cfg_eval] theorem_by incR64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (incR64Effect p dst t) t' = _ := by lift_value [incR64Effect, incSpec]

@[cfg_eval] theorem_by incR64Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (incR64Effect p dst t) t' = _ := by lift_value [incR64Effect, incSpec]

@[cfg_eval] theorem_by incR64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (incR64Effect p dst t) t' = _ := by lift_value [incR64Effect, incSpec]

@[cfg_eval] theorem incR64Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (incR64Effect p dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [incR64Effect_components])

@[cfg_eval] theorem_by incR8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (incR8Effect p len dst t) t' = _ := by lift_value [incR8Effect, incSpec]

@[cfg_eval] theorem_by incR8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (incR8Effect p len dst t) t' = _ := by lift_value [incR8Effect, incSpec]

@[cfg_eval] theorem_by incR8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (incR8Effect p len dst t) t' = _ := by lift_value [incR8Effect, incSpec]

@[cfg_eval] theorem_by incR8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (incR8Effect p len dst t) t' = _ := by lift_value [incR8Effect, incSpec]

@[cfg_eval] theorem_by incR8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (incR8Effect p len dst t) t' = _ := by lift_value [incR8Effect, incSpec]

@[cfg_eval] theorem_by incR8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (incR8Effect p len dst t) t' = _ := by lift_value [incR8Effect, incSpec]

@[cfg_eval] theorem_by incR8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (incR8Effect p len dst t) t' = _ := by lift_value [incR8Effect, incSpec]

@[cfg_eval] theorem incR8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (incR8Effect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [incR8Effect_components])

@[cfg_eval] theorem_by incR8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (incR8NoRexEffect p len dst t) t' = _ := by lift_value [incR8NoRexEffect, incSpec]

@[cfg_eval] theorem_by incR8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (incR8NoRexEffect p len dst t) t' = _ := by lift_value [incR8NoRexEffect, incSpec]

@[cfg_eval] theorem_by incR8NoRexEffect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (incR8NoRexEffect p len dst t) t' = _ := by lift_value [incR8NoRexEffect, incSpec]

@[cfg_eval] theorem_by incR8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (incR8NoRexEffect p len dst t) t' = _ := by lift_value [incR8NoRexEffect, incSpec]

@[cfg_eval] theorem_by incR8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (incR8NoRexEffect p len dst t) t' = _ := by lift_value [incR8NoRexEffect, incSpec]

@[cfg_eval] theorem_by incR8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (incR8NoRexEffect p len dst t) t' = _ := by lift_value [incR8NoRexEffect, incSpec]

@[cfg_eval] theorem_by incR8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (incR8NoRexEffect p len 0 t) t' = _ := by lift_value [incR8NoRexEffect, incSpec, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by incR8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (incR8NoRexEffect p len 1 t) t' = _ := by lift_value [incR8NoRexEffect, incSpec, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by incR8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (incR8NoRexEffect p len 2 t) t' = _ := by lift_value [incR8NoRexEffect, incSpec, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by incR8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (incR8NoRexEffect p len 3 t) t' = _ := by lift_value [incR8NoRexEffect, incSpec, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by incR8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (incR8NoRexEffect p len 4 t) t' = _ := by lift_value [incR8NoRexEffect, incSpec, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by incR8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (incR8NoRexEffect p len 5 t) t' = _ := by lift_value [incR8NoRexEffect, incSpec, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by incR8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (incR8NoRexEffect p len 6 t) t' = _ := by lift_value [incR8NoRexEffect, incSpec, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by incR8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (incR8NoRexEffect p len 7 t) t' = _ := by lift_value [incR8NoRexEffect, incSpec, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem incR8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (incR8NoRexEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [incR8NoRexEffect_components])

@[cfg_eval] theorem_by incMEffect16_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (incMEffect p len 16 am t) t' = _ := by lift_value [incMEffect, incSpec]

@[cfg_eval] theorem_by incMEffect16_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (incMEffect p len 16 am t) t' = _ := by lift_value [incMEffect, incSpec]

@[cfg_eval] theorem_by incMEffect16_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (incMEffect p len 16 am t) t' = _ := by lift_value [incMEffect, incSpec]

@[cfg_eval] theorem_by incMEffect16_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (incMEffect p len 16 am t) t' = _ := by lift_value [incMEffect, incSpec]

@[cfg_eval] theorem_by incMEffect16_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (incMEffect p len 16 am t) t' = _ := by lift_value [incMEffect, incSpec]

@[cfg_eval] theorem_by incMEffect16_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (incMEffect p len 16 am t) t' = _ := by lift_value [incMEffect, incSpec]

@[cfg_eval ↓] theorem_by incMEffect16_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (incMEffect p len 16 am t).writes).external = _ := by lift_value [incMEffect, incSpec]

@[cfg_eval ↓] theorem_by incMEffect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (incMEffect p len 16 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [incMEffect, incSpec]
  · simp only [incMEffect_components]; rfl

@[cfg_eval] theorem_by incMEffect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (incMEffect p len 32 am t) t' = _ := by lift_value [incMEffect, incSpec]

@[cfg_eval] theorem_by incMEffect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (incMEffect p len 32 am t) t' = _ := by lift_value [incMEffect, incSpec]

@[cfg_eval] theorem_by incMEffect32_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (incMEffect p len 32 am t) t' = _ := by lift_value [incMEffect, incSpec]

@[cfg_eval] theorem_by incMEffect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (incMEffect p len 32 am t) t' = _ := by lift_value [incMEffect, incSpec]

@[cfg_eval] theorem_by incMEffect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (incMEffect p len 32 am t) t' = _ := by lift_value [incMEffect, incSpec]

@[cfg_eval] theorem_by incMEffect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (incMEffect p len 32 am t) t' = _ := by lift_value [incMEffect, incSpec]

@[cfg_eval ↓] theorem_by incMEffect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (incMEffect p len 32 am t).writes).external = _ := by lift_value [incMEffect, incSpec]

@[cfg_eval ↓] theorem_by incMEffect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (incMEffect p len 32 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [incMEffect, incSpec]
  · simp only [incMEffect_components]; rfl

@[cfg_eval] theorem_by incMEffect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (incMEffect p len 64 am t) t' = _ := by lift_value [incMEffect, incSpec]

@[cfg_eval] theorem_by incMEffect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (incMEffect p len 64 am t) t' = _ := by lift_value [incMEffect, incSpec]

@[cfg_eval] theorem_by incMEffect64_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (incMEffect p len 64 am t) t' = _ := by lift_value [incMEffect, incSpec]

@[cfg_eval] theorem_by incMEffect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (incMEffect p len 64 am t) t' = _ := by lift_value [incMEffect, incSpec]

@[cfg_eval] theorem_by incMEffect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (incMEffect p len 64 am t) t' = _ := by lift_value [incMEffect, incSpec]

@[cfg_eval] theorem_by incMEffect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (incMEffect p len 64 am t) t' = _ := by lift_value [incMEffect, incSpec]

@[cfg_eval ↓] theorem_by incMEffect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (incMEffect p len 64 am t).writes).external = _ := by lift_value [incMEffect, incSpec]

@[cfg_eval ↓] theorem_by incMEffect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (incMEffect p len 64 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [incMEffect, incSpec]
  · simp only [incMEffect_components]; rfl

@[cfg_eval] theorem_by incMEffect8_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (incMEffect p len 8 am t) t' = _ := by lift_value [incMEffect, incSpec]

@[cfg_eval] theorem_by incMEffect8_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (incMEffect p len 8 am t) t' = _ := by lift_value [incMEffect, incSpec]

@[cfg_eval] theorem_by incMEffect8_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (incMEffect p len 8 am t) t' = _ := by lift_value [incMEffect, incSpec]

@[cfg_eval] theorem_by incMEffect8_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (incMEffect p len 8 am t) t' = _ := by lift_value [incMEffect, incSpec]

@[cfg_eval] theorem_by incMEffect8_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (incMEffect p len 8 am t) t' = _ := by lift_value [incMEffect, incSpec]

@[cfg_eval] theorem_by incMEffect8_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (incMEffect p len 8 am t) t' = _ := by lift_value [incMEffect, incSpec]

@[cfg_eval ↓] theorem_by incMEffect8_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (incMEffect p len 8 am t).writes).external = _ := by lift_value [incMEffect, incSpec]

@[cfg_eval ↓] theorem_by incMEffect8_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (incMEffect p len 8 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [incMEffect, incSpec]
  · simp only [incMEffect_components]; rfl

end X86Proofs.Lift
