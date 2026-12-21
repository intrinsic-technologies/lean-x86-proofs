import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Neg.Generated.M.Triple
import X86Proofs.Instructions.Neg.Generated.R.Triple
import X86Proofs.Instructions.Neg.Generated.R8.Triple

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by negR16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (negR16Effect p len dst t) t' = _ := by lift_value [negR16Effect]

@[cfg_eval] theorem_by negR16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (negR16Effect p len dst t) t' = _ := by lift_value [negR16Effect]

@[cfg_eval] theorem_by negR16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (negR16Effect p len dst t) t' = _ := by lift_value [negR16Effect]

@[cfg_eval] theorem_by negR16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (negR16Effect p len dst t) t' = _ := by lift_value [negR16Effect]

@[cfg_eval] theorem_by negR16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (negR16Effect p len dst t) t' = _ := by lift_value [negR16Effect]

@[cfg_eval] theorem_by negR16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (negR16Effect p len dst t) t' = _ := by lift_value [negR16Effect]

@[cfg_eval] theorem_by negR16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (negR16Effect p len dst t) t' = _ := by lift_value [negR16Effect]

@[cfg_eval] theorem negR16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (negR16Effect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [negR16Effect_components])

@[cfg_eval] theorem_by negR32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (negR32Effect p len dst t) t' = _ := by lift_value [negR32Effect]

@[cfg_eval] theorem_by negR32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (negR32Effect p len dst t) t' = _ := by lift_value [negR32Effect]

@[cfg_eval] theorem_by negR32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (negR32Effect p len dst t) t' = _ := by lift_value [negR32Effect]

@[cfg_eval] theorem_by negR32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (negR32Effect p len dst t) t' = _ := by lift_value [negR32Effect]

@[cfg_eval] theorem_by negR32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (negR32Effect p len dst t) t' = _ := by lift_value [negR32Effect]

@[cfg_eval] theorem_by negR32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (negR32Effect p len dst t) t' = _ := by lift_value [negR32Effect]

@[cfg_eval] theorem_by negR32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (negR32Effect p len dst t) t' = _ := by lift_value [negR32Effect]

@[cfg_eval] theorem negR32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (negR32Effect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [negR32Effect_components])

@[cfg_eval] theorem_by negR64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (negR64Effect p dst t) t' = _ := by lift_value [negR64Effect]

@[cfg_eval] theorem_by negR64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (negR64Effect p dst t) t' = _ := by lift_value [negR64Effect]

@[cfg_eval] theorem_by negR64Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (negR64Effect p dst t) t' = _ := by lift_value [negR64Effect]

@[cfg_eval] theorem_by negR64Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (negR64Effect p dst t) t' = _ := by lift_value [negR64Effect]

@[cfg_eval] theorem_by negR64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (negR64Effect p dst t) t' = _ := by lift_value [negR64Effect]

@[cfg_eval] theorem_by negR64Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (negR64Effect p dst t) t' = _ := by lift_value [negR64Effect]

@[cfg_eval] theorem_by negR64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (negR64Effect p dst t) t' = _ := by lift_value [negR64Effect]

@[cfg_eval] theorem negR64Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (negR64Effect p dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [negR64Effect_components])

@[cfg_eval] theorem_by negR8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (negR8Effect p len dst t) t' = _ := by lift_value [negR8Effect]

@[cfg_eval] theorem_by negR8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (negR8Effect p len dst t) t' = _ := by lift_value [negR8Effect]

@[cfg_eval] theorem_by negR8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (negR8Effect p len dst t) t' = _ := by lift_value [negR8Effect]

@[cfg_eval] theorem_by negR8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (negR8Effect p len dst t) t' = _ := by lift_value [negR8Effect]

@[cfg_eval] theorem_by negR8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (negR8Effect p len dst t) t' = _ := by lift_value [negR8Effect]

@[cfg_eval] theorem_by negR8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (negR8Effect p len dst t) t' = _ := by lift_value [negR8Effect]

@[cfg_eval] theorem_by negR8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (negR8Effect p len dst t) t' = _ := by lift_value [negR8Effect]

@[cfg_eval] theorem negR8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (negR8Effect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [negR8Effect_components])

@[cfg_eval] theorem_by negR8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (negR8NoRexEffect p len dst t) t' = _ := by lift_value [negR8NoRexEffect]

@[cfg_eval] theorem_by negR8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (negR8NoRexEffect p len dst t) t' = _ := by lift_value [negR8NoRexEffect]

@[cfg_eval] theorem_by negR8NoRexEffect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (negR8NoRexEffect p len dst t) t' = _ := by lift_value [negR8NoRexEffect]

@[cfg_eval] theorem_by negR8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (negR8NoRexEffect p len dst t) t' = _ := by lift_value [negR8NoRexEffect]

@[cfg_eval] theorem_by negR8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (negR8NoRexEffect p len dst t) t' = _ := by lift_value [negR8NoRexEffect]

@[cfg_eval] theorem_by negR8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (negR8NoRexEffect p len dst t) t' = _ := by lift_value [negR8NoRexEffect]

@[cfg_eval] theorem_by negR8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (negR8NoRexEffect p len 0 t) t' = _ := by lift_value [negR8NoRexEffect, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by negR8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (negR8NoRexEffect p len 1 t) t' = _ := by lift_value [negR8NoRexEffect, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by negR8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (negR8NoRexEffect p len 2 t) t' = _ := by lift_value [negR8NoRexEffect, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by negR8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (negR8NoRexEffect p len 3 t) t' = _ := by lift_value [negR8NoRexEffect, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by negR8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (negR8NoRexEffect p len 4 t) t' = _ := by lift_value [negR8NoRexEffect, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by negR8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (negR8NoRexEffect p len 5 t) t' = _ := by lift_value [negR8NoRexEffect, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by negR8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (negR8NoRexEffect p len 6 t) t' = _ := by lift_value [negR8NoRexEffect, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by negR8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (negR8NoRexEffect p len 7 t) t' = _ := by lift_value [negR8NoRexEffect, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem negR8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (negR8NoRexEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [negR8NoRexEffect_components])

@[cfg_eval] theorem_by negMEffect16_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (negMEffect p len 16 am t) t' = _ := by lift_value [negMEffect]

@[cfg_eval] theorem_by negMEffect16_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (negMEffect p len 16 am t) t' = _ := by lift_value [negMEffect]

@[cfg_eval] theorem_by negMEffect16_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (negMEffect p len 16 am t) t' = _ := by lift_value [negMEffect]

@[cfg_eval] theorem_by negMEffect16_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (negMEffect p len 16 am t) t' = _ := by lift_value [negMEffect]

@[cfg_eval] theorem_by negMEffect16_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (negMEffect p len 16 am t) t' = _ := by lift_value [negMEffect]

@[cfg_eval] theorem_by negMEffect16_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (negMEffect p len 16 am t) t' = _ := by lift_value [negMEffect]

@[cfg_eval ↓] theorem_by negMEffect16_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (negMEffect p len 16 am t).writes).external = _ := by lift_value [negMEffect]

@[cfg_eval ↓] theorem_by negMEffect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (negMEffect p len 16 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [negMEffect]
  · simp only [negMEffect_components]; rfl

@[cfg_eval] theorem_by negMEffect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (negMEffect p len 32 am t) t' = _ := by lift_value [negMEffect]

@[cfg_eval] theorem_by negMEffect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (negMEffect p len 32 am t) t' = _ := by lift_value [negMEffect]

@[cfg_eval] theorem_by negMEffect32_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (negMEffect p len 32 am t) t' = _ := by lift_value [negMEffect]

@[cfg_eval] theorem_by negMEffect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (negMEffect p len 32 am t) t' = _ := by lift_value [negMEffect]

@[cfg_eval] theorem_by negMEffect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (negMEffect p len 32 am t) t' = _ := by lift_value [negMEffect]

@[cfg_eval] theorem_by negMEffect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (negMEffect p len 32 am t) t' = _ := by lift_value [negMEffect]

@[cfg_eval ↓] theorem_by negMEffect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (negMEffect p len 32 am t).writes).external = _ := by lift_value [negMEffect]

@[cfg_eval ↓] theorem_by negMEffect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (negMEffect p len 32 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [negMEffect]
  · simp only [negMEffect_components]; rfl

@[cfg_eval] theorem_by negMEffect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (negMEffect p len 64 am t) t' = _ := by lift_value [negMEffect]

@[cfg_eval] theorem_by negMEffect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (negMEffect p len 64 am t) t' = _ := by lift_value [negMEffect]

@[cfg_eval] theorem_by negMEffect64_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (negMEffect p len 64 am t) t' = _ := by lift_value [negMEffect]

@[cfg_eval] theorem_by negMEffect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (negMEffect p len 64 am t) t' = _ := by lift_value [negMEffect]

@[cfg_eval] theorem_by negMEffect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (negMEffect p len 64 am t) t' = _ := by lift_value [negMEffect]

@[cfg_eval] theorem_by negMEffect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (negMEffect p len 64 am t) t' = _ := by lift_value [negMEffect]

@[cfg_eval ↓] theorem_by negMEffect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (negMEffect p len 64 am t).writes).external = _ := by lift_value [negMEffect]

@[cfg_eval ↓] theorem_by negMEffect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (negMEffect p len 64 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [negMEffect]
  · simp only [negMEffect_components]; rfl

@[cfg_eval] theorem_by negMEffect8_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (negMEffect p len 8 am t) t' = _ := by lift_value [negMEffect]

@[cfg_eval] theorem_by negMEffect8_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (negMEffect p len 8 am t) t' = _ := by lift_value [negMEffect]

@[cfg_eval] theorem_by negMEffect8_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (negMEffect p len 8 am t) t' = _ := by lift_value [negMEffect]

@[cfg_eval] theorem_by negMEffect8_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (negMEffect p len 8 am t) t' = _ := by lift_value [negMEffect]

@[cfg_eval] theorem_by negMEffect8_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (negMEffect p len 8 am t) t' = _ := by lift_value [negMEffect]

@[cfg_eval] theorem_by negMEffect8_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (negMEffect p len 8 am t) t' = _ := by lift_value [negMEffect]

@[cfg_eval ↓] theorem_by negMEffect8_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (negMEffect p len 8 am t).writes).external = _ := by lift_value [negMEffect]

@[cfg_eval ↓] theorem_by negMEffect8_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (negMEffect p len 8 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [negMEffect]
  · simp only [negMEffect_components]; rfl

end X86Proofs.Lift
