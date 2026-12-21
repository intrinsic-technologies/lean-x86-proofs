import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Dec.Generated.M.Triple
import X86Proofs.Instructions.Dec.Generated.R.Triple
import X86Proofs.Instructions.Dec.Generated.R8.Triple
import X86Proofs.Instructions.Dec.Operation

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by decR16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (decR16Effect p len dst t) t' = _ := by lift_value [decR16Effect, decSpec]

@[cfg_eval] theorem_by decR16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (decR16Effect p len dst t) t' = _ := by lift_value [decR16Effect, decSpec]

@[cfg_eval] theorem_by decR16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (decR16Effect p len dst t) t' = _ := by lift_value [decR16Effect, decSpec]

@[cfg_eval] theorem_by decR16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (decR16Effect p len dst t) t' = _ := by lift_value [decR16Effect, decSpec]

@[cfg_eval] theorem_by decR16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (decR16Effect p len dst t) t' = _ := by lift_value [decR16Effect, decSpec]

@[cfg_eval] theorem_by decR16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (decR16Effect p len dst t) t' = _ := by lift_value [decR16Effect, decSpec]

@[cfg_eval] theorem_by decR16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (decR16Effect p len dst t) t' = _ := by lift_value [decR16Effect, decSpec]

@[cfg_eval] theorem decR16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (decR16Effect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [decR16Effect_components])

@[cfg_eval] theorem_by decR32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (decR32Effect p len dst t) t' = _ := by lift_value [decR32Effect, decSpec]

@[cfg_eval] theorem_by decR32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (decR32Effect p len dst t) t' = _ := by lift_value [decR32Effect, decSpec]

@[cfg_eval] theorem_by decR32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (decR32Effect p len dst t) t' = _ := by lift_value [decR32Effect, decSpec]

@[cfg_eval] theorem_by decR32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (decR32Effect p len dst t) t' = _ := by lift_value [decR32Effect, decSpec]

@[cfg_eval] theorem_by decR32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (decR32Effect p len dst t) t' = _ := by lift_value [decR32Effect, decSpec]

@[cfg_eval] theorem_by decR32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (decR32Effect p len dst t) t' = _ := by lift_value [decR32Effect, decSpec]

@[cfg_eval] theorem_by decR32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (decR32Effect p len dst t) t' = _ := by lift_value [decR32Effect, decSpec]

@[cfg_eval] theorem decR32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (decR32Effect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [decR32Effect_components])

@[cfg_eval] theorem_by decR64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (decR64Effect p dst t) t' = _ := by lift_value [decR64Effect, decSpec]

@[cfg_eval] theorem_by decR64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (decR64Effect p dst t) t' = _ := by lift_value [decR64Effect, decSpec]

@[cfg_eval] theorem_by decR64Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (decR64Effect p dst t) t' = _ := by lift_value [decR64Effect, decSpec]

@[cfg_eval] theorem_by decR64Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (decR64Effect p dst t) t' = _ := by lift_value [decR64Effect, decSpec]

@[cfg_eval] theorem_by decR64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (decR64Effect p dst t) t' = _ := by lift_value [decR64Effect, decSpec]

@[cfg_eval] theorem_by decR64Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (decR64Effect p dst t) t' = _ := by lift_value [decR64Effect, decSpec]

@[cfg_eval] theorem_by decR64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (decR64Effect p dst t) t' = _ := by lift_value [decR64Effect, decSpec]

@[cfg_eval] theorem decR64Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (decR64Effect p dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [decR64Effect_components])

@[cfg_eval] theorem_by decR8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (decR8Effect p len dst t) t' = _ := by lift_value [decR8Effect, decSpec]

@[cfg_eval] theorem_by decR8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (decR8Effect p len dst t) t' = _ := by lift_value [decR8Effect, decSpec]

@[cfg_eval] theorem_by decR8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (decR8Effect p len dst t) t' = _ := by lift_value [decR8Effect, decSpec]

@[cfg_eval] theorem_by decR8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (decR8Effect p len dst t) t' = _ := by lift_value [decR8Effect, decSpec]

@[cfg_eval] theorem_by decR8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (decR8Effect p len dst t) t' = _ := by lift_value [decR8Effect, decSpec]

@[cfg_eval] theorem_by decR8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (decR8Effect p len dst t) t' = _ := by lift_value [decR8Effect, decSpec]

@[cfg_eval] theorem_by decR8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (decR8Effect p len dst t) t' = _ := by lift_value [decR8Effect, decSpec]

@[cfg_eval] theorem decR8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (decR8Effect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [decR8Effect_components])

@[cfg_eval] theorem_by decR8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (decR8NoRexEffect p len dst t) t' = _ := by lift_value [decR8NoRexEffect, decSpec]

@[cfg_eval] theorem_by decR8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (decR8NoRexEffect p len dst t) t' = _ := by lift_value [decR8NoRexEffect, decSpec]

@[cfg_eval] theorem_by decR8NoRexEffect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (decR8NoRexEffect p len dst t) t' = _ := by lift_value [decR8NoRexEffect, decSpec]

@[cfg_eval] theorem_by decR8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (decR8NoRexEffect p len dst t) t' = _ := by lift_value [decR8NoRexEffect, decSpec]

@[cfg_eval] theorem_by decR8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (decR8NoRexEffect p len dst t) t' = _ := by lift_value [decR8NoRexEffect, decSpec]

@[cfg_eval] theorem_by decR8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (decR8NoRexEffect p len dst t) t' = _ := by lift_value [decR8NoRexEffect, decSpec]

@[cfg_eval] theorem_by decR8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (decR8NoRexEffect p len 0 t) t' = _ := by lift_value [decR8NoRexEffect, decSpec, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by decR8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (decR8NoRexEffect p len 1 t) t' = _ := by lift_value [decR8NoRexEffect, decSpec, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by decR8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (decR8NoRexEffect p len 2 t) t' = _ := by lift_value [decR8NoRexEffect, decSpec, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by decR8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (decR8NoRexEffect p len 3 t) t' = _ := by lift_value [decR8NoRexEffect, decSpec, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by decR8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (decR8NoRexEffect p len 4 t) t' = _ := by lift_value [decR8NoRexEffect, decSpec, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by decR8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (decR8NoRexEffect p len 5 t) t' = _ := by lift_value [decR8NoRexEffect, decSpec, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by decR8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (decR8NoRexEffect p len 6 t) t' = _ := by lift_value [decR8NoRexEffect, decSpec, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by decR8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (decR8NoRexEffect p len 7 t) t' = _ := by lift_value [decR8NoRexEffect, decSpec, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem decR8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (decR8NoRexEffect p len dst) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [decR8NoRexEffect_components])

@[cfg_eval] theorem_by decMEffect16_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (decMEffect p len 16 am t) t' = _ := by lift_value [decMEffect, decSpec]

@[cfg_eval] theorem_by decMEffect16_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (decMEffect p len 16 am t) t' = _ := by lift_value [decMEffect, decSpec]

@[cfg_eval] theorem_by decMEffect16_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (decMEffect p len 16 am t) t' = _ := by lift_value [decMEffect, decSpec]

@[cfg_eval] theorem_by decMEffect16_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (decMEffect p len 16 am t) t' = _ := by lift_value [decMEffect, decSpec]

@[cfg_eval] theorem_by decMEffect16_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (decMEffect p len 16 am t) t' = _ := by lift_value [decMEffect, decSpec]

@[cfg_eval] theorem_by decMEffect16_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (decMEffect p len 16 am t) t' = _ := by lift_value [decMEffect, decSpec]

@[cfg_eval ↓] theorem_by decMEffect16_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (decMEffect p len 16 am t).writes).external = _ := by lift_value [decMEffect, decSpec]

@[cfg_eval ↓] theorem_by decMEffect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (decMEffect p len 16 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [decMEffect, decSpec]
  · simp only [decMEffect_components]; rfl

@[cfg_eval] theorem_by decMEffect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (decMEffect p len 32 am t) t' = _ := by lift_value [decMEffect, decSpec]

@[cfg_eval] theorem_by decMEffect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (decMEffect p len 32 am t) t' = _ := by lift_value [decMEffect, decSpec]

@[cfg_eval] theorem_by decMEffect32_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (decMEffect p len 32 am t) t' = _ := by lift_value [decMEffect, decSpec]

@[cfg_eval] theorem_by decMEffect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (decMEffect p len 32 am t) t' = _ := by lift_value [decMEffect, decSpec]

@[cfg_eval] theorem_by decMEffect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (decMEffect p len 32 am t) t' = _ := by lift_value [decMEffect, decSpec]

@[cfg_eval] theorem_by decMEffect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (decMEffect p len 32 am t) t' = _ := by lift_value [decMEffect, decSpec]

@[cfg_eval ↓] theorem_by decMEffect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (decMEffect p len 32 am t).writes).external = _ := by lift_value [decMEffect, decSpec]

@[cfg_eval ↓] theorem_by decMEffect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (decMEffect p len 32 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [decMEffect, decSpec]
  · simp only [decMEffect_components]; rfl

@[cfg_eval] theorem_by decMEffect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (decMEffect p len 64 am t) t' = _ := by lift_value [decMEffect, decSpec]

@[cfg_eval] theorem_by decMEffect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (decMEffect p len 64 am t) t' = _ := by lift_value [decMEffect, decSpec]

@[cfg_eval] theorem_by decMEffect64_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (decMEffect p len 64 am t) t' = _ := by lift_value [decMEffect, decSpec]

@[cfg_eval] theorem_by decMEffect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (decMEffect p len 64 am t) t' = _ := by lift_value [decMEffect, decSpec]

@[cfg_eval] theorem_by decMEffect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (decMEffect p len 64 am t) t' = _ := by lift_value [decMEffect, decSpec]

@[cfg_eval] theorem_by decMEffect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (decMEffect p len 64 am t) t' = _ := by lift_value [decMEffect, decSpec]

@[cfg_eval ↓] theorem_by decMEffect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (decMEffect p len 64 am t).writes).external = _ := by lift_value [decMEffect, decSpec]

@[cfg_eval ↓] theorem_by decMEffect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (decMEffect p len 64 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [decMEffect, decSpec]
  · simp only [decMEffect_components]; rfl

@[cfg_eval] theorem_by decMEffect8_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (decMEffect p len 8 am t) t' = _ := by lift_value [decMEffect, decSpec]

@[cfg_eval] theorem_by decMEffect8_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (decMEffect p len 8 am t) t' = _ := by lift_value [decMEffect, decSpec]

@[cfg_eval] theorem_by decMEffect8_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (decMEffect p len 8 am t) t' = _ := by lift_value [decMEffect, decSpec]

@[cfg_eval] theorem_by decMEffect8_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (decMEffect p len 8 am t) t' = _ := by lift_value [decMEffect, decSpec]

@[cfg_eval] theorem_by decMEffect8_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (decMEffect p len 8 am t) t' = _ := by lift_value [decMEffect, decSpec]

@[cfg_eval] theorem_by decMEffect8_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (decMEffect p len 8 am t) t' = _ := by lift_value [decMEffect, decSpec]

@[cfg_eval ↓] theorem_by decMEffect8_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (decMEffect p len 8 am t).writes).external = _ := by lift_value [decMEffect, decSpec]

@[cfg_eval ↓] theorem_by decMEffect8_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (decMEffect p len 8 am) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [decMEffect, decSpec]
  · simp only [decMEffect_components]; rfl

end X86Proofs.Lift
