import X86Proofs.Lift.Eval
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Sbb.Generated.AccImm32.Triple
import X86Proofs.Instructions.Sbb.Generated.AccImm8.Triple
import X86Proofs.Instructions.Sbb.Generated.Imm32.Triple
import X86Proofs.Instructions.Sbb.Generated.Imm8.Triple
import X86Proofs.Instructions.Sbb.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Sbb.Generated.M8R8.Triple
import X86Proofs.Instructions.Sbb.Generated.MImm32.Triple
import X86Proofs.Instructions.Sbb.Generated.MImm8.Triple
import X86Proofs.Instructions.Sbb.Generated.MR.Triple
import X86Proofs.Instructions.Sbb.Generated.R8.Triple
import X86Proofs.Instructions.Sbb.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Sbb.Generated.R8M8.Triple
import X86Proofs.Instructions.Sbb.Generated.RM.Triple
import X86Proofs.Instructions.Sbb.Generated.RR.Triple
import X86Proofs.Lift.IR
import X86Proofs.Lift.Lemma.Lockstep

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by sbbR16R16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags StatusFlags.CF (sbbR16R16Effect p len dst src) t) t' = _ := by lift_value [sbbR16R16Effect, atFlags]

@[cfg_eval] theorem_by sbbR16R16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbR16R16Effect p len dst src) t) t' = _ := by lift_value [sbbR16R16Effect, atFlags]

@[cfg_eval] theorem_by sbbR16R16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbR16R16Effect p len dst src) t) t' = _ := by lift_value [sbbR16R16Effect, atFlags]

@[cfg_eval] theorem_by sbbR16R16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbR16R16Effect p len dst src) t) t' = _ := by lift_value [sbbR16R16Effect, atFlags]

@[cfg_eval] theorem_by sbbR16R16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbR16R16Effect p len dst src) t) t' = _ := by lift_value [sbbR16R16Effect, atFlags]

@[cfg_eval] theorem_by sbbR16R16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbR16R16Effect p len dst src) t) t' = _ := by lift_value [sbbR16R16Effect, atFlags]

@[cfg_eval] theorem_by sbbR16R16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbR16R16Effect p len dst src) t) t' = _ := by lift_value [sbbR16R16Effect, atFlags]

@[cfg_eval] theorem sbbR16R16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (sbbR16R16Effect p len dst src)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, sbbR16R16Effect_components])

@[cfg_eval] theorem_by sbbR32R32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags StatusFlags.CF (sbbR32R32Effect p len dst src) t) t' = _ := by lift_value [sbbR32R32Effect, atFlags]

@[cfg_eval] theorem_by sbbR32R32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbR32R32Effect p len dst src) t) t' = _ := by lift_value [sbbR32R32Effect, atFlags]

@[cfg_eval] theorem_by sbbR32R32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbR32R32Effect p len dst src) t) t' = _ := by lift_value [sbbR32R32Effect, atFlags]

@[cfg_eval] theorem_by sbbR32R32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbR32R32Effect p len dst src) t) t' = _ := by lift_value [sbbR32R32Effect, atFlags]

@[cfg_eval] theorem_by sbbR32R32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbR32R32Effect p len dst src) t) t' = _ := by lift_value [sbbR32R32Effect, atFlags]

@[cfg_eval] theorem_by sbbR32R32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbR32R32Effect p len dst src) t) t' = _ := by lift_value [sbbR32R32Effect, atFlags]

@[cfg_eval] theorem_by sbbR32R32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbR32R32Effect p len dst src) t) t' = _ := by lift_value [sbbR32R32Effect, atFlags]

@[cfg_eval] theorem sbbR32R32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (sbbR32R32Effect p len dst src)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, sbbR32R32Effect_components])

@[cfg_eval] theorem_by sbbR64R64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags StatusFlags.CF (sbbR64R64Effect p dst src) t) t' = _ := by lift_value [sbbR64R64Effect, atFlags]

@[cfg_eval] theorem_by sbbR64R64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbR64R64Effect p dst src) t) t' = _ := by lift_value [sbbR64R64Effect, atFlags]

@[cfg_eval] theorem_by sbbR64R64Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbR64R64Effect p dst src) t) t' = _ := by lift_value [sbbR64R64Effect, atFlags]

@[cfg_eval] theorem_by sbbR64R64Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbR64R64Effect p dst src) t) t' = _ := by lift_value [sbbR64R64Effect, atFlags]

@[cfg_eval] theorem_by sbbR64R64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbR64R64Effect p dst src) t) t' = _ := by lift_value [sbbR64R64Effect, atFlags]

@[cfg_eval] theorem_by sbbR64R64Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbR64R64Effect p dst src) t) t' = _ := by lift_value [sbbR64R64Effect, atFlags]

@[cfg_eval] theorem_by sbbR64R64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbR64R64Effect p dst src) t) t' = _ := by lift_value [sbbR64R64Effect, atFlags]

@[cfg_eval] theorem sbbR64R64Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (sbbR64R64Effect p dst src)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, sbbR64R64Effect_components])

@[cfg_eval] theorem_by sbbR8R8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags StatusFlags.CF (sbbR8R8Effect p len dst src) t) t' = _ := by lift_value [sbbR8R8Effect, atFlags]

@[cfg_eval] theorem_by sbbR8R8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbR8R8Effect p len dst src) t) t' = _ := by lift_value [sbbR8R8Effect, atFlags]

@[cfg_eval] theorem_by sbbR8R8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbR8R8Effect p len dst src) t) t' = _ := by lift_value [sbbR8R8Effect, atFlags]

@[cfg_eval] theorem_by sbbR8R8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbR8R8Effect p len dst src) t) t' = _ := by lift_value [sbbR8R8Effect, atFlags]

@[cfg_eval] theorem_by sbbR8R8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbR8R8Effect p len dst src) t) t' = _ := by lift_value [sbbR8R8Effect, atFlags]

@[cfg_eval] theorem_by sbbR8R8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbR8R8Effect p len dst src) t) t' = _ := by lift_value [sbbR8R8Effect, atFlags]

@[cfg_eval] theorem_by sbbR8R8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbR8R8Effect p len dst src) t) t' = _ := by lift_value [sbbR8R8Effect, atFlags]

@[cfg_eval] theorem sbbR8R8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (sbbR8R8Effect p len dst src)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, sbbR8R8Effect_components])

@[cfg_eval] theorem_by sbbR8R8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbR8R8NoRexEffect p len dst src) t) t' = _ := by lift_value [sbbR8R8NoRexEffect, atFlags]

@[cfg_eval] theorem_by sbbR8R8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbR8R8NoRexEffect p len dst src) t) t' = _ := by lift_value [sbbR8R8NoRexEffect, atFlags]

@[cfg_eval] theorem_by sbbR8R8NoRexEffect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbR8R8NoRexEffect p len dst src) t) t' = _ := by lift_value [sbbR8R8NoRexEffect, atFlags]

@[cfg_eval] theorem_by sbbR8R8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbR8R8NoRexEffect p len dst src) t) t' = _ := by lift_value [sbbR8R8NoRexEffect, atFlags]

@[cfg_eval] theorem_by sbbR8R8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbR8R8NoRexEffect p len dst src) t) t' = _ := by lift_value [sbbR8R8NoRexEffect, atFlags]

@[cfg_eval] theorem_by sbbR8R8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbR8R8NoRexEffect p len dst src) t) t' = _ := by lift_value [sbbR8R8NoRexEffect, atFlags]

@[cfg_eval] theorem_by sbbR8R8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (atFlags StatusFlags.CF (sbbR8R8NoRexEffect p len 0 src) t) t' = _ := by lift_value [sbbR8R8NoRexEffect, atFlags, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by sbbR8R8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (atFlags StatusFlags.CF (sbbR8R8NoRexEffect p len 1 src) t) t' = _ := by lift_value [sbbR8R8NoRexEffect, atFlags, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by sbbR8R8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (atFlags StatusFlags.CF (sbbR8R8NoRexEffect p len 2 src) t) t' = _ := by lift_value [sbbR8R8NoRexEffect, atFlags, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by sbbR8R8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (atFlags StatusFlags.CF (sbbR8R8NoRexEffect p len 3 src) t) t' = _ := by lift_value [sbbR8R8NoRexEffect, atFlags, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by sbbR8R8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (atFlags StatusFlags.CF (sbbR8R8NoRexEffect p len 4 src) t) t' = _ := by lift_value [sbbR8R8NoRexEffect, atFlags, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by sbbR8R8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (atFlags StatusFlags.CF (sbbR8R8NoRexEffect p len 5 src) t) t' = _ := by lift_value [sbbR8R8NoRexEffect, atFlags, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by sbbR8R8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (atFlags StatusFlags.CF (sbbR8R8NoRexEffect p len 6 src) t) t' = _ := by lift_value [sbbR8R8NoRexEffect, atFlags, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by sbbR8R8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (atFlags StatusFlags.CF (sbbR8R8NoRexEffect p len 7 src) t) t' = _ := by lift_value [sbbR8R8NoRexEffect, atFlags, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem sbbR8R8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (sbbR8R8NoRexEffect p len dst src)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, sbbR8R8NoRexEffect_components])

@[cfg_eval] theorem_by sbbR16Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags StatusFlags.CF (sbbR16Imm8Effect p len dst imm) t) t' = _ := by lift_value [sbbR16Imm8Effect, atFlags]

@[cfg_eval] theorem_by sbbR16Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbR16Imm8Effect p len dst imm) t) t' = _ := by lift_value [sbbR16Imm8Effect, atFlags]

@[cfg_eval] theorem_by sbbR16Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbR16Imm8Effect p len dst imm) t) t' = _ := by lift_value [sbbR16Imm8Effect, atFlags]

@[cfg_eval] theorem_by sbbR16Imm8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbR16Imm8Effect p len dst imm) t) t' = _ := by lift_value [sbbR16Imm8Effect, atFlags]

@[cfg_eval] theorem_by sbbR16Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbR16Imm8Effect p len dst imm) t) t' = _ := by lift_value [sbbR16Imm8Effect, atFlags]

@[cfg_eval] theorem_by sbbR16Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbR16Imm8Effect p len dst imm) t) t' = _ := by lift_value [sbbR16Imm8Effect, atFlags]

@[cfg_eval] theorem_by sbbR16Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbR16Imm8Effect p len dst imm) t) t' = _ := by lift_value [sbbR16Imm8Effect, atFlags]

@[cfg_eval] theorem sbbR16Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (sbbR16Imm8Effect p len dst imm)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, sbbR16Imm8Effect_components])

@[cfg_eval] theorem_by sbbR32Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags StatusFlags.CF (sbbR32Imm8Effect p len dst imm) t) t' = _ := by lift_value [sbbR32Imm8Effect, atFlags]

@[cfg_eval] theorem_by sbbR32Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbR32Imm8Effect p len dst imm) t) t' = _ := by lift_value [sbbR32Imm8Effect, atFlags]

@[cfg_eval] theorem_by sbbR32Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbR32Imm8Effect p len dst imm) t) t' = _ := by lift_value [sbbR32Imm8Effect, atFlags]

@[cfg_eval] theorem_by sbbR32Imm8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbR32Imm8Effect p len dst imm) t) t' = _ := by lift_value [sbbR32Imm8Effect, atFlags]

@[cfg_eval] theorem_by sbbR32Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbR32Imm8Effect p len dst imm) t) t' = _ := by lift_value [sbbR32Imm8Effect, atFlags]

@[cfg_eval] theorem_by sbbR32Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbR32Imm8Effect p len dst imm) t) t' = _ := by lift_value [sbbR32Imm8Effect, atFlags]

@[cfg_eval] theorem_by sbbR32Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbR32Imm8Effect p len dst imm) t) t' = _ := by lift_value [sbbR32Imm8Effect, atFlags]

@[cfg_eval] theorem sbbR32Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (sbbR32Imm8Effect p len dst imm)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, sbbR32Imm8Effect_components])

@[cfg_eval] theorem_by sbbR64Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags StatusFlags.CF (sbbR64Imm8Effect p dst imm) t) t' = _ := by lift_value [sbbR64Imm8Effect, atFlags]

@[cfg_eval] theorem_by sbbR64Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbR64Imm8Effect p dst imm) t) t' = _ := by lift_value [sbbR64Imm8Effect, atFlags]

@[cfg_eval] theorem_by sbbR64Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbR64Imm8Effect p dst imm) t) t' = _ := by lift_value [sbbR64Imm8Effect, atFlags]

@[cfg_eval] theorem_by sbbR64Imm8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbR64Imm8Effect p dst imm) t) t' = _ := by lift_value [sbbR64Imm8Effect, atFlags]

@[cfg_eval] theorem_by sbbR64Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbR64Imm8Effect p dst imm) t) t' = _ := by lift_value [sbbR64Imm8Effect, atFlags]

@[cfg_eval] theorem_by sbbR64Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbR64Imm8Effect p dst imm) t) t' = _ := by lift_value [sbbR64Imm8Effect, atFlags]

@[cfg_eval] theorem_by sbbR64Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbR64Imm8Effect p dst imm) t) t' = _ := by lift_value [sbbR64Imm8Effect, atFlags]

@[cfg_eval] theorem sbbR64Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (sbbR64Imm8Effect p dst imm)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, sbbR64Imm8Effect_components])

@[cfg_eval] theorem_by sbbR16Imm16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags StatusFlags.CF (sbbR16Imm16Effect p len dst imm) t) t' = _ := by lift_value [sbbR16Imm16Effect, atFlags]

@[cfg_eval] theorem_by sbbR16Imm16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbR16Imm16Effect p len dst imm) t) t' = _ := by lift_value [sbbR16Imm16Effect, atFlags]

@[cfg_eval] theorem_by sbbR16Imm16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbR16Imm16Effect p len dst imm) t) t' = _ := by lift_value [sbbR16Imm16Effect, atFlags]

@[cfg_eval] theorem_by sbbR16Imm16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbR16Imm16Effect p len dst imm) t) t' = _ := by lift_value [sbbR16Imm16Effect, atFlags]

@[cfg_eval] theorem_by sbbR16Imm16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbR16Imm16Effect p len dst imm) t) t' = _ := by lift_value [sbbR16Imm16Effect, atFlags]

@[cfg_eval] theorem_by sbbR16Imm16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbR16Imm16Effect p len dst imm) t) t' = _ := by lift_value [sbbR16Imm16Effect, atFlags]

@[cfg_eval] theorem_by sbbR16Imm16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbR16Imm16Effect p len dst imm) t) t' = _ := by lift_value [sbbR16Imm16Effect, atFlags]

@[cfg_eval] theorem sbbR16Imm16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (sbbR16Imm16Effect p len dst imm)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, sbbR16Imm16Effect_components])

@[cfg_eval] theorem_by sbbR32Imm32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags StatusFlags.CF (sbbR32Imm32Effect p len dst imm) t) t' = _ := by lift_value [sbbR32Imm32Effect, atFlags]

@[cfg_eval] theorem_by sbbR32Imm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbR32Imm32Effect p len dst imm) t) t' = _ := by lift_value [sbbR32Imm32Effect, atFlags]

@[cfg_eval] theorem_by sbbR32Imm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbR32Imm32Effect p len dst imm) t) t' = _ := by lift_value [sbbR32Imm32Effect, atFlags]

@[cfg_eval] theorem_by sbbR32Imm32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbR32Imm32Effect p len dst imm) t) t' = _ := by lift_value [sbbR32Imm32Effect, atFlags]

@[cfg_eval] theorem_by sbbR32Imm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbR32Imm32Effect p len dst imm) t) t' = _ := by lift_value [sbbR32Imm32Effect, atFlags]

@[cfg_eval] theorem_by sbbR32Imm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbR32Imm32Effect p len dst imm) t) t' = _ := by lift_value [sbbR32Imm32Effect, atFlags]

@[cfg_eval] theorem_by sbbR32Imm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbR32Imm32Effect p len dst imm) t) t' = _ := by lift_value [sbbR32Imm32Effect, atFlags]

@[cfg_eval] theorem sbbR32Imm32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (sbbR32Imm32Effect p len dst imm)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, sbbR32Imm32Effect_components])

@[cfg_eval] theorem_by sbbR64Imm32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags StatusFlags.CF (sbbR64Imm32Effect p dst imm) t) t' = _ := by lift_value [sbbR64Imm32Effect, atFlags]

@[cfg_eval] theorem_by sbbR64Imm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbR64Imm32Effect p dst imm) t) t' = _ := by lift_value [sbbR64Imm32Effect, atFlags]

@[cfg_eval] theorem_by sbbR64Imm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbR64Imm32Effect p dst imm) t) t' = _ := by lift_value [sbbR64Imm32Effect, atFlags]

@[cfg_eval] theorem_by sbbR64Imm32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbR64Imm32Effect p dst imm) t) t' = _ := by lift_value [sbbR64Imm32Effect, atFlags]

@[cfg_eval] theorem_by sbbR64Imm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbR64Imm32Effect p dst imm) t) t' = _ := by lift_value [sbbR64Imm32Effect, atFlags]

@[cfg_eval] theorem_by sbbR64Imm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbR64Imm32Effect p dst imm) t) t' = _ := by lift_value [sbbR64Imm32Effect, atFlags]

@[cfg_eval] theorem_by sbbR64Imm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbR64Imm32Effect p dst imm) t) t' = _ := by lift_value [sbbR64Imm32Effect, atFlags]

@[cfg_eval] theorem sbbR64Imm32Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (sbbR64Imm32Effect p dst imm)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, sbbR64Imm32Effect_components])

@[cfg_eval] theorem_by sbbR8Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags StatusFlags.CF (sbbR8Imm8Effect p len dst imm) t) t' = _ := by lift_value [sbbR8Imm8Effect, atFlags]

@[cfg_eval] theorem_by sbbR8Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbR8Imm8Effect p len dst imm) t) t' = _ := by lift_value [sbbR8Imm8Effect, atFlags]

@[cfg_eval] theorem_by sbbR8Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbR8Imm8Effect p len dst imm) t) t' = _ := by lift_value [sbbR8Imm8Effect, atFlags]

@[cfg_eval] theorem_by sbbR8Imm8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbR8Imm8Effect p len dst imm) t) t' = _ := by lift_value [sbbR8Imm8Effect, atFlags]

@[cfg_eval] theorem_by sbbR8Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbR8Imm8Effect p len dst imm) t) t' = _ := by lift_value [sbbR8Imm8Effect, atFlags]

@[cfg_eval] theorem_by sbbR8Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbR8Imm8Effect p len dst imm) t) t' = _ := by lift_value [sbbR8Imm8Effect, atFlags]

@[cfg_eval] theorem_by sbbR8Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbR8Imm8Effect p len dst imm) t) t' = _ := by lift_value [sbbR8Imm8Effect, atFlags]

@[cfg_eval] theorem sbbR8Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (sbbR8Imm8Effect p len dst imm)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, sbbR8Imm8Effect_components])

@[cfg_eval] theorem_by sbbR8Imm8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbR8Imm8NoRexEffect p len dst imm) t) t' = _ := by lift_value [sbbR8Imm8NoRexEffect, atFlags]

@[cfg_eval] theorem_by sbbR8Imm8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbR8Imm8NoRexEffect p len dst imm) t) t' = _ := by lift_value [sbbR8Imm8NoRexEffect, atFlags]

@[cfg_eval] theorem_by sbbR8Imm8NoRexEffect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbR8Imm8NoRexEffect p len dst imm) t) t' = _ := by lift_value [sbbR8Imm8NoRexEffect, atFlags]

@[cfg_eval] theorem_by sbbR8Imm8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbR8Imm8NoRexEffect p len dst imm) t) t' = _ := by lift_value [sbbR8Imm8NoRexEffect, atFlags]

@[cfg_eval] theorem_by sbbR8Imm8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbR8Imm8NoRexEffect p len dst imm) t) t' = _ := by lift_value [sbbR8Imm8NoRexEffect, atFlags]

@[cfg_eval] theorem_by sbbR8Imm8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbR8Imm8NoRexEffect p len dst imm) t) t' = _ := by lift_value [sbbR8Imm8NoRexEffect, atFlags]

@[cfg_eval] theorem_by sbbR8Imm8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (atFlags StatusFlags.CF (sbbR8Imm8NoRexEffect p len 0 imm) t) t' = _ := by lift_value [sbbR8Imm8NoRexEffect, atFlags, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by sbbR8Imm8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (atFlags StatusFlags.CF (sbbR8Imm8NoRexEffect p len 1 imm) t) t' = _ := by lift_value [sbbR8Imm8NoRexEffect, atFlags, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by sbbR8Imm8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (atFlags StatusFlags.CF (sbbR8Imm8NoRexEffect p len 2 imm) t) t' = _ := by lift_value [sbbR8Imm8NoRexEffect, atFlags, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by sbbR8Imm8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (atFlags StatusFlags.CF (sbbR8Imm8NoRexEffect p len 3 imm) t) t' = _ := by lift_value [sbbR8Imm8NoRexEffect, atFlags, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by sbbR8Imm8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (atFlags StatusFlags.CF (sbbR8Imm8NoRexEffect p len 4 imm) t) t' = _ := by lift_value [sbbR8Imm8NoRexEffect, atFlags, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by sbbR8Imm8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (atFlags StatusFlags.CF (sbbR8Imm8NoRexEffect p len 5 imm) t) t' = _ := by lift_value [sbbR8Imm8NoRexEffect, atFlags, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by sbbR8Imm8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (atFlags StatusFlags.CF (sbbR8Imm8NoRexEffect p len 6 imm) t) t' = _ := by lift_value [sbbR8Imm8NoRexEffect, atFlags, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by sbbR8Imm8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (atFlags StatusFlags.CF (sbbR8Imm8NoRexEffect p len 7 imm) t) t' = _ := by lift_value [sbbR8Imm8NoRexEffect, atFlags, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem sbbR8Imm8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (sbbR8Imm8NoRexEffect p len dst imm)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, sbbR8Imm8NoRexEffect_components])

@[cfg_eval] theorem_by sbbAlImm8Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (atFlags StatusFlags.CF (sbbAlImm8Effect p imm) t) t' = _ := by lift_value [sbbAlImm8Effect, atFlags]

@[cfg_eval] theorem_by sbbAlImm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbAlImm8Effect p imm) t) t' = _ := by lift_value [sbbAlImm8Effect, atFlags]

@[cfg_eval] theorem_by sbbAlImm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbAlImm8Effect p imm) t) t' = _ := by lift_value [sbbAlImm8Effect, atFlags]

@[cfg_eval] theorem_by sbbAlImm8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbAlImm8Effect p imm) t) t' = _ := by lift_value [sbbAlImm8Effect, atFlags]

@[cfg_eval] theorem_by sbbAlImm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbAlImm8Effect p imm) t) t' = _ := by lift_value [sbbAlImm8Effect, atFlags]

@[cfg_eval] theorem_by sbbAlImm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbAlImm8Effect p imm) t) t' = _ := by lift_value [sbbAlImm8Effect, atFlags]

@[cfg_eval] theorem_by sbbAlImm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbAlImm8Effect p imm) t) t' = _ := by lift_value [sbbAlImm8Effect, atFlags]

@[cfg_eval] theorem sbbAlImm8Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (sbbAlImm8Effect p imm)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, sbbAlImm8Effect_components])

@[cfg_eval] theorem_by sbbAxImm16Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (atFlags StatusFlags.CF (sbbAxImm16Effect p imm) t) t' = _ := by lift_value [sbbAxImm16Effect, atFlags]

@[cfg_eval] theorem_by sbbAxImm16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbAxImm16Effect p imm) t) t' = _ := by lift_value [sbbAxImm16Effect, atFlags]

@[cfg_eval] theorem_by sbbAxImm16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbAxImm16Effect p imm) t) t' = _ := by lift_value [sbbAxImm16Effect, atFlags]

@[cfg_eval] theorem_by sbbAxImm16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbAxImm16Effect p imm) t) t' = _ := by lift_value [sbbAxImm16Effect, atFlags]

@[cfg_eval] theorem_by sbbAxImm16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbAxImm16Effect p imm) t) t' = _ := by lift_value [sbbAxImm16Effect, atFlags]

@[cfg_eval] theorem_by sbbAxImm16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbAxImm16Effect p imm) t) t' = _ := by lift_value [sbbAxImm16Effect, atFlags]

@[cfg_eval] theorem_by sbbAxImm16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbAxImm16Effect p imm) t) t' = _ := by lift_value [sbbAxImm16Effect, atFlags]

@[cfg_eval] theorem sbbAxImm16Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 16) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (sbbAxImm16Effect p imm)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, sbbAxImm16Effect_components])

@[cfg_eval] theorem_by sbbEaxImm32Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (atFlags StatusFlags.CF (sbbEaxImm32Effect p imm) t) t' = _ := by lift_value [sbbEaxImm32Effect, atFlags]

@[cfg_eval] theorem_by sbbEaxImm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbEaxImm32Effect p imm) t) t' = _ := by lift_value [sbbEaxImm32Effect, atFlags]

@[cfg_eval] theorem_by sbbEaxImm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbEaxImm32Effect p imm) t) t' = _ := by lift_value [sbbEaxImm32Effect, atFlags]

@[cfg_eval] theorem_by sbbEaxImm32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbEaxImm32Effect p imm) t) t' = _ := by lift_value [sbbEaxImm32Effect, atFlags]

@[cfg_eval] theorem_by sbbEaxImm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbEaxImm32Effect p imm) t) t' = _ := by lift_value [sbbEaxImm32Effect, atFlags]

@[cfg_eval] theorem_by sbbEaxImm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbEaxImm32Effect p imm) t) t' = _ := by lift_value [sbbEaxImm32Effect, atFlags]

@[cfg_eval] theorem_by sbbEaxImm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbEaxImm32Effect p imm) t) t' = _ := by lift_value [sbbEaxImm32Effect, atFlags]

@[cfg_eval] theorem sbbEaxImm32Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (sbbEaxImm32Effect p imm)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, sbbEaxImm32Effect_components])

@[cfg_eval] theorem_by sbbRaxImm32Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (atFlags StatusFlags.CF (sbbRaxImm32Effect p imm) t) t' = _ := by lift_value [sbbRaxImm32Effect, atFlags]

@[cfg_eval] theorem_by sbbRaxImm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbRaxImm32Effect p imm) t) t' = _ := by lift_value [sbbRaxImm32Effect, atFlags]

@[cfg_eval] theorem_by sbbRaxImm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbRaxImm32Effect p imm) t) t' = _ := by lift_value [sbbRaxImm32Effect, atFlags]

@[cfg_eval] theorem_by sbbRaxImm32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbRaxImm32Effect p imm) t) t' = _ := by lift_value [sbbRaxImm32Effect, atFlags]

@[cfg_eval] theorem_by sbbRaxImm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbRaxImm32Effect p imm) t) t' = _ := by lift_value [sbbRaxImm32Effect, atFlags]

@[cfg_eval] theorem_by sbbRaxImm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbRaxImm32Effect p imm) t) t' = _ := by lift_value [sbbRaxImm32Effect, atFlags]

@[cfg_eval] theorem_by sbbRaxImm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbRaxImm32Effect p imm) t) t' = _ := by lift_value [sbbRaxImm32Effect, atFlags]

@[cfg_eval] theorem sbbRaxImm32Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (sbbRaxImm32Effect p imm)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, sbbRaxImm32Effect_components])

@[cfg_eval] theorem_by sbbR16M16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags StatusFlags.CF (sbbR16M16Effect p len dst am) t) t' = _ := by lift_value [sbbR16M16Effect, atFlags]

@[cfg_eval] theorem_by sbbR16M16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbR16M16Effect p len dst am) t) t' = _ := by lift_value [sbbR16M16Effect, atFlags]

@[cfg_eval] theorem_by sbbR16M16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbR16M16Effect p len dst am) t) t' = _ := by lift_value [sbbR16M16Effect, atFlags]

@[cfg_eval] theorem_by sbbR16M16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbR16M16Effect p len dst am) t) t' = _ := by lift_value [sbbR16M16Effect, atFlags]

@[cfg_eval] theorem_by sbbR16M16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbR16M16Effect p len dst am) t) t' = _ := by lift_value [sbbR16M16Effect, atFlags]

@[cfg_eval] theorem_by sbbR16M16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbR16M16Effect p len dst am) t) t' = _ := by lift_value [sbbR16M16Effect, atFlags]

@[cfg_eval] theorem_by sbbR16M16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbR16M16Effect p len dst am) t) t' = _ := by lift_value [sbbR16M16Effect, atFlags]

@[cfg_eval ↓] theorem sbbR16M16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 2) (atFlags StatusFlags.CF (sbbR16M16Effect p len dst am)) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 2 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [atFlags, sbbR16M16Effect_components])

@[cfg_eval] theorem_by sbbR32M32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags StatusFlags.CF (sbbR32M32Effect p len dst am) t) t' = _ := by lift_value [sbbR32M32Effect, atFlags]

@[cfg_eval] theorem_by sbbR32M32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbR32M32Effect p len dst am) t) t' = _ := by lift_value [sbbR32M32Effect, atFlags]

@[cfg_eval] theorem_by sbbR32M32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbR32M32Effect p len dst am) t) t' = _ := by lift_value [sbbR32M32Effect, atFlags]

@[cfg_eval] theorem_by sbbR32M32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbR32M32Effect p len dst am) t) t' = _ := by lift_value [sbbR32M32Effect, atFlags]

@[cfg_eval] theorem_by sbbR32M32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbR32M32Effect p len dst am) t) t' = _ := by lift_value [sbbR32M32Effect, atFlags]

@[cfg_eval] theorem_by sbbR32M32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbR32M32Effect p len dst am) t) t' = _ := by lift_value [sbbR32M32Effect, atFlags]

@[cfg_eval] theorem_by sbbR32M32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbR32M32Effect p len dst am) t) t' = _ := by lift_value [sbbR32M32Effect, atFlags]

@[cfg_eval ↓] theorem sbbR32M32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 4) (atFlags StatusFlags.CF (sbbR32M32Effect p len dst am)) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 4 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [atFlags, sbbR32M32Effect_components])

@[cfg_eval] theorem_by sbbR64M64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags StatusFlags.CF (sbbR64M64Effect p dst am) t) t' = _ := by lift_value [sbbR64M64Effect, atFlags, movLoadLen]

@[cfg_eval] theorem_by sbbR64M64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbR64M64Effect p dst am) t) t' = _ := by lift_value [sbbR64M64Effect, atFlags, movLoadLen]

@[cfg_eval] theorem_by sbbR64M64Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbR64M64Effect p dst am) t) t' = _ := by lift_value [sbbR64M64Effect, atFlags, movLoadLen]

@[cfg_eval] theorem_by sbbR64M64Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbR64M64Effect p dst am) t) t' = _ := by lift_value [sbbR64M64Effect, atFlags, movLoadLen]

@[cfg_eval] theorem_by sbbR64M64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbR64M64Effect p dst am) t) t' = _ := by lift_value [sbbR64M64Effect, atFlags, movLoadLen]

@[cfg_eval] theorem_by sbbR64M64Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbR64M64Effect p dst am) t) t' = _ := by lift_value [sbbR64M64Effect, atFlags, movLoadLen]

@[cfg_eval] theorem_by sbbR64M64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbR64M64Effect p dst am) t) t' = _ := by lift_value [sbbR64M64Effect, atFlags, movLoadLen]

@[cfg_eval ↓] theorem sbbR64M64Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 8) (atFlags StatusFlags.CF (sbbR64M64Effect p dst am)) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 8 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [atFlags, sbbR64M64Effect_components])

@[cfg_eval] theorem_by sbbR8M8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags StatusFlags.CF (sbbR8M8Effect p len dst am) t) t' = _ := by lift_value [sbbR8M8Effect, atFlags]

@[cfg_eval] theorem_by sbbR8M8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbR8M8Effect p len dst am) t) t' = _ := by lift_value [sbbR8M8Effect, atFlags]

@[cfg_eval] theorem_by sbbR8M8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbR8M8Effect p len dst am) t) t' = _ := by lift_value [sbbR8M8Effect, atFlags]

@[cfg_eval] theorem_by sbbR8M8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbR8M8Effect p len dst am) t) t' = _ := by lift_value [sbbR8M8Effect, atFlags]

@[cfg_eval] theorem_by sbbR8M8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbR8M8Effect p len dst am) t) t' = _ := by lift_value [sbbR8M8Effect, atFlags]

@[cfg_eval] theorem_by sbbR8M8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbR8M8Effect p len dst am) t) t' = _ := by lift_value [sbbR8M8Effect, atFlags]

@[cfg_eval] theorem_by sbbR8M8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbR8M8Effect p len dst am) t) t' = _ := by lift_value [sbbR8M8Effect, atFlags]

@[cfg_eval ↓] theorem sbbR8M8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 1) (atFlags StatusFlags.CF (sbbR8M8Effect p len dst am)) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 1 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [atFlags, sbbR8M8Effect_components])

@[cfg_eval] theorem_by sbbR8M8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbR8M8NoRexEffect p len dst am) t) t' = _ := by lift_value [sbbR8M8NoRexEffect, atFlags]

@[cfg_eval] theorem_by sbbR8M8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbR8M8NoRexEffect p len dst am) t) t' = _ := by lift_value [sbbR8M8NoRexEffect, atFlags]

@[cfg_eval] theorem_by sbbR8M8NoRexEffect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbR8M8NoRexEffect p len dst am) t) t' = _ := by lift_value [sbbR8M8NoRexEffect, atFlags]

@[cfg_eval] theorem_by sbbR8M8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbR8M8NoRexEffect p len dst am) t) t' = _ := by lift_value [sbbR8M8NoRexEffect, atFlags]

@[cfg_eval] theorem_by sbbR8M8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbR8M8NoRexEffect p len dst am) t) t' = _ := by lift_value [sbbR8M8NoRexEffect, atFlags]

@[cfg_eval] theorem_by sbbR8M8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbR8M8NoRexEffect p len dst am) t) t' = _ := by lift_value [sbbR8M8NoRexEffect, atFlags]

@[cfg_eval] theorem_by sbbR8M8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (atFlags StatusFlags.CF (sbbR8M8NoRexEffect p len 0 am) t) t' = _ := by lift_value [sbbR8M8NoRexEffect, atFlags, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by sbbR8M8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (atFlags StatusFlags.CF (sbbR8M8NoRexEffect p len 1 am) t) t' = _ := by lift_value [sbbR8M8NoRexEffect, atFlags, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by sbbR8M8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (atFlags StatusFlags.CF (sbbR8M8NoRexEffect p len 2 am) t) t' = _ := by lift_value [sbbR8M8NoRexEffect, atFlags, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by sbbR8M8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (atFlags StatusFlags.CF (sbbR8M8NoRexEffect p len 3 am) t) t' = _ := by lift_value [sbbR8M8NoRexEffect, atFlags, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by sbbR8M8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (atFlags StatusFlags.CF (sbbR8M8NoRexEffect p len 4 am) t) t' = _ := by lift_value [sbbR8M8NoRexEffect, atFlags, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by sbbR8M8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (atFlags StatusFlags.CF (sbbR8M8NoRexEffect p len 5 am) t) t' = _ := by lift_value [sbbR8M8NoRexEffect, atFlags, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by sbbR8M8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (atFlags StatusFlags.CF (sbbR8M8NoRexEffect p len 6 am) t) t' = _ := by lift_value [sbbR8M8NoRexEffect, atFlags, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by sbbR8M8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (atFlags StatusFlags.CF (sbbR8M8NoRexEffect p len 7 am) t) t' = _ := by lift_value [sbbR8M8NoRexEffect, atFlags, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval ↓] theorem sbbR8M8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 1) (atFlags StatusFlags.CF (sbbR8M8NoRexEffect p len dst am)) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 1 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [atFlags, sbbR8M8NoRexEffect_components])

@[cfg_eval] theorem_by sbbMREffect16_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbMREffect p len 16 src am) t) t' = _ := by lift_value [sbbMREffect, atFlags]

@[cfg_eval] theorem_by sbbMREffect16_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbMREffect p len 16 src am) t) t' = _ := by lift_value [sbbMREffect, atFlags]

@[cfg_eval] theorem_by sbbMREffect16_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbMREffect p len 16 src am) t) t' = _ := by lift_value [sbbMREffect, atFlags]

@[cfg_eval] theorem_by sbbMREffect16_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbMREffect p len 16 src am) t) t' = _ := by lift_value [sbbMREffect, atFlags]

@[cfg_eval] theorem_by sbbMREffect16_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbMREffect p len 16 src am) t) t' = _ := by lift_value [sbbMREffect, atFlags]

@[cfg_eval] theorem_by sbbMREffect16_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbMREffect p len 16 src am) t) t' = _ := by lift_value [sbbMREffect, atFlags]

@[cfg_eval ↓] theorem_by sbbMREffect16_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (atFlags StatusFlags.CF (sbbMREffect p len 16 src am) t).writes).external = _ := by lift_value [sbbMREffect, atFlags]

@[cfg_eval ↓] theorem_by sbbMREffect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (atFlags StatusFlags.CF (sbbMREffect p len 16 src am)) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [sbbMREffect, atFlags]
  · simp only [atFlags, sbbMREffect_components]; rfl

@[cfg_eval] theorem_by sbbMREffect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbMREffect p len 32 src am) t) t' = _ := by lift_value [sbbMREffect, atFlags]

@[cfg_eval] theorem_by sbbMREffect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbMREffect p len 32 src am) t) t' = _ := by lift_value [sbbMREffect, atFlags]

@[cfg_eval] theorem_by sbbMREffect32_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbMREffect p len 32 src am) t) t' = _ := by lift_value [sbbMREffect, atFlags]

@[cfg_eval] theorem_by sbbMREffect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbMREffect p len 32 src am) t) t' = _ := by lift_value [sbbMREffect, atFlags]

@[cfg_eval] theorem_by sbbMREffect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbMREffect p len 32 src am) t) t' = _ := by lift_value [sbbMREffect, atFlags]

@[cfg_eval] theorem_by sbbMREffect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbMREffect p len 32 src am) t) t' = _ := by lift_value [sbbMREffect, atFlags]

@[cfg_eval ↓] theorem_by sbbMREffect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (atFlags StatusFlags.CF (sbbMREffect p len 32 src am) t).writes).external = _ := by lift_value [sbbMREffect, atFlags]

@[cfg_eval ↓] theorem_by sbbMREffect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (atFlags StatusFlags.CF (sbbMREffect p len 32 src am)) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [sbbMREffect, atFlags]
  · simp only [atFlags, sbbMREffect_components]; rfl

@[cfg_eval] theorem_by sbbMREffect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbMREffect p len 64 src am) t) t' = _ := by lift_value [sbbMREffect, atFlags]

@[cfg_eval] theorem_by sbbMREffect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbMREffect p len 64 src am) t) t' = _ := by lift_value [sbbMREffect, atFlags]

@[cfg_eval] theorem_by sbbMREffect64_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbMREffect p len 64 src am) t) t' = _ := by lift_value [sbbMREffect, atFlags]

@[cfg_eval] theorem_by sbbMREffect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbMREffect p len 64 src am) t) t' = _ := by lift_value [sbbMREffect, atFlags]

@[cfg_eval] theorem_by sbbMREffect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbMREffect p len 64 src am) t) t' = _ := by lift_value [sbbMREffect, atFlags]

@[cfg_eval] theorem_by sbbMREffect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbMREffect p len 64 src am) t) t' = _ := by lift_value [sbbMREffect, atFlags]

@[cfg_eval ↓] theorem_by sbbMREffect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (atFlags StatusFlags.CF (sbbMREffect p len 64 src am) t).writes).external = _ := by lift_value [sbbMREffect, atFlags]

@[cfg_eval ↓] theorem_by sbbMREffect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (atFlags StatusFlags.CF (sbbMREffect p len 64 src am)) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [sbbMREffect, atFlags]
  · simp only [atFlags, sbbMREffect_components]; rfl

@[cfg_eval] theorem_by sbbMREffect8_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbMREffect p len 8 src am) t) t' = _ := by lift_value [sbbMREffect, atFlags]

@[cfg_eval] theorem_by sbbMREffect8_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbMREffect p len 8 src am) t) t' = _ := by lift_value [sbbMREffect, atFlags]

@[cfg_eval] theorem_by sbbMREffect8_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbMREffect p len 8 src am) t) t' = _ := by lift_value [sbbMREffect, atFlags]

@[cfg_eval] theorem_by sbbMREffect8_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbMREffect p len 8 src am) t) t' = _ := by lift_value [sbbMREffect, atFlags]

@[cfg_eval] theorem_by sbbMREffect8_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbMREffect p len 8 src am) t) t' = _ := by lift_value [sbbMREffect, atFlags]

@[cfg_eval] theorem_by sbbMREffect8_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbMREffect p len 8 src am) t) t' = _ := by lift_value [sbbMREffect, atFlags]

@[cfg_eval ↓] theorem_by sbbMREffect8_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (atFlags StatusFlags.CF (sbbMREffect p len 8 src am) t).writes).external = _ := by lift_value [sbbMREffect, atFlags]

@[cfg_eval ↓] theorem_by sbbMREffect8_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (atFlags StatusFlags.CF (sbbMREffect p len 8 src am)) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [sbbMREffect, atFlags]
  · simp only [atFlags, sbbMREffect_components]; rfl

@[cfg_eval] theorem_by sbbM8R8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbM8R8NoRexEffect p len src am) t) t' = _ := by lift_value [sbbM8R8NoRexEffect, atFlags]

@[cfg_eval] theorem_by sbbM8R8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbM8R8NoRexEffect p len src am) t) t' = _ := by lift_value [sbbM8R8NoRexEffect, atFlags]

@[cfg_eval] theorem_by sbbM8R8NoRexEffect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbM8R8NoRexEffect p len src am) t) t' = _ := by lift_value [sbbM8R8NoRexEffect, atFlags]

@[cfg_eval] theorem_by sbbM8R8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbM8R8NoRexEffect p len src am) t) t' = _ := by lift_value [sbbM8R8NoRexEffect, atFlags]

@[cfg_eval] theorem_by sbbM8R8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbM8R8NoRexEffect p len src am) t) t' = _ := by lift_value [sbbM8R8NoRexEffect, atFlags]

@[cfg_eval] theorem_by sbbM8R8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbM8R8NoRexEffect p len src am) t) t' = _ := by lift_value [sbbM8R8NoRexEffect, atFlags]

@[cfg_eval ↓] theorem_by sbbM8R8NoRexEffect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (atFlags StatusFlags.CF (sbbM8R8NoRexEffect p len src am) t).writes).external = _ := by lift_value [sbbM8R8NoRexEffect, atFlags]

@[cfg_eval ↓] theorem_by sbbM8R8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (atFlags StatusFlags.CF (sbbM8R8NoRexEffect p len src am)) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [sbbM8R8NoRexEffect, atFlags]
  · simp only [atFlags, sbbM8R8NoRexEffect_components]; rfl

@[cfg_eval] theorem_by sbbM8Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbM8Imm8Effect p len am imm) t) t' = _ := by lift_value [sbbM8Imm8Effect, atFlags]

@[cfg_eval] theorem_by sbbM8Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbM8Imm8Effect p len am imm) t) t' = _ := by lift_value [sbbM8Imm8Effect, atFlags]

@[cfg_eval] theorem_by sbbM8Imm8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbM8Imm8Effect p len am imm) t) t' = _ := by lift_value [sbbM8Imm8Effect, atFlags]

@[cfg_eval] theorem_by sbbM8Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbM8Imm8Effect p len am imm) t) t' = _ := by lift_value [sbbM8Imm8Effect, atFlags]

@[cfg_eval] theorem_by sbbM8Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbM8Imm8Effect p len am imm) t) t' = _ := by lift_value [sbbM8Imm8Effect, atFlags]

@[cfg_eval] theorem_by sbbM8Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbM8Imm8Effect p len am imm) t) t' = _ := by lift_value [sbbM8Imm8Effect, atFlags]

@[cfg_eval ↓] theorem_by sbbM8Imm8Effect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t : X86.State σ) :
    (applyWrites t (atFlags StatusFlags.CF (sbbM8Imm8Effect p len am imm) t).writes).external = _ := by lift_value [sbbM8Imm8Effect, atFlags]

@[cfg_eval ↓] theorem_by sbbM8Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (atFlags StatusFlags.CF (sbbM8Imm8Effect p len am imm)) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [sbbM8Imm8Effect, atFlags]
  · simp only [atFlags, sbbM8Imm8Effect_components]; rfl

@[cfg_eval] theorem_by sbbMImm8Effect16_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbMImm8Effect p len 16 am imm) t) t' = _ := by lift_value [sbbMImm8Effect, atFlags]

@[cfg_eval] theorem_by sbbMImm8Effect16_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbMImm8Effect p len 16 am imm) t) t' = _ := by lift_value [sbbMImm8Effect, atFlags]

@[cfg_eval] theorem_by sbbMImm8Effect16_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbMImm8Effect p len 16 am imm) t) t' = _ := by lift_value [sbbMImm8Effect, atFlags]

@[cfg_eval] theorem_by sbbMImm8Effect16_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbMImm8Effect p len 16 am imm) t) t' = _ := by lift_value [sbbMImm8Effect, atFlags]

@[cfg_eval] theorem_by sbbMImm8Effect16_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbMImm8Effect p len 16 am imm) t) t' = _ := by lift_value [sbbMImm8Effect, atFlags]

@[cfg_eval] theorem_by sbbMImm8Effect16_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbMImm8Effect p len 16 am imm) t) t' = _ := by lift_value [sbbMImm8Effect, atFlags]

@[cfg_eval ↓] theorem_by sbbMImm8Effect16_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t : X86.State σ) :
    (applyWrites t (atFlags StatusFlags.CF (sbbMImm8Effect p len 16 am imm) t).writes).external = _ := by lift_value [sbbMImm8Effect, atFlags]

@[cfg_eval ↓] theorem_by sbbMImm8Effect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (atFlags StatusFlags.CF (sbbMImm8Effect p len 16 am imm)) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [sbbMImm8Effect, atFlags]
  · simp only [atFlags, sbbMImm8Effect_components]; rfl

@[cfg_eval] theorem_by sbbMImm8Effect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbMImm8Effect p len 32 am imm) t) t' = _ := by lift_value [sbbMImm8Effect, atFlags]

@[cfg_eval] theorem_by sbbMImm8Effect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbMImm8Effect p len 32 am imm) t) t' = _ := by lift_value [sbbMImm8Effect, atFlags]

@[cfg_eval] theorem_by sbbMImm8Effect32_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbMImm8Effect p len 32 am imm) t) t' = _ := by lift_value [sbbMImm8Effect, atFlags]

@[cfg_eval] theorem_by sbbMImm8Effect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbMImm8Effect p len 32 am imm) t) t' = _ := by lift_value [sbbMImm8Effect, atFlags]

@[cfg_eval] theorem_by sbbMImm8Effect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbMImm8Effect p len 32 am imm) t) t' = _ := by lift_value [sbbMImm8Effect, atFlags]

@[cfg_eval] theorem_by sbbMImm8Effect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbMImm8Effect p len 32 am imm) t) t' = _ := by lift_value [sbbMImm8Effect, atFlags]

@[cfg_eval ↓] theorem_by sbbMImm8Effect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t : X86.State σ) :
    (applyWrites t (atFlags StatusFlags.CF (sbbMImm8Effect p len 32 am imm) t).writes).external = _ := by lift_value [sbbMImm8Effect, atFlags]

@[cfg_eval ↓] theorem_by sbbMImm8Effect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (atFlags StatusFlags.CF (sbbMImm8Effect p len 32 am imm)) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [sbbMImm8Effect, atFlags]
  · simp only [atFlags, sbbMImm8Effect_components]; rfl

@[cfg_eval] theorem_by sbbMImm8Effect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbMImm8Effect p len 64 am imm) t) t' = _ := by lift_value [sbbMImm8Effect, atFlags]

@[cfg_eval] theorem_by sbbMImm8Effect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbMImm8Effect p len 64 am imm) t) t' = _ := by lift_value [sbbMImm8Effect, atFlags]

@[cfg_eval] theorem_by sbbMImm8Effect64_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbMImm8Effect p len 64 am imm) t) t' = _ := by lift_value [sbbMImm8Effect, atFlags]

@[cfg_eval] theorem_by sbbMImm8Effect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbMImm8Effect p len 64 am imm) t) t' = _ := by lift_value [sbbMImm8Effect, atFlags]

@[cfg_eval] theorem_by sbbMImm8Effect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbMImm8Effect p len 64 am imm) t) t' = _ := by lift_value [sbbMImm8Effect, atFlags]

@[cfg_eval] theorem_by sbbMImm8Effect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbMImm8Effect p len 64 am imm) t) t' = _ := by lift_value [sbbMImm8Effect, atFlags]

@[cfg_eval ↓] theorem_by sbbMImm8Effect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t : X86.State σ) :
    (applyWrites t (atFlags StatusFlags.CF (sbbMImm8Effect p len 64 am imm) t).writes).external = _ := by lift_value [sbbMImm8Effect, atFlags]

@[cfg_eval ↓] theorem_by sbbMImm8Effect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (atFlags StatusFlags.CF (sbbMImm8Effect p len 64 am imm)) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [sbbMImm8Effect, atFlags]
  · simp only [atFlags, sbbMImm8Effect_components]; rfl

@[cfg_eval] theorem_by sbbM16Imm16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbM16Imm16Effect p len am imm) t) t' = _ := by lift_value [sbbM16Imm16Effect, atFlags]

@[cfg_eval] theorem_by sbbM16Imm16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbM16Imm16Effect p len am imm) t) t' = _ := by lift_value [sbbM16Imm16Effect, atFlags]

@[cfg_eval] theorem_by sbbM16Imm16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbM16Imm16Effect p len am imm) t) t' = _ := by lift_value [sbbM16Imm16Effect, atFlags]

@[cfg_eval] theorem_by sbbM16Imm16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbM16Imm16Effect p len am imm) t) t' = _ := by lift_value [sbbM16Imm16Effect, atFlags]

@[cfg_eval] theorem_by sbbM16Imm16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbM16Imm16Effect p len am imm) t) t' = _ := by lift_value [sbbM16Imm16Effect, atFlags]

@[cfg_eval] theorem_by sbbM16Imm16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbM16Imm16Effect p len am imm) t) t' = _ := by lift_value [sbbM16Imm16Effect, atFlags]

@[cfg_eval ↓] theorem_by sbbM16Imm16Effect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t : X86.State σ) :
    (applyWrites t (atFlags StatusFlags.CF (sbbM16Imm16Effect p len am imm) t).writes).external = _ := by lift_value [sbbM16Imm16Effect, atFlags]

@[cfg_eval ↓] theorem_by sbbM16Imm16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (atFlags StatusFlags.CF (sbbM16Imm16Effect p len am imm)) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [sbbM16Imm16Effect, atFlags]
  · simp only [atFlags, sbbM16Imm16Effect_components]; rfl

@[cfg_eval] theorem_by sbbMImm32Effect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbMImm32Effect p len 32 am imm) t) t' = _ := by lift_value [sbbMImm32Effect, atFlags]

@[cfg_eval] theorem_by sbbMImm32Effect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbMImm32Effect p len 32 am imm) t) t' = _ := by lift_value [sbbMImm32Effect, atFlags]

@[cfg_eval] theorem_by sbbMImm32Effect32_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbMImm32Effect p len 32 am imm) t) t' = _ := by lift_value [sbbMImm32Effect, atFlags]

@[cfg_eval] theorem_by sbbMImm32Effect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbMImm32Effect p len 32 am imm) t) t' = _ := by lift_value [sbbMImm32Effect, atFlags]

@[cfg_eval] theorem_by sbbMImm32Effect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbMImm32Effect p len 32 am imm) t) t' = _ := by lift_value [sbbMImm32Effect, atFlags]

@[cfg_eval] theorem_by sbbMImm32Effect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbMImm32Effect p len 32 am imm) t) t' = _ := by lift_value [sbbMImm32Effect, atFlags]

@[cfg_eval ↓] theorem_by sbbMImm32Effect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t : X86.State σ) :
    (applyWrites t (atFlags StatusFlags.CF (sbbMImm32Effect p len 32 am imm) t).writes).external = _ := by lift_value [sbbMImm32Effect, atFlags]

@[cfg_eval ↓] theorem_by sbbMImm32Effect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (atFlags StatusFlags.CF (sbbMImm32Effect p len 32 am imm)) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [sbbMImm32Effect, atFlags]
  · simp only [atFlags, sbbMImm32Effect_components]; rfl

@[cfg_eval] theorem_by sbbMImm32Effect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (sbbMImm32Effect p len 64 am imm) t) t' = _ := by lift_value [sbbMImm32Effect, atFlags]

@[cfg_eval] theorem_by sbbMImm32Effect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (sbbMImm32Effect p len 64 am imm) t) t' = _ := by lift_value [sbbMImm32Effect, atFlags]

@[cfg_eval] theorem_by sbbMImm32Effect64_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (sbbMImm32Effect p len 64 am imm) t) t' = _ := by lift_value [sbbMImm32Effect, atFlags]

@[cfg_eval] theorem_by sbbMImm32Effect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (sbbMImm32Effect p len 64 am imm) t) t' = _ := by lift_value [sbbMImm32Effect, atFlags]

@[cfg_eval] theorem_by sbbMImm32Effect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (sbbMImm32Effect p len 64 am imm) t) t' = _ := by lift_value [sbbMImm32Effect, atFlags]

@[cfg_eval] theorem_by sbbMImm32Effect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (sbbMImm32Effect p len 64 am imm) t) t' = _ := by lift_value [sbbMImm32Effect, atFlags]

@[cfg_eval ↓] theorem_by sbbMImm32Effect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t : X86.State σ) :
    (applyWrites t (atFlags StatusFlags.CF (sbbMImm32Effect p len 64 am imm) t).writes).external = _ := by lift_value [sbbMImm32Effect, atFlags]

@[cfg_eval ↓] theorem_by sbbMImm32Effect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (atFlags StatusFlags.CF (sbbMImm32Effect p len 64 am imm)) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [sbbMImm32Effect, atFlags]
  · simp only [atFlags, sbbMImm32Effect_components]; rfl

end X86Proofs.Lift
