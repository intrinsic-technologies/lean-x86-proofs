import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Adc.Generated.AccImm32.Triple
import X86Proofs.Instructions.Adc.Generated.AccImm8.Triple
import X86Proofs.Instructions.Adc.Generated.Imm32.Triple
import X86Proofs.Instructions.Adc.Generated.Imm8.Triple
import X86Proofs.Instructions.Adc.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Adc.Generated.M8R8.Triple
import X86Proofs.Instructions.Adc.Generated.MImm32.Triple
import X86Proofs.Instructions.Adc.Generated.MImm8.Triple
import X86Proofs.Instructions.Adc.Generated.MR.Triple
import X86Proofs.Instructions.Adc.Generated.R8.Triple
import X86Proofs.Instructions.Adc.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Adc.Generated.R8M8.Triple
import X86Proofs.Instructions.Adc.Generated.RM.Triple
import X86Proofs.Instructions.Adc.Generated.RR.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Lift.IR
import X86Proofs.Lift.Lemma.Lockstep

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by adcR16R16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags StatusFlags.CF (adcR16R16Effect p len dst src) t) t' = _ := by lift_value [adcR16R16Effect, atFlags]

@[cfg_eval] theorem_by adcR16R16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcR16R16Effect p len dst src) t) t' = _ := by lift_value [adcR16R16Effect, atFlags]

@[cfg_eval] theorem_by adcR16R16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcR16R16Effect p len dst src) t) t' = _ := by lift_value [adcR16R16Effect, atFlags]

@[cfg_eval] theorem_by adcR16R16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcR16R16Effect p len dst src) t) t' = _ := by lift_value [adcR16R16Effect, atFlags]

@[cfg_eval] theorem_by adcR16R16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcR16R16Effect p len dst src) t) t' = _ := by lift_value [adcR16R16Effect, atFlags]

@[cfg_eval] theorem_by adcR16R16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcR16R16Effect p len dst src) t) t' = _ := by lift_value [adcR16R16Effect, atFlags]

@[cfg_eval] theorem_by adcR16R16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcR16R16Effect p len dst src) t) t' = _ := by lift_value [adcR16R16Effect, atFlags]

@[cfg_eval] theorem adcR16R16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (adcR16R16Effect p len dst src)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, adcR16R16Effect_components])

@[cfg_eval] theorem_by adcR32R32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags StatusFlags.CF (adcR32R32Effect p len dst src) t) t' = _ := by lift_value [adcR32R32Effect, atFlags]

@[cfg_eval] theorem_by adcR32R32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcR32R32Effect p len dst src) t) t' = _ := by lift_value [adcR32R32Effect, atFlags]

@[cfg_eval] theorem_by adcR32R32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcR32R32Effect p len dst src) t) t' = _ := by lift_value [adcR32R32Effect, atFlags]

@[cfg_eval] theorem_by adcR32R32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcR32R32Effect p len dst src) t) t' = _ := by lift_value [adcR32R32Effect, atFlags]

@[cfg_eval] theorem_by adcR32R32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcR32R32Effect p len dst src) t) t' = _ := by lift_value [adcR32R32Effect, atFlags]

@[cfg_eval] theorem_by adcR32R32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcR32R32Effect p len dst src) t) t' = _ := by lift_value [adcR32R32Effect, atFlags]

@[cfg_eval] theorem_by adcR32R32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcR32R32Effect p len dst src) t) t' = _ := by lift_value [adcR32R32Effect, atFlags]

@[cfg_eval] theorem adcR32R32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (adcR32R32Effect p len dst src)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, adcR32R32Effect_components])

@[cfg_eval] theorem_by adcR64R64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags StatusFlags.CF (adcR64R64Effect p dst src) t) t' = _ := by lift_value [adcR64R64Effect, atFlags]

@[cfg_eval] theorem_by adcR64R64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcR64R64Effect p dst src) t) t' = _ := by lift_value [adcR64R64Effect, atFlags]

@[cfg_eval] theorem_by adcR64R64Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcR64R64Effect p dst src) t) t' = _ := by lift_value [adcR64R64Effect, atFlags]

@[cfg_eval] theorem_by adcR64R64Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcR64R64Effect p dst src) t) t' = _ := by lift_value [adcR64R64Effect, atFlags]

@[cfg_eval] theorem_by adcR64R64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcR64R64Effect p dst src) t) t' = _ := by lift_value [adcR64R64Effect, atFlags]

@[cfg_eval] theorem_by adcR64R64Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcR64R64Effect p dst src) t) t' = _ := by lift_value [adcR64R64Effect, atFlags]

@[cfg_eval] theorem_by adcR64R64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcR64R64Effect p dst src) t) t' = _ := by lift_value [adcR64R64Effect, atFlags]

@[cfg_eval] theorem adcR64R64Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (adcR64R64Effect p dst src)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, adcR64R64Effect_components])

@[cfg_eval] theorem_by adcR8R8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags StatusFlags.CF (adcR8R8Effect p len dst src) t) t' = _ := by lift_value [adcR8R8Effect, atFlags]

@[cfg_eval] theorem_by adcR8R8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcR8R8Effect p len dst src) t) t' = _ := by lift_value [adcR8R8Effect, atFlags]

@[cfg_eval] theorem_by adcR8R8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcR8R8Effect p len dst src) t) t' = _ := by lift_value [adcR8R8Effect, atFlags]

@[cfg_eval] theorem_by adcR8R8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcR8R8Effect p len dst src) t) t' = _ := by lift_value [adcR8R8Effect, atFlags]

@[cfg_eval] theorem_by adcR8R8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcR8R8Effect p len dst src) t) t' = _ := by lift_value [adcR8R8Effect, atFlags]

@[cfg_eval] theorem_by adcR8R8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcR8R8Effect p len dst src) t) t' = _ := by lift_value [adcR8R8Effect, atFlags]

@[cfg_eval] theorem_by adcR8R8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcR8R8Effect p len dst src) t) t' = _ := by lift_value [adcR8R8Effect, atFlags]

@[cfg_eval] theorem adcR8R8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (adcR8R8Effect p len dst src)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, adcR8R8Effect_components])

@[cfg_eval] theorem_by adcR8R8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcR8R8NoRexEffect p len dst src) t) t' = _ := by lift_value [adcR8R8NoRexEffect, atFlags]

@[cfg_eval] theorem_by adcR8R8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcR8R8NoRexEffect p len dst src) t) t' = _ := by lift_value [adcR8R8NoRexEffect, atFlags]

@[cfg_eval] theorem_by adcR8R8NoRexEffect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcR8R8NoRexEffect p len dst src) t) t' = _ := by lift_value [adcR8R8NoRexEffect, atFlags]

@[cfg_eval] theorem_by adcR8R8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcR8R8NoRexEffect p len dst src) t) t' = _ := by lift_value [adcR8R8NoRexEffect, atFlags]

@[cfg_eval] theorem_by adcR8R8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcR8R8NoRexEffect p len dst src) t) t' = _ := by lift_value [adcR8R8NoRexEffect, atFlags]

@[cfg_eval] theorem_by adcR8R8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcR8R8NoRexEffect p len dst src) t) t' = _ := by lift_value [adcR8R8NoRexEffect, atFlags]

@[cfg_eval] theorem_by adcR8R8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (atFlags StatusFlags.CF (adcR8R8NoRexEffect p len 0 src) t) t' = _ := by lift_value [adcR8R8NoRexEffect, atFlags, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by adcR8R8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (atFlags StatusFlags.CF (adcR8R8NoRexEffect p len 1 src) t) t' = _ := by lift_value [adcR8R8NoRexEffect, atFlags, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by adcR8R8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (atFlags StatusFlags.CF (adcR8R8NoRexEffect p len 2 src) t) t' = _ := by lift_value [adcR8R8NoRexEffect, atFlags, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by adcR8R8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (atFlags StatusFlags.CF (adcR8R8NoRexEffect p len 3 src) t) t' = _ := by lift_value [adcR8R8NoRexEffect, atFlags, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by adcR8R8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (atFlags StatusFlags.CF (adcR8R8NoRexEffect p len 4 src) t) t' = _ := by lift_value [adcR8R8NoRexEffect, atFlags, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by adcR8R8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (atFlags StatusFlags.CF (adcR8R8NoRexEffect p len 5 src) t) t' = _ := by lift_value [adcR8R8NoRexEffect, atFlags, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by adcR8R8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (atFlags StatusFlags.CF (adcR8R8NoRexEffect p len 6 src) t) t' = _ := by lift_value [adcR8R8NoRexEffect, atFlags, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by adcR8R8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (atFlags StatusFlags.CF (adcR8R8NoRexEffect p len 7 src) t) t' = _ := by lift_value [adcR8R8NoRexEffect, atFlags, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem adcR8R8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (src : BitVec 3) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (adcR8R8NoRexEffect p len dst src)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, adcR8R8NoRexEffect_components])

@[cfg_eval] theorem_by adcR16Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags StatusFlags.CF (adcR16Imm8Effect p len dst imm) t) t' = _ := by lift_value [adcR16Imm8Effect, atFlags]

@[cfg_eval] theorem_by adcR16Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcR16Imm8Effect p len dst imm) t) t' = _ := by lift_value [adcR16Imm8Effect, atFlags]

@[cfg_eval] theorem_by adcR16Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcR16Imm8Effect p len dst imm) t) t' = _ := by lift_value [adcR16Imm8Effect, atFlags]

@[cfg_eval] theorem_by adcR16Imm8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcR16Imm8Effect p len dst imm) t) t' = _ := by lift_value [adcR16Imm8Effect, atFlags]

@[cfg_eval] theorem_by adcR16Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcR16Imm8Effect p len dst imm) t) t' = _ := by lift_value [adcR16Imm8Effect, atFlags]

@[cfg_eval] theorem_by adcR16Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcR16Imm8Effect p len dst imm) t) t' = _ := by lift_value [adcR16Imm8Effect, atFlags]

@[cfg_eval] theorem_by adcR16Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcR16Imm8Effect p len dst imm) t) t' = _ := by lift_value [adcR16Imm8Effect, atFlags]

@[cfg_eval] theorem adcR16Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (adcR16Imm8Effect p len dst imm)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, adcR16Imm8Effect_components])

@[cfg_eval] theorem_by adcR32Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags StatusFlags.CF (adcR32Imm8Effect p len dst imm) t) t' = _ := by lift_value [adcR32Imm8Effect, atFlags]

@[cfg_eval] theorem_by adcR32Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcR32Imm8Effect p len dst imm) t) t' = _ := by lift_value [adcR32Imm8Effect, atFlags]

@[cfg_eval] theorem_by adcR32Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcR32Imm8Effect p len dst imm) t) t' = _ := by lift_value [adcR32Imm8Effect, atFlags]

@[cfg_eval] theorem_by adcR32Imm8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcR32Imm8Effect p len dst imm) t) t' = _ := by lift_value [adcR32Imm8Effect, atFlags]

@[cfg_eval] theorem_by adcR32Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcR32Imm8Effect p len dst imm) t) t' = _ := by lift_value [adcR32Imm8Effect, atFlags]

@[cfg_eval] theorem_by adcR32Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcR32Imm8Effect p len dst imm) t) t' = _ := by lift_value [adcR32Imm8Effect, atFlags]

@[cfg_eval] theorem_by adcR32Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcR32Imm8Effect p len dst imm) t) t' = _ := by lift_value [adcR32Imm8Effect, atFlags]

@[cfg_eval] theorem adcR32Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (adcR32Imm8Effect p len dst imm)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, adcR32Imm8Effect_components])

@[cfg_eval] theorem_by adcR64Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags StatusFlags.CF (adcR64Imm8Effect p dst imm) t) t' = _ := by lift_value [adcR64Imm8Effect, atFlags]

@[cfg_eval] theorem_by adcR64Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcR64Imm8Effect p dst imm) t) t' = _ := by lift_value [adcR64Imm8Effect, atFlags]

@[cfg_eval] theorem_by adcR64Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcR64Imm8Effect p dst imm) t) t' = _ := by lift_value [adcR64Imm8Effect, atFlags]

@[cfg_eval] theorem_by adcR64Imm8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcR64Imm8Effect p dst imm) t) t' = _ := by lift_value [adcR64Imm8Effect, atFlags]

@[cfg_eval] theorem_by adcR64Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcR64Imm8Effect p dst imm) t) t' = _ := by lift_value [adcR64Imm8Effect, atFlags]

@[cfg_eval] theorem_by adcR64Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcR64Imm8Effect p dst imm) t) t' = _ := by lift_value [adcR64Imm8Effect, atFlags]

@[cfg_eval] theorem_by adcR64Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcR64Imm8Effect p dst imm) t) t' = _ := by lift_value [adcR64Imm8Effect, atFlags]

@[cfg_eval] theorem adcR64Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (adcR64Imm8Effect p dst imm)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, adcR64Imm8Effect_components])

@[cfg_eval] theorem_by adcR16Imm16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags StatusFlags.CF (adcR16Imm16Effect p len dst imm) t) t' = _ := by lift_value [adcR16Imm16Effect, atFlags]

@[cfg_eval] theorem_by adcR16Imm16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcR16Imm16Effect p len dst imm) t) t' = _ := by lift_value [adcR16Imm16Effect, atFlags]

@[cfg_eval] theorem_by adcR16Imm16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcR16Imm16Effect p len dst imm) t) t' = _ := by lift_value [adcR16Imm16Effect, atFlags]

@[cfg_eval] theorem_by adcR16Imm16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcR16Imm16Effect p len dst imm) t) t' = _ := by lift_value [adcR16Imm16Effect, atFlags]

@[cfg_eval] theorem_by adcR16Imm16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcR16Imm16Effect p len dst imm) t) t' = _ := by lift_value [adcR16Imm16Effect, atFlags]

@[cfg_eval] theorem_by adcR16Imm16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcR16Imm16Effect p len dst imm) t) t' = _ := by lift_value [adcR16Imm16Effect, atFlags]

@[cfg_eval] theorem_by adcR16Imm16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcR16Imm16Effect p len dst imm) t) t' = _ := by lift_value [adcR16Imm16Effect, atFlags]

@[cfg_eval] theorem adcR16Imm16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 16) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (adcR16Imm16Effect p len dst imm)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, adcR16Imm16Effect_components])

@[cfg_eval] theorem_by adcR32Imm32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags StatusFlags.CF (adcR32Imm32Effect p len dst imm) t) t' = _ := by lift_value [adcR32Imm32Effect, atFlags]

@[cfg_eval] theorem_by adcR32Imm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcR32Imm32Effect p len dst imm) t) t' = _ := by lift_value [adcR32Imm32Effect, atFlags]

@[cfg_eval] theorem_by adcR32Imm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcR32Imm32Effect p len dst imm) t) t' = _ := by lift_value [adcR32Imm32Effect, atFlags]

@[cfg_eval] theorem_by adcR32Imm32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcR32Imm32Effect p len dst imm) t) t' = _ := by lift_value [adcR32Imm32Effect, atFlags]

@[cfg_eval] theorem_by adcR32Imm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcR32Imm32Effect p len dst imm) t) t' = _ := by lift_value [adcR32Imm32Effect, atFlags]

@[cfg_eval] theorem_by adcR32Imm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcR32Imm32Effect p len dst imm) t) t' = _ := by lift_value [adcR32Imm32Effect, atFlags]

@[cfg_eval] theorem_by adcR32Imm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcR32Imm32Effect p len dst imm) t) t' = _ := by lift_value [adcR32Imm32Effect, atFlags]

@[cfg_eval] theorem adcR32Imm32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (adcR32Imm32Effect p len dst imm)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, adcR32Imm32Effect_components])

@[cfg_eval] theorem_by adcR64Imm32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags StatusFlags.CF (adcR64Imm32Effect p dst imm) t) t' = _ := by lift_value [adcR64Imm32Effect, atFlags]

@[cfg_eval] theorem_by adcR64Imm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcR64Imm32Effect p dst imm) t) t' = _ := by lift_value [adcR64Imm32Effect, atFlags]

@[cfg_eval] theorem_by adcR64Imm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcR64Imm32Effect p dst imm) t) t' = _ := by lift_value [adcR64Imm32Effect, atFlags]

@[cfg_eval] theorem_by adcR64Imm32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcR64Imm32Effect p dst imm) t) t' = _ := by lift_value [adcR64Imm32Effect, atFlags]

@[cfg_eval] theorem_by adcR64Imm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcR64Imm32Effect p dst imm) t) t' = _ := by lift_value [adcR64Imm32Effect, atFlags]

@[cfg_eval] theorem_by adcR64Imm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcR64Imm32Effect p dst imm) t) t' = _ := by lift_value [adcR64Imm32Effect, atFlags]

@[cfg_eval] theorem_by adcR64Imm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcR64Imm32Effect p dst imm) t) t' = _ := by lift_value [adcR64Imm32Effect, atFlags]

@[cfg_eval] theorem adcR64Imm32Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (adcR64Imm32Effect p dst imm)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, adcR64Imm32Effect_components])

@[cfg_eval] theorem_by adcR8Imm8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags StatusFlags.CF (adcR8Imm8Effect p len dst imm) t) t' = _ := by lift_value [adcR8Imm8Effect, atFlags]

@[cfg_eval] theorem_by adcR8Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcR8Imm8Effect p len dst imm) t) t' = _ := by lift_value [adcR8Imm8Effect, atFlags]

@[cfg_eval] theorem_by adcR8Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcR8Imm8Effect p len dst imm) t) t' = _ := by lift_value [adcR8Imm8Effect, atFlags]

@[cfg_eval] theorem_by adcR8Imm8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcR8Imm8Effect p len dst imm) t) t' = _ := by lift_value [adcR8Imm8Effect, atFlags]

@[cfg_eval] theorem_by adcR8Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcR8Imm8Effect p len dst imm) t) t' = _ := by lift_value [adcR8Imm8Effect, atFlags]

@[cfg_eval] theorem_by adcR8Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcR8Imm8Effect p len dst imm) t) t' = _ := by lift_value [adcR8Imm8Effect, atFlags]

@[cfg_eval] theorem_by adcR8Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcR8Imm8Effect p len dst imm) t) t' = _ := by lift_value [adcR8Imm8Effect, atFlags]

@[cfg_eval] theorem adcR8Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (adcR8Imm8Effect p len dst imm)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, adcR8Imm8Effect_components])

@[cfg_eval] theorem_by adcR8Imm8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcR8Imm8NoRexEffect p len dst imm) t) t' = _ := by lift_value [adcR8Imm8NoRexEffect, atFlags]

@[cfg_eval] theorem_by adcR8Imm8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcR8Imm8NoRexEffect p len dst imm) t) t' = _ := by lift_value [adcR8Imm8NoRexEffect, atFlags]

@[cfg_eval] theorem_by adcR8Imm8NoRexEffect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcR8Imm8NoRexEffect p len dst imm) t) t' = _ := by lift_value [adcR8Imm8NoRexEffect, atFlags]

@[cfg_eval] theorem_by adcR8Imm8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcR8Imm8NoRexEffect p len dst imm) t) t' = _ := by lift_value [adcR8Imm8NoRexEffect, atFlags]

@[cfg_eval] theorem_by adcR8Imm8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcR8Imm8NoRexEffect p len dst imm) t) t' = _ := by lift_value [adcR8Imm8NoRexEffect, atFlags]

@[cfg_eval] theorem_by adcR8Imm8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcR8Imm8NoRexEffect p len dst imm) t) t' = _ := by lift_value [adcR8Imm8NoRexEffect, atFlags]

@[cfg_eval] theorem_by adcR8Imm8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (atFlags StatusFlags.CF (adcR8Imm8NoRexEffect p len 0 imm) t) t' = _ := by lift_value [adcR8Imm8NoRexEffect, atFlags, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by adcR8Imm8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (atFlags StatusFlags.CF (adcR8Imm8NoRexEffect p len 1 imm) t) t' = _ := by lift_value [adcR8Imm8NoRexEffect, atFlags, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by adcR8Imm8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (atFlags StatusFlags.CF (adcR8Imm8NoRexEffect p len 2 imm) t) t' = _ := by lift_value [adcR8Imm8NoRexEffect, atFlags, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by adcR8Imm8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (atFlags StatusFlags.CF (adcR8Imm8NoRexEffect p len 3 imm) t) t' = _ := by lift_value [adcR8Imm8NoRexEffect, atFlags, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by adcR8Imm8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (atFlags StatusFlags.CF (adcR8Imm8NoRexEffect p len 4 imm) t) t' = _ := by lift_value [adcR8Imm8NoRexEffect, atFlags, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by adcR8Imm8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (atFlags StatusFlags.CF (adcR8Imm8NoRexEffect p len 5 imm) t) t' = _ := by lift_value [adcR8Imm8NoRexEffect, atFlags, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by adcR8Imm8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (atFlags StatusFlags.CF (adcR8Imm8NoRexEffect p len 6 imm) t) t' = _ := by lift_value [adcR8Imm8NoRexEffect, atFlags, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by adcR8Imm8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (atFlags StatusFlags.CF (adcR8Imm8NoRexEffect p len 7 imm) t) t' = _ := by lift_value [adcR8Imm8NoRexEffect, atFlags, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem adcR8Imm8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (adcR8Imm8NoRexEffect p len dst imm)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, adcR8Imm8NoRexEffect_components])

@[cfg_eval] theorem_by adcAlImm8Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (atFlags StatusFlags.CF (adcAlImm8Effect p imm) t) t' = _ := by lift_value [adcAlImm8Effect, atFlags]

@[cfg_eval] theorem_by adcAlImm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcAlImm8Effect p imm) t) t' = _ := by lift_value [adcAlImm8Effect, atFlags]

@[cfg_eval] theorem_by adcAlImm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcAlImm8Effect p imm) t) t' = _ := by lift_value [adcAlImm8Effect, atFlags]

@[cfg_eval] theorem_by adcAlImm8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcAlImm8Effect p imm) t) t' = _ := by lift_value [adcAlImm8Effect, atFlags]

@[cfg_eval] theorem_by adcAlImm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcAlImm8Effect p imm) t) t' = _ := by lift_value [adcAlImm8Effect, atFlags]

@[cfg_eval] theorem_by adcAlImm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcAlImm8Effect p imm) t) t' = _ := by lift_value [adcAlImm8Effect, atFlags]

@[cfg_eval] theorem_by adcAlImm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcAlImm8Effect p imm) t) t' = _ := by lift_value [adcAlImm8Effect, atFlags]

@[cfg_eval] theorem adcAlImm8Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (adcAlImm8Effect p imm)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, adcAlImm8Effect_components])

@[cfg_eval] theorem_by adcAxImm16Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (atFlags StatusFlags.CF (adcAxImm16Effect p imm) t) t' = _ := by lift_value [adcAxImm16Effect, atFlags]

@[cfg_eval] theorem_by adcAxImm16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcAxImm16Effect p imm) t) t' = _ := by lift_value [adcAxImm16Effect, atFlags]

@[cfg_eval] theorem_by adcAxImm16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcAxImm16Effect p imm) t) t' = _ := by lift_value [adcAxImm16Effect, atFlags]

@[cfg_eval] theorem_by adcAxImm16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcAxImm16Effect p imm) t) t' = _ := by lift_value [adcAxImm16Effect, atFlags]

@[cfg_eval] theorem_by adcAxImm16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcAxImm16Effect p imm) t) t' = _ := by lift_value [adcAxImm16Effect, atFlags]

@[cfg_eval] theorem_by adcAxImm16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcAxImm16Effect p imm) t) t' = _ := by lift_value [adcAxImm16Effect, atFlags]

@[cfg_eval] theorem_by adcAxImm16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcAxImm16Effect p imm) t) t' = _ := by lift_value [adcAxImm16Effect, atFlags]

@[cfg_eval] theorem adcAxImm16Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 16) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (adcAxImm16Effect p imm)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, adcAxImm16Effect_components])

@[cfg_eval] theorem_by adcEaxImm32Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (atFlags StatusFlags.CF (adcEaxImm32Effect p imm) t) t' = _ := by lift_value [adcEaxImm32Effect, atFlags]

@[cfg_eval] theorem_by adcEaxImm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcEaxImm32Effect p imm) t) t' = _ := by lift_value [adcEaxImm32Effect, atFlags]

@[cfg_eval] theorem_by adcEaxImm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcEaxImm32Effect p imm) t) t' = _ := by lift_value [adcEaxImm32Effect, atFlags]

@[cfg_eval] theorem_by adcEaxImm32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcEaxImm32Effect p imm) t) t' = _ := by lift_value [adcEaxImm32Effect, atFlags]

@[cfg_eval] theorem_by adcEaxImm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcEaxImm32Effect p imm) t) t' = _ := by lift_value [adcEaxImm32Effect, atFlags]

@[cfg_eval] theorem_by adcEaxImm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcEaxImm32Effect p imm) t) t' = _ := by lift_value [adcEaxImm32Effect, atFlags]

@[cfg_eval] theorem_by adcEaxImm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcEaxImm32Effect p imm) t) t' = _ := by lift_value [adcEaxImm32Effect, atFlags]

@[cfg_eval] theorem adcEaxImm32Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (adcEaxImm32Effect p imm)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, adcEaxImm32Effect_components])

@[cfg_eval] theorem_by adcRaxImm32Effect_rax {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (atFlags StatusFlags.CF (adcRaxImm32Effect p imm) t) t' = _ := by lift_value [adcRaxImm32Effect, atFlags]

@[cfg_eval] theorem_by adcRaxImm32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcRaxImm32Effect p imm) t) t' = _ := by lift_value [adcRaxImm32Effect, atFlags]

@[cfg_eval] theorem_by adcRaxImm32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcRaxImm32Effect p imm) t) t' = _ := by lift_value [adcRaxImm32Effect, atFlags]

@[cfg_eval] theorem_by adcRaxImm32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcRaxImm32Effect p imm) t) t' = _ := by lift_value [adcRaxImm32Effect, atFlags]

@[cfg_eval] theorem_by adcRaxImm32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcRaxImm32Effect p imm) t) t' = _ := by lift_value [adcRaxImm32Effect, atFlags]

@[cfg_eval] theorem_by adcRaxImm32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcRaxImm32Effect p imm) t) t' = _ := by lift_value [adcRaxImm32Effect, atFlags]

@[cfg_eval] theorem_by adcRaxImm32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcRaxImm32Effect p imm) t) t' = _ := by lift_value [adcRaxImm32Effect, atFlags]

@[cfg_eval] theorem adcRaxImm32Effect_exec (code : CodeMap) (p : BitVec 64) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags StatusFlags.CF (adcRaxImm32Effect p imm)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, adcRaxImm32Effect_components])

@[cfg_eval] theorem_by adcR16M16Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags StatusFlags.CF (adcR16M16Effect p len dst am) t) t' = _ := by lift_value [adcR16M16Effect, atFlags]

@[cfg_eval] theorem_by adcR16M16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcR16M16Effect p len dst am) t) t' = _ := by lift_value [adcR16M16Effect, atFlags]

@[cfg_eval] theorem_by adcR16M16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcR16M16Effect p len dst am) t) t' = _ := by lift_value [adcR16M16Effect, atFlags]

@[cfg_eval] theorem_by adcR16M16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcR16M16Effect p len dst am) t) t' = _ := by lift_value [adcR16M16Effect, atFlags]

@[cfg_eval] theorem_by adcR16M16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcR16M16Effect p len dst am) t) t' = _ := by lift_value [adcR16M16Effect, atFlags]

@[cfg_eval] theorem_by adcR16M16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcR16M16Effect p len dst am) t) t' = _ := by lift_value [adcR16M16Effect, atFlags]

@[cfg_eval] theorem_by adcR16M16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcR16M16Effect p len dst am) t) t' = _ := by lift_value [adcR16M16Effect, atFlags]

@[cfg_eval ↓] theorem adcR16M16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 2) (atFlags StatusFlags.CF (adcR16M16Effect p len dst am)) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 2 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [atFlags, adcR16M16Effect_components])

@[cfg_eval] theorem_by adcR32M32Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags StatusFlags.CF (adcR32M32Effect p len dst am) t) t' = _ := by lift_value [adcR32M32Effect, atFlags]

@[cfg_eval] theorem_by adcR32M32Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcR32M32Effect p len dst am) t) t' = _ := by lift_value [adcR32M32Effect, atFlags]

@[cfg_eval] theorem_by adcR32M32Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcR32M32Effect p len dst am) t) t' = _ := by lift_value [adcR32M32Effect, atFlags]

@[cfg_eval] theorem_by adcR32M32Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcR32M32Effect p len dst am) t) t' = _ := by lift_value [adcR32M32Effect, atFlags]

@[cfg_eval] theorem_by adcR32M32Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcR32M32Effect p len dst am) t) t' = _ := by lift_value [adcR32M32Effect, atFlags]

@[cfg_eval] theorem_by adcR32M32Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcR32M32Effect p len dst am) t) t' = _ := by lift_value [adcR32M32Effect, atFlags]

@[cfg_eval] theorem_by adcR32M32Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcR32M32Effect p len dst am) t) t' = _ := by lift_value [adcR32M32Effect, atFlags]

@[cfg_eval ↓] theorem adcR32M32Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 4) (atFlags StatusFlags.CF (adcR32M32Effect p len dst am)) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 4 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [atFlags, adcR32M32Effect_components])

@[cfg_eval] theorem_by adcR64M64Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags StatusFlags.CF (adcR64M64Effect p dst am) t) t' = _ := by lift_value [adcR64M64Effect, atFlags, movLoadLen]

@[cfg_eval] theorem_by adcR64M64Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcR64M64Effect p dst am) t) t' = _ := by lift_value [adcR64M64Effect, atFlags, movLoadLen]

@[cfg_eval] theorem_by adcR64M64Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcR64M64Effect p dst am) t) t' = _ := by lift_value [adcR64M64Effect, atFlags, movLoadLen]

@[cfg_eval] theorem_by adcR64M64Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcR64M64Effect p dst am) t) t' = _ := by lift_value [adcR64M64Effect, atFlags, movLoadLen]

@[cfg_eval] theorem_by adcR64M64Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcR64M64Effect p dst am) t) t' = _ := by lift_value [adcR64M64Effect, atFlags, movLoadLen]

@[cfg_eval] theorem_by adcR64M64Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcR64M64Effect p dst am) t) t' = _ := by lift_value [adcR64M64Effect, atFlags, movLoadLen]

@[cfg_eval] theorem_by adcR64M64Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcR64M64Effect p dst am) t) t' = _ := by lift_value [adcR64M64Effect, atFlags, movLoadLen]

@[cfg_eval ↓] theorem adcR64M64Effect_exec (code : CodeMap) (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 8) (atFlags StatusFlags.CF (adcR64M64Effect p dst am)) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 8 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [atFlags, adcR64M64Effect_components])

@[cfg_eval] theorem_by adcR8M8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags StatusFlags.CF (adcR8M8Effect p len dst am) t) t' = _ := by lift_value [adcR8M8Effect, atFlags]

@[cfg_eval] theorem_by adcR8M8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcR8M8Effect p len dst am) t) t' = _ := by lift_value [adcR8M8Effect, atFlags]

@[cfg_eval] theorem_by adcR8M8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcR8M8Effect p len dst am) t) t' = _ := by lift_value [adcR8M8Effect, atFlags]

@[cfg_eval] theorem_by adcR8M8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcR8M8Effect p len dst am) t) t' = _ := by lift_value [adcR8M8Effect, atFlags]

@[cfg_eval] theorem_by adcR8M8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcR8M8Effect p len dst am) t) t' = _ := by lift_value [adcR8M8Effect, atFlags]

@[cfg_eval] theorem_by adcR8M8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcR8M8Effect p len dst am) t) t' = _ := by lift_value [adcR8M8Effect, atFlags]

@[cfg_eval] theorem_by adcR8M8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcR8M8Effect p len dst am) t) t' = _ := by lift_value [adcR8M8Effect, atFlags]

@[cfg_eval ↓] theorem adcR8M8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 1) (atFlags StatusFlags.CF (adcR8M8Effect p len dst am)) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 1 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [atFlags, adcR8M8Effect_components])

@[cfg_eval] theorem_by adcR8M8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcR8M8NoRexEffect p len dst am) t) t' = _ := by lift_value [adcR8M8NoRexEffect, atFlags]

@[cfg_eval] theorem_by adcR8M8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcR8M8NoRexEffect p len dst am) t) t' = _ := by lift_value [adcR8M8NoRexEffect, atFlags]

@[cfg_eval] theorem_by adcR8M8NoRexEffect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcR8M8NoRexEffect p len dst am) t) t' = _ := by lift_value [adcR8M8NoRexEffect, atFlags]

@[cfg_eval] theorem_by adcR8M8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcR8M8NoRexEffect p len dst am) t) t' = _ := by lift_value [adcR8M8NoRexEffect, atFlags]

@[cfg_eval] theorem_by adcR8M8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcR8M8NoRexEffect p len dst am) t) t' = _ := by lift_value [adcR8M8NoRexEffect, atFlags]

@[cfg_eval] theorem_by adcR8M8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcR8M8NoRexEffect p len dst am) t) t' = _ := by lift_value [adcR8M8NoRexEffect, atFlags]

@[cfg_eval] theorem_by adcR8M8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (atFlags StatusFlags.CF (adcR8M8NoRexEffect p len 0 am) t) t' = _ := by lift_value [adcR8M8NoRexEffect, atFlags, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by adcR8M8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (atFlags StatusFlags.CF (adcR8M8NoRexEffect p len 1 am) t) t' = _ := by lift_value [adcR8M8NoRexEffect, atFlags, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by adcR8M8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (atFlags StatusFlags.CF (adcR8M8NoRexEffect p len 2 am) t) t' = _ := by lift_value [adcR8M8NoRexEffect, atFlags, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by adcR8M8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (atFlags StatusFlags.CF (adcR8M8NoRexEffect p len 3 am) t) t' = _ := by lift_value [adcR8M8NoRexEffect, atFlags, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by adcR8M8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (atFlags StatusFlags.CF (adcR8M8NoRexEffect p len 4 am) t) t' = _ := by lift_value [adcR8M8NoRexEffect, atFlags, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by adcR8M8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (atFlags StatusFlags.CF (adcR8M8NoRexEffect p len 5 am) t) t' = _ := by lift_value [adcR8M8NoRexEffect, atFlags, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by adcR8M8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (atFlags StatusFlags.CF (adcR8M8NoRexEffect p len 6 am) t) t' = _ := by lift_value [adcR8M8NoRexEffect, atFlags, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by adcR8M8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (atFlags StatusFlags.CF (adcR8M8NoRexEffect p len 7 am) t) t' = _ := by lift_value [adcR8M8NoRexEffect, atFlags, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval ↓] theorem adcR8M8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (am : AddrMode) (L : Nat) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 L)) 1) (atFlags StatusFlags.CF (adcR8M8NoRexEffect p len dst am)) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 L)) 1 then
        some (⟨1, 0⟩, mem) else none :=
  Op.eval_exec_load (by lift_no_mem [atFlags, adcR8M8NoRexEffect_components])

@[cfg_eval] theorem_by adcMREffect16_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcMREffect p len 16 src am) t) t' = _ := by lift_value [adcMREffect, atFlags]

@[cfg_eval] theorem_by adcMREffect16_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcMREffect p len 16 src am) t) t' = _ := by lift_value [adcMREffect, atFlags]

@[cfg_eval] theorem_by adcMREffect16_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcMREffect p len 16 src am) t) t' = _ := by lift_value [adcMREffect, atFlags]

@[cfg_eval] theorem_by adcMREffect16_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcMREffect p len 16 src am) t) t' = _ := by lift_value [adcMREffect, atFlags]

@[cfg_eval] theorem_by adcMREffect16_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcMREffect p len 16 src am) t) t' = _ := by lift_value [adcMREffect, atFlags]

@[cfg_eval] theorem_by adcMREffect16_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcMREffect p len 16 src am) t) t' = _ := by lift_value [adcMREffect, atFlags]

@[cfg_eval ↓] theorem_by adcMREffect16_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (atFlags StatusFlags.CF (adcMREffect p len 16 src am) t).writes).external = _ := by lift_value [adcMREffect, atFlags]

@[cfg_eval ↓] theorem_by adcMREffect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (atFlags StatusFlags.CF (adcMREffect p len 16 src am)) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [adcMREffect, atFlags]
  · simp only [atFlags, adcMREffect_components]; rfl

@[cfg_eval] theorem_by adcMREffect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcMREffect p len 32 src am) t) t' = _ := by lift_value [adcMREffect, atFlags]

@[cfg_eval] theorem_by adcMREffect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcMREffect p len 32 src am) t) t' = _ := by lift_value [adcMREffect, atFlags]

@[cfg_eval] theorem_by adcMREffect32_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcMREffect p len 32 src am) t) t' = _ := by lift_value [adcMREffect, atFlags]

@[cfg_eval] theorem_by adcMREffect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcMREffect p len 32 src am) t) t' = _ := by lift_value [adcMREffect, atFlags]

@[cfg_eval] theorem_by adcMREffect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcMREffect p len 32 src am) t) t' = _ := by lift_value [adcMREffect, atFlags]

@[cfg_eval] theorem_by adcMREffect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcMREffect p len 32 src am) t) t' = _ := by lift_value [adcMREffect, atFlags]

@[cfg_eval ↓] theorem_by adcMREffect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (atFlags StatusFlags.CF (adcMREffect p len 32 src am) t).writes).external = _ := by lift_value [adcMREffect, atFlags]

@[cfg_eval ↓] theorem_by adcMREffect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (atFlags StatusFlags.CF (adcMREffect p len 32 src am)) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [adcMREffect, atFlags]
  · simp only [atFlags, adcMREffect_components]; rfl

@[cfg_eval] theorem_by adcMREffect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcMREffect p len 64 src am) t) t' = _ := by lift_value [adcMREffect, atFlags]

@[cfg_eval] theorem_by adcMREffect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcMREffect p len 64 src am) t) t' = _ := by lift_value [adcMREffect, atFlags]

@[cfg_eval] theorem_by adcMREffect64_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcMREffect p len 64 src am) t) t' = _ := by lift_value [adcMREffect, atFlags]

@[cfg_eval] theorem_by adcMREffect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcMREffect p len 64 src am) t) t' = _ := by lift_value [adcMREffect, atFlags]

@[cfg_eval] theorem_by adcMREffect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcMREffect p len 64 src am) t) t' = _ := by lift_value [adcMREffect, atFlags]

@[cfg_eval] theorem_by adcMREffect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcMREffect p len 64 src am) t) t' = _ := by lift_value [adcMREffect, atFlags]

@[cfg_eval ↓] theorem_by adcMREffect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (atFlags StatusFlags.CF (adcMREffect p len 64 src am) t).writes).external = _ := by lift_value [adcMREffect, atFlags]

@[cfg_eval ↓] theorem_by adcMREffect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (atFlags StatusFlags.CF (adcMREffect p len 64 src am)) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [adcMREffect, atFlags]
  · simp only [atFlags, adcMREffect_components]; rfl

@[cfg_eval] theorem_by adcMREffect8_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcMREffect p len 8 src am) t) t' = _ := by lift_value [adcMREffect, atFlags]

@[cfg_eval] theorem_by adcMREffect8_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcMREffect p len 8 src am) t) t' = _ := by lift_value [adcMREffect, atFlags]

@[cfg_eval] theorem_by adcMREffect8_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcMREffect p len 8 src am) t) t' = _ := by lift_value [adcMREffect, atFlags]

@[cfg_eval] theorem_by adcMREffect8_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcMREffect p len 8 src am) t) t' = _ := by lift_value [adcMREffect, atFlags]

@[cfg_eval] theorem_by adcMREffect8_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcMREffect p len 8 src am) t) t' = _ := by lift_value [adcMREffect, atFlags]

@[cfg_eval] theorem_by adcMREffect8_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcMREffect p len 8 src am) t) t' = _ := by lift_value [adcMREffect, atFlags]

@[cfg_eval ↓] theorem_by adcMREffect8_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (atFlags StatusFlags.CF (adcMREffect p len 8 src am) t).writes).external = _ := by lift_value [adcMREffect, atFlags]

@[cfg_eval ↓] theorem_by adcMREffect8_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (atFlags StatusFlags.CF (adcMREffect p len 8 src am)) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [adcMREffect, atFlags]
  · simp only [atFlags, adcMREffect_components]; rfl

@[cfg_eval] theorem_by adcM8R8NoRexEffect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcM8R8NoRexEffect p len src am) t) t' = _ := by lift_value [adcM8R8NoRexEffect, atFlags]

@[cfg_eval] theorem_by adcM8R8NoRexEffect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcM8R8NoRexEffect p len src am) t) t' = _ := by lift_value [adcM8R8NoRexEffect, atFlags]

@[cfg_eval] theorem_by adcM8R8NoRexEffect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcM8R8NoRexEffect p len src am) t) t' = _ := by lift_value [adcM8R8NoRexEffect, atFlags]

@[cfg_eval] theorem_by adcM8R8NoRexEffect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcM8R8NoRexEffect p len src am) t) t' = _ := by lift_value [adcM8R8NoRexEffect, atFlags]

@[cfg_eval] theorem_by adcM8R8NoRexEffect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcM8R8NoRexEffect p len src am) t) t' = _ := by lift_value [adcM8R8NoRexEffect, atFlags]

@[cfg_eval] theorem_by adcM8R8NoRexEffect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcM8R8NoRexEffect p len src am) t) t' = _ := by lift_value [adcM8R8NoRexEffect, atFlags]

@[cfg_eval ↓] theorem_by adcM8R8NoRexEffect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (atFlags StatusFlags.CF (adcM8R8NoRexEffect p len src am) t).writes).external = _ := by lift_value [adcM8R8NoRexEffect, atFlags]

@[cfg_eval ↓] theorem_by adcM8R8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (src : BitVec 3) (am : AddrMode) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (atFlags StatusFlags.CF (adcM8R8NoRexEffect p len src am)) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [adcM8R8NoRexEffect, atFlags]
  · simp only [atFlags, adcM8R8NoRexEffect_components]; rfl

@[cfg_eval] theorem_by adcM8Imm8Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcM8Imm8Effect p len am imm) t) t' = _ := by lift_value [adcM8Imm8Effect, atFlags]

@[cfg_eval] theorem_by adcM8Imm8Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcM8Imm8Effect p len am imm) t) t' = _ := by lift_value [adcM8Imm8Effect, atFlags]

@[cfg_eval] theorem_by adcM8Imm8Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcM8Imm8Effect p len am imm) t) t' = _ := by lift_value [adcM8Imm8Effect, atFlags]

@[cfg_eval] theorem_by adcM8Imm8Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcM8Imm8Effect p len am imm) t) t' = _ := by lift_value [adcM8Imm8Effect, atFlags]

@[cfg_eval] theorem_by adcM8Imm8Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcM8Imm8Effect p len am imm) t) t' = _ := by lift_value [adcM8Imm8Effect, atFlags]

@[cfg_eval] theorem_by adcM8Imm8Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcM8Imm8Effect p len am imm) t) t' = _ := by lift_value [adcM8Imm8Effect, atFlags]

@[cfg_eval ↓] theorem_by adcM8Imm8Effect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t : X86.State σ) :
    (applyWrites t (atFlags StatusFlags.CF (adcM8Imm8Effect p len am imm) t).writes).external = _ := by lift_value [adcM8Imm8Effect, atFlags]

@[cfg_eval ↓] theorem_by adcM8Imm8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (atFlags StatusFlags.CF (adcM8Imm8Effect p len am imm)) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [adcM8Imm8Effect, atFlags]
  · simp only [atFlags, adcM8Imm8Effect_components]; rfl

@[cfg_eval] theorem_by adcMImm8Effect16_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcMImm8Effect p len 16 am imm) t) t' = _ := by lift_value [adcMImm8Effect, atFlags]

@[cfg_eval] theorem_by adcMImm8Effect16_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcMImm8Effect p len 16 am imm) t) t' = _ := by lift_value [adcMImm8Effect, atFlags]

@[cfg_eval] theorem_by adcMImm8Effect16_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcMImm8Effect p len 16 am imm) t) t' = _ := by lift_value [adcMImm8Effect, atFlags]

@[cfg_eval] theorem_by adcMImm8Effect16_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcMImm8Effect p len 16 am imm) t) t' = _ := by lift_value [adcMImm8Effect, atFlags]

@[cfg_eval] theorem_by adcMImm8Effect16_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcMImm8Effect p len 16 am imm) t) t' = _ := by lift_value [adcMImm8Effect, atFlags]

@[cfg_eval] theorem_by adcMImm8Effect16_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcMImm8Effect p len 16 am imm) t) t' = _ := by lift_value [adcMImm8Effect, atFlags]

@[cfg_eval ↓] theorem_by adcMImm8Effect16_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t : X86.State σ) :
    (applyWrites t (atFlags StatusFlags.CF (adcMImm8Effect p len 16 am imm) t).writes).external = _ := by lift_value [adcMImm8Effect, atFlags]

@[cfg_eval ↓] theorem_by adcMImm8Effect16_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (atFlags StatusFlags.CF (adcMImm8Effect p len 16 am imm)) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [adcMImm8Effect, atFlags]
  · simp only [atFlags, adcMImm8Effect_components]; rfl

@[cfg_eval] theorem_by adcMImm8Effect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcMImm8Effect p len 32 am imm) t) t' = _ := by lift_value [adcMImm8Effect, atFlags]

@[cfg_eval] theorem_by adcMImm8Effect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcMImm8Effect p len 32 am imm) t) t' = _ := by lift_value [adcMImm8Effect, atFlags]

@[cfg_eval] theorem_by adcMImm8Effect32_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcMImm8Effect p len 32 am imm) t) t' = _ := by lift_value [adcMImm8Effect, atFlags]

@[cfg_eval] theorem_by adcMImm8Effect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcMImm8Effect p len 32 am imm) t) t' = _ := by lift_value [adcMImm8Effect, atFlags]

@[cfg_eval] theorem_by adcMImm8Effect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcMImm8Effect p len 32 am imm) t) t' = _ := by lift_value [adcMImm8Effect, atFlags]

@[cfg_eval] theorem_by adcMImm8Effect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcMImm8Effect p len 32 am imm) t) t' = _ := by lift_value [adcMImm8Effect, atFlags]

@[cfg_eval ↓] theorem_by adcMImm8Effect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t : X86.State σ) :
    (applyWrites t (atFlags StatusFlags.CF (adcMImm8Effect p len 32 am imm) t).writes).external = _ := by lift_value [adcMImm8Effect, atFlags]

@[cfg_eval ↓] theorem_by adcMImm8Effect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (atFlags StatusFlags.CF (adcMImm8Effect p len 32 am imm)) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [adcMImm8Effect, atFlags]
  · simp only [atFlags, adcMImm8Effect_components]; rfl

@[cfg_eval] theorem_by adcMImm8Effect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcMImm8Effect p len 64 am imm) t) t' = _ := by lift_value [adcMImm8Effect, atFlags]

@[cfg_eval] theorem_by adcMImm8Effect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcMImm8Effect p len 64 am imm) t) t' = _ := by lift_value [adcMImm8Effect, atFlags]

@[cfg_eval] theorem_by adcMImm8Effect64_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcMImm8Effect p len 64 am imm) t) t' = _ := by lift_value [adcMImm8Effect, atFlags]

@[cfg_eval] theorem_by adcMImm8Effect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcMImm8Effect p len 64 am imm) t) t' = _ := by lift_value [adcMImm8Effect, atFlags]

@[cfg_eval] theorem_by adcMImm8Effect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcMImm8Effect p len 64 am imm) t) t' = _ := by lift_value [adcMImm8Effect, atFlags]

@[cfg_eval] theorem_by adcMImm8Effect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcMImm8Effect p len 64 am imm) t) t' = _ := by lift_value [adcMImm8Effect, atFlags]

@[cfg_eval ↓] theorem_by adcMImm8Effect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (t : X86.State σ) :
    (applyWrites t (atFlags StatusFlags.CF (adcMImm8Effect p len 64 am imm) t).writes).external = _ := by lift_value [adcMImm8Effect, atFlags]

@[cfg_eval ↓] theorem_by adcMImm8Effect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (atFlags StatusFlags.CF (adcMImm8Effect p len 64 am imm)) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [adcMImm8Effect, atFlags]
  · simp only [atFlags, adcMImm8Effect_components]; rfl

@[cfg_eval] theorem_by adcM16Imm16Effect_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcM16Imm16Effect p len am imm) t) t' = _ := by lift_value [adcM16Imm16Effect, atFlags]

@[cfg_eval] theorem_by adcM16Imm16Effect_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcM16Imm16Effect p len am imm) t) t' = _ := by lift_value [adcM16Imm16Effect, atFlags]

@[cfg_eval] theorem_by adcM16Imm16Effect_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcM16Imm16Effect p len am imm) t) t' = _ := by lift_value [adcM16Imm16Effect, atFlags]

@[cfg_eval] theorem_by adcM16Imm16Effect_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcM16Imm16Effect p len am imm) t) t' = _ := by lift_value [adcM16Imm16Effect, atFlags]

@[cfg_eval] theorem_by adcM16Imm16Effect_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcM16Imm16Effect p len am imm) t) t' = _ := by lift_value [adcM16Imm16Effect, atFlags]

@[cfg_eval] theorem_by adcM16Imm16Effect_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcM16Imm16Effect p len am imm) t) t' = _ := by lift_value [adcM16Imm16Effect, atFlags]

@[cfg_eval ↓] theorem_by adcM16Imm16Effect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (t : X86.State σ) :
    (applyWrites t (atFlags StatusFlags.CF (adcM16Imm16Effect p len am imm) t).writes).external = _ := by lift_value [adcM16Imm16Effect, atFlags]

@[cfg_eval ↓] theorem_by adcM16Imm16Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 16) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 2) (atFlags StatusFlags.CF (adcM16Imm16Effect p len am imm)) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [adcM16Imm16Effect, atFlags]
  · simp only [atFlags, adcM16Imm16Effect_components]; rfl

@[cfg_eval] theorem_by adcMImm32Effect32_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcMImm32Effect p len 32 am imm) t) t' = _ := by lift_value [adcMImm32Effect, atFlags]

@[cfg_eval] theorem_by adcMImm32Effect32_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcMImm32Effect p len 32 am imm) t) t' = _ := by lift_value [adcMImm32Effect, atFlags]

@[cfg_eval] theorem_by adcMImm32Effect32_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcMImm32Effect p len 32 am imm) t) t' = _ := by lift_value [adcMImm32Effect, atFlags]

@[cfg_eval] theorem_by adcMImm32Effect32_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcMImm32Effect p len 32 am imm) t) t' = _ := by lift_value [adcMImm32Effect, atFlags]

@[cfg_eval] theorem_by adcMImm32Effect32_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcMImm32Effect p len 32 am imm) t) t' = _ := by lift_value [adcMImm32Effect, atFlags]

@[cfg_eval] theorem_by adcMImm32Effect32_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcMImm32Effect p len 32 am imm) t) t' = _ := by lift_value [adcMImm32Effect, atFlags]

@[cfg_eval ↓] theorem_by adcMImm32Effect32_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t : X86.State σ) :
    (applyWrites t (atFlags StatusFlags.CF (adcMImm32Effect p len 32 am imm) t).writes).external = _ := by lift_value [adcMImm32Effect, atFlags]

@[cfg_eval ↓] theorem_by adcMImm32Effect32_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 4) (atFlags StatusFlags.CF (adcMImm32Effect p len 32 am imm)) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [adcMImm32Effect, atFlags]
  · simp only [atFlags, adcMImm32Effect_components]; rfl

@[cfg_eval] theorem_by adcMImm32Effect64_CF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .CF).value (atFlags StatusFlags.CF (adcMImm32Effect p len 64 am imm) t) t' = _ := by lift_value [adcMImm32Effect, atFlags]

@[cfg_eval] theorem_by adcMImm32Effect64_PF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .PF).value (atFlags StatusFlags.CF (adcMImm32Effect p len 64 am imm) t) t' = _ := by lift_value [adcMImm32Effect, atFlags]

@[cfg_eval] theorem_by adcMImm32Effect64_AF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .AF).value (atFlags StatusFlags.CF (adcMImm32Effect p len 64 am imm) t) t' = _ := by lift_value [adcMImm32Effect, atFlags]

@[cfg_eval] theorem_by adcMImm32Effect64_ZF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .ZF).value (atFlags StatusFlags.CF (adcMImm32Effect p len 64 am imm) t) t' = _ := by lift_value [adcMImm32Effect, atFlags]

@[cfg_eval] theorem_by adcMImm32Effect64_SF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .SF).value (atFlags StatusFlags.CF (adcMImm32Effect p len 64 am imm) t) t' = _ := by lift_value [adcMImm32Effect, atFlags]

@[cfg_eval] theorem_by adcMImm32Effect64_OF {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t t' : X86.State σ) :
    (EffectPart.flag .OF).value (atFlags StatusFlags.CF (adcMImm32Effect p len 64 am imm) t) t' = _ := by lift_value [adcMImm32Effect, atFlags]

@[cfg_eval ↓] theorem_by adcMImm32Effect64_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (t : X86.State σ) :
    (applyWrites t (atFlags StatusFlags.CF (adcMImm32Effect p len 64 am imm) t).writes).external = _ := by lift_value [adcMImm32Effect, atFlags]

@[cfg_eval ↓] theorem_by adcMImm32Effect64_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 32) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8) (atFlags StatusFlags.CF (adcMImm32Effect p len 64 am imm)) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [adcMImm32Effect, atFlags]
  · simp only [atFlags, adcMImm32Effect_components]; rfl

end X86Proofs.Lift
