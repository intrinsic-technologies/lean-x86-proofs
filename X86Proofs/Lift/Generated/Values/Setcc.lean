import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Setcc.Generated.M8.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Lift.IR
import X86Proofs.Lift.Lemma.Lockstep
import X86Proofs.Program.ReadWrite.Store

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval] theorem_by setccR8Effect_dst {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (cc : BitVec 4) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr dst)).value (atFlags (condHolds cc) (setccR8Effect p len dst) t) t' = _ := by lift_value [setccR8Effect, atFlags]

@[cfg_eval] theorem setccR8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 5) (cc : BitVec 4) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags (condHolds cc) (setccR8Effect p len dst)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, setccR8Effect_components])

@[cfg_eval] theorem_by setccR8NoRexEffect_dst0 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (cc : BitVec 4) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (atFlags (condHolds cc) (setccR8NoRexEffect p len 0) t) t' = _ := by lift_value [setccR8NoRexEffect, atFlags, byteRegGpr_lit0, Operand.read_byteReg_lit0]

@[cfg_eval] theorem_by setccR8NoRexEffect_dst1 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (cc : BitVec 4) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (atFlags (condHolds cc) (setccR8NoRexEffect p len 1) t) t' = _ := by lift_value [setccR8NoRexEffect, atFlags, byteRegGpr_lit1, Operand.read_byteReg_lit1]

@[cfg_eval] theorem_by setccR8NoRexEffect_dst2 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (cc : BitVec 4) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (atFlags (condHolds cc) (setccR8NoRexEffect p len 2) t) t' = _ := by lift_value [setccR8NoRexEffect, atFlags, byteRegGpr_lit2, Operand.read_byteReg_lit2]

@[cfg_eval] theorem_by setccR8NoRexEffect_dst3 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (cc : BitVec 4) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (atFlags (condHolds cc) (setccR8NoRexEffect p len 3) t) t' = _ := by lift_value [setccR8NoRexEffect, atFlags, byteRegGpr_lit3, Operand.read_byteReg_lit3]

@[cfg_eval] theorem_by setccR8NoRexEffect_dst4 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (cc : BitVec 4) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 0)).value (atFlags (condHolds cc) (setccR8NoRexEffect p len 4) t) t' = _ := by lift_value [setccR8NoRexEffect, atFlags, byteRegGpr_lit4, Operand.read_byteReg_lit4]

@[cfg_eval] theorem_by setccR8NoRexEffect_dst5 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (cc : BitVec 4) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 1)).value (atFlags (condHolds cc) (setccR8NoRexEffect p len 5) t) t' = _ := by lift_value [setccR8NoRexEffect, atFlags, byteRegGpr_lit5, Operand.read_byteReg_lit5]

@[cfg_eval] theorem_by setccR8NoRexEffect_dst6 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (cc : BitVec 4) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 2)).value (atFlags (condHolds cc) (setccR8NoRexEffect p len 6) t) t' = _ := by lift_value [setccR8NoRexEffect, atFlags, byteRegGpr_lit6, Operand.read_byteReg_lit6]

@[cfg_eval] theorem_by setccR8NoRexEffect_dst7 {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (cc : BitVec 4) (t t' : X86.State σ) :
    (EffectPart.reg (.gpr 3)).value (atFlags (condHolds cc) (setccR8NoRexEffect p len 7) t) t' = _ := by lift_value [setccR8NoRexEffect, atFlags, byteRegGpr_lit7, Operand.read_byteReg_lit7]

@[cfg_eval] theorem setccR8NoRexEffect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (dst : BitVec 3) (cc : BitVec 4) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (fun s => s.RIP = p) (atFlags (condHolds cc) (setccR8NoRexEffect p len dst)) R) args mem = some (⟨1, 0⟩, mem) :=
  Op.eval_exec_rip (by lift_no_mem [atFlags, setccR8NoRexEffect_components])

@[cfg_eval ↓] theorem_by setccM8Effect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (cc : BitVec 4) (t : X86.State σ) :
    (applyWrites t (atFlags (condHolds cc) (setccM8Effect p len am) t).writes).external = _ := by lift_value [setccM8Effect, atFlags, storeEffect]

@[cfg_eval ↓] theorem_by setccM8Effect_exec (code : CodeMap) (p : BitVec 64) (len : Nat) (am : AddrMode) (cc : BitVec 4) (R : List Reg) (args : Values Value R.length) (mem : Ram) :
    Op.eval code (.exec p (StorePre p len (fun s => am.addr s (p + BitVec.ofNat 64 len)) 1) (atFlags (condHolds cc) (setccM8Effect p len am)) R) args mem = _ := by
  rewrite [Op.eval_exec_store fun _ => ?_]
  · lift_value [setccM8Effect, atFlags, storeEffect]
  · simp only [atFlags, setccM8Effect, storeEffect_components]; rfl

end X86Proofs.Lift
