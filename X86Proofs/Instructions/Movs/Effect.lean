import X86Proofs.Instructions.Movs.Operation
import X86Proofs.Program.ReadWrite.RepString
import X86Proofs.Step.StringModel

/-!
# One `movs`, with or without `rep`, on any machine

The effects of one string move of `n` bits (DF = 0, address size 64, no segment override), for any
memory, and the step and exact theorems of any of its encodings from the encoding's step theorem:

- `movsEffect n p len`: `movs` without a prefix at `p` (`len` bytes): the `n` bits at RSI copied
  to RDI, RSI and RDI advanced by `n / 8`, RIP past the instruction. `StepEffect.of_movs`,
  `StepExact.of_movs`: a step that runs `movsSpec n` has this effect, and writes memory exactly
  so.
- `repMovsIterEffect n p len`: one iteration of `rep movs` with RCX ≠ 0: the same move, RCX
  decremented, and RIP past the instruction if RCX reaches 0, else on it (the next iteration).
  `StepEffectRep.of_repMovs`, `StepExactRep.of_repMovs`: a step that runs one iteration
  (`repCount (movsSpec n …)`) from a state ready mid-REP has this effect up to the repeat flag,
  leaves a state ready mid-REP whose flag is `repIterFlag` (RCX still non-zero), and writes memory
  exactly so.

The encodings' theorems are `movsb_effect_step_data` (`Movs/Triple.lean`),
`rep_movsq_iter_effect_step_data` (`Movs/RepTriple.lean`) and the others
(`movsq_effect_step_data`, `rep_movsb_iter_effect_step_data`, …).
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

section Effects

variable {τ : Type} [PhysicalMemory τ]

/-- The effect of `movs` of `n` bits at `p`, an instruction of `len` bytes: RIP = `p + len`, RSI
and RDI advanced by `n / 8`, and the `n` bits at the old RDI set to the `n` bits at the old RSI. -/
def movsEffect (n : Nat) (p : BitVec 64) (len : Nat) (s : X86.State τ) : Effect where
  rip := p + BitVec.ofNat 64 len
  writes := [⟨rsi, rsi.read s + BitVec.ofNat 64 (n / 8)⟩, ⟨rdi, rdi.read s + BitVec.ofNat 64 (n / 8)⟩,
    ⟨(Operand.mem (rdi.read s) : Operand n), (Operand.mem (rsi.read s) : Operand n).read s⟩]

@[simp] theorem movsEffect_components (n : Nat) (p : BitVec 64) (len : Nat) (s : X86.State τ) :
    (movsEffect n p len s).components = [.reg 6, .reg 7, .mem (rdi.read s) (n / 8), .rip] := rfl

def repMovsStrideEffect (n : Nat) (p : BitVec 64) (len : Nat) (displacement : BitVec 64) (s : X86.State τ) : Effect where
  rip := if rcx.read s - 1 = 0 then p + BitVec.ofNat 64 len else p
  writes := [⟨rsi, rsi.read s + displacement⟩, ⟨rdi, rdi.read s + displacement⟩,
    ⟨rcx, rcx.read s - 1⟩,
    ⟨(Operand.mem (rdi.read s) : Operand n), (Operand.mem (rsi.read s) : Operand n).read s⟩]

/-- The effect of one iteration of `rep movs` of `n` bits at `p` (an instruction of `len` bytes)
with RCX ≠ 0: the move of `movsEffect`, RCX decremented, and RIP past the instruction if RCX
reaches 0, else on it. -/
def repMovsIterEffect (n : Nat) (p : BitVec 64) (len : Nat) (s : X86.State τ) : Effect :=
  repMovsStrideEffect n p len (BitVec.ofNat 64 (n / 8)) s

@[simp] theorem repMovsStrideEffect_components (n : Nat) (p : BitVec 64) (len : Nat)
    (displacement : BitVec 64) (s : X86.State τ) :
    (repMovsStrideEffect n p len displacement s).components =
      [.reg 6, .reg 7, .reg 1, .mem (rdi.read s) (n / 8), .rip] := rfl

@[simp] theorem repMovsIterEffect_components (n : Nat) (p : BitVec 64) (len : Nat)
    (s : X86.State τ) :
    (repMovsIterEffect n p len s).components =
      [.reg 6, .reg 7, .reg 1, .mem (rdi.read s) (n / 8), .rip] :=
  rfl

/-- Direction-general effect of one iteration of `rep movs` of `n` bits at `p` (`len` bytes) with
RCX ≠ 0: copies the `n` bits at RSI to RDI, advances (`DF = 0`) or decrements (`DF = 1`) RSI and
RDI by `n / 8`, decrements RCX, and moves RIP past the instruction if RCX reaches 0, else stays on
it. -/
def repMovsDirIterEffect (n : Nat) (p : BitVec 64) (len : Nat) (s : X86.State τ) : Effect where
  rip := if rcx.read s - 1 = 0 then p + BitVec.ofNat 64 len else p
  writes :=
    [⟨rsi, if (Operand.df : Operand 1).read s = 0 then rsi.read s + BitVec.ofNat 64 (n / 8)
       else rsi.read s - BitVec.ofNat 64 (n / 8)⟩,
     ⟨rdi, if (Operand.df : Operand 1).read s = 0 then rdi.read s + BitVec.ofNat 64 (n / 8)
       else rdi.read s - BitVec.ofNat 64 (n / 8)⟩,
     ⟨rcx, rcx.read s - 1⟩,
     ⟨(Operand.mem (rdi.read s) : Operand n), (Operand.mem (rsi.read s) : Operand n).read s⟩]

@[simp] theorem repMovsDirIterEffect_components (n : Nat) (p : BitVec 64) (len : Nat)
    (s : X86.State τ) :
    (repMovsDirIterEffect n p len s).components =
      [.reg 6, .reg 7, .reg 1, .mem (rdi.read s) (n / 8), .rip] :=
  rfl

end Effects

section Facts

variable {σ : Type} [PhysicalMemory σ]

/-- A string move keeps RCX. -/
theorem movsStrideSpec_rcx (n : Nat) (displacement : BitVec 64) (t : X86.State σ) :
    rcx.read (movsStrideSpec n displacement t) = rcx.read t := by
  simp only [movsStrideSpec]
  rw [Operand.read_write_reg_of_ne _ (by decide), Operand.read_write_reg_of_ne _ (by decide),
    Operand.read_reg_write_mem, Operand.read_reg_dataAccess, Operand.read_reg_dataAccess]

theorem movsSpec_rcx (n : Nat) (t : X86.State σ) : rcx.read (movsSpec n t) = rcx.read t :=
  movsStrideSpec_rcx n _ t

/-- A downward string move keeps RCX. -/
theorem movsDownSpec_rcx (n : Nat) (t : X86.State σ) :
    rcx.read (movsDownSpec n t) = rcx.read t := by
  simp only [movsDownSpec]
  rw [Operand.read_write_reg_of_ne _ (by decide), Operand.read_write_reg_of_ne _ (by decide),
    Operand.read_reg_write_mem, Operand.read_reg_dataAccess, Operand.read_reg_dataAccess]

/-- A direction-general string move keeps RCX. -/
theorem movsDirSpec_rcx (n : Nat) (t : X86.State σ) :
    rcx.read (movsDirSpec n t) = rcx.read t := by
  unfold movsDirSpec
  split
  · exact movsSpec_rcx n t
  · exact movsDownSpec_rcx n t

/-- Memory after a step that runs one direction-general `rep movs` iteration: the move. -/
theorem repMovsDirStep_external (s : X86.State σ) (len n : Nat) (ip : BitVec 64) :
    (afterStep s len fun t => repCount (movsDirSpec n { t with Next_IP := ip })).external =
      memStore s.external (rdi.read s) ((Operand.mem (rsi.read s) : Operand n).read s) := by
  simp only [afterStep, finishStep, repCount, movsDirSpec]
  split <;> rfl

/-- The general-purpose registers after one direction-general `rep movs` iteration. -/
theorem repMovsDirStep_gpr (s : X86.State σ) (len n : Nat) (ip : BitVec 64) :
    (afterStep s len fun t => repCount (movsDirSpec n { t with Next_IP := ip })).GPR =
      Vector.set
        (Vector.set
          (Vector.set s.GPR 6
            (if dfBit s.RFLAGS = 0 then s.GPR[6] + BitVec.ofNat _ (n / 8)
             else s.GPR[6] - BitVec.ofNat _ (n / 8)))
          7
          (if dfBit s.RFLAGS = 0 then s.GPR[7] + BitVec.ofNat _ (n / 8)
           else s.GPR[7] - BitVec.ofNat _ (n / 8)))
        1 (s.GPR[1] - 1) := by
  by_cases hdf : dfBit s.RFLAGS = 0
  · simp only [afterStep, finishStep, repCount, movsDirSpec]
    have h0 : dfBit (afterFetches (beforeFetch s) (len + 1)).RFLAGS = 0 := hdf
    simp only [h0, hdf, ↓reduceIte]
    simp [movsSpec, movsStrideSpec, Operand.write, Operand.read, dataAccess, afterFetches, beforeFetch,
      resetStepFields, gprIndex, mergeGPR_64, Vector.getElem_set]
    rfl
  · simp only [afterStep, finishStep, repCount, movsDirSpec]
    have h0 : ¬ dfBit (afterFetches (beforeFetch s) (len + 1)).RFLAGS = 0 := hdf
    simp only [h0, hdf, ↓reduceIte]
    simp [movsDownSpec, Operand.write, Operand.read, dataAccess, afterFetches, beforeFetch,
      resetStepFields, gprIndex, mergeGPR_64, Vector.getElem_set]
    rfl

/-- The repeat flag after one direction-general `rep movs` iteration: RCX still non-zero. -/
theorem repMovsDirStep_repeat (s : X86.State σ) (len n : Nat) (ip : BitVec 64) :
    (afterStep s len fun t => repCount (movsDirSpec n { t with Next_IP := ip })).Repeat_String_Operation =
      repIterFlag s := by
  simp only [afterStep, finishStep, repCount, movsDirSpec_rcx]
  rfl

/-- RIP after one direction-general `rep movs` iteration: past the instruction if RCX reaches 0,
else on it. -/
theorem repMovsDirStep_rip (s : X86.State σ) (len n : Nat) (ip : BitVec 64)
    (hmsr : s.«MSRLIST::In_Process» = false) :
    (afterStep s len fun t => repCount (movsDirSpec n { t with Next_IP := ip })).RIP =
      if rcx.read s - 1 = 0 then ip else s.RIP := by
  by_cases hdf : dfBit s.RFLAGS = 0
  · simp only [afterStep, finishStep, repCount, movsDirSpec]
    have h0 : dfBit (afterFetches (beforeFetch s) (len + 1)).RFLAGS = 0 := hdf
    simp only [h0, ↓reduceIte, movsSpec_rcx]
    simp [movsSpec, movsStrideSpec, Operand.write, dataAccess, afterFetches, beforeFetch, resetStepFields, hmsr]
  · simp only [afterStep, finishStep, repCount, movsDirSpec]
    have h0 : ¬ dfBit (afterFetches (beforeFetch s) (len + 1)).RFLAGS = 0 := hdf
    simp only [h0, ↓reduceIte, movsDownSpec_rcx]
    simp [movsDownSpec, Operand.write, dataAccess, afterFetches, beforeFetch, resetStepFields, hmsr]

/-- Memory after a step that runs `movsSpec n`: the move. -/
theorem movsStep_external (s : X86.State σ) (len n : Nat) (ip : BitVec 64) :
    (afterStep s len fun t => movsSpec n { t with Next_IP := ip }).external =
      memStore s.external (rdi.read s) ((Operand.mem (rsi.read s) : Operand n).read s) := rfl

/-- Memory after a step that runs one `rep movs` iteration: the move. -/
theorem repMovsStride_external (s : X86.State σ) (len n : Nat) (ip displacement : BitVec 64) :
    (afterStep s len fun t => repCount (movsStrideSpec n displacement { t with Next_IP := ip })).external =
      memStore s.external (rdi.read s) ((Operand.mem (rsi.read s) : Operand n).read s) := rfl

theorem repMovsStep_external (s : X86.State σ) (len n : Nat) (ip : BitVec 64) :
    (afterStep s len fun t => repCount (movsSpec n { t with Next_IP := ip })).external =
      memStore s.external (rdi.read s) ((Operand.mem (rsi.read s) : Operand n).read s) :=
  repMovsStride_external s len n ip _

/-- The general-purpose registers after one `movs`: RSI and RDI advanced. -/
theorem movsStep_gpr (s : X86.State σ) (len n : Nat) (ip : BitVec 64) :
    (afterStep s len fun t => movsSpec n { t with Next_IP := ip }).GPR =
      Vector.set (Vector.set s.GPR 6 (s.GPR[6] + BitVec.ofNat _ (n / 8))) 7
        (s.GPR[7] + BitVec.ofNat _ (n / 8)) := by
  simp [afterStep, finishStep, movsSpec, movsStrideSpec, Operand.write, Operand.read,
    dataAccess, afterFetches, beforeFetch, resetStepFields, gprIndex, mergeGPR_64,
    Vector.getElem_set]
  rfl

/-- The general-purpose registers after one `rep movs` iteration: RSI and RDI advanced, RCX
decremented. -/
theorem repMovsStride_gpr (s : X86.State σ) (len n : Nat) (ip displacement : BitVec 64) :
    (afterStep s len fun t => repCount (movsStrideSpec n displacement { t with Next_IP := ip })).GPR =
      Vector.set (Vector.set (Vector.set s.GPR 6 (BitVec.add s.GPR[6] displacement)) 7
        (BitVec.add s.GPR[7] displacement)) 1 (s.GPR[1] - 1) := by
  simp [repCount, afterStep, finishStep, movsStrideSpec, Operand.write, Operand.read,
    dataAccess, afterFetches, beforeFetch, resetStepFields, gprIndex, mergeGPR_64,
    Vector.getElem_set]
  rfl

theorem repMovsStep_gpr (s : X86.State σ) (len n : Nat) (ip : BitVec 64) :
    (afterStep s len fun t => repCount (movsSpec n { t with Next_IP := ip })).GPR =
      Vector.set (Vector.set (Vector.set s.GPR 6 (s.GPR[6] + BitVec.ofNat _ (n / 8))) 7
        (s.GPR[7] + BitVec.ofNat _ (n / 8))) 1 (s.GPR[1] - 1) :=
  repMovsStride_gpr s len n ip _

/-- The repeat flag after one `rep movs` iteration: RCX still non-zero. -/
theorem repMovsStride_repeat (s : X86.State σ) (len n : Nat) (ip displacement : BitVec 64) :
    (afterStep s len fun t => repCount (movsStrideSpec n displacement { t with Next_IP := ip })).Repeat_String_Operation =
      repIterFlag s := by
  simp only [afterStep, finishStep, repCount, movsStrideSpec_rcx]
  rfl

theorem repMovsStep_repeat (s : X86.State σ) (len n : Nat) (ip : BitVec 64) :
    (afterStep s len fun t => repCount (movsSpec n { t with Next_IP := ip })).Repeat_String_Operation =
      repIterFlag s :=
  repMovsStride_repeat s len n ip _

/-- RIP after one `rep movs` iteration: past the instruction if RCX reaches 0, else on it. -/
theorem repMovsStride_rip (s : X86.State σ) (len n : Nat) (ip displacement : BitVec 64)
    (hmsr : s.«MSRLIST::In_Process» = false) :
    (afterStep s len fun t => repCount (movsStrideSpec n displacement { t with Next_IP := ip })).RIP =
      if rcx.read s - 1 = 0 then ip else s.RIP := by
  simp only [afterStep, finishStep, repCount, movsStrideSpec_rcx]
  simp [movsStrideSpec, Operand.write, dataAccess, afterFetches, beforeFetch, resetStepFields, hmsr]

theorem repMovsStep_rip (s : X86.State σ) (len n : Nat) (ip : BitVec 64)
    (hmsr : s.«MSRLIST::In_Process» = false) :
    (afterStep s len fun t => repCount (movsSpec n { t with Next_IP := ip })).RIP =
      if rcx.read s - 1 = 0 then ip else s.RIP :=
  repMovsStride_rip s len n ip _ hmsr

variable [MemoryLayout σ]

/-- One `movs` changes only RSI, RDI, the bytes stored and RIP (besides the bookkeeping). -/
theorem AgreesExcept.movsStep (s : X86.State σ) (len n : Nat) (ip : BitVec 64) :
    AgreesExcept [.reg 6, .reg 7, .mem (rdi.read s) (n / 8), .rip] s
      (afterStep s len fun t => movsSpec n { t with Next_IP := ip }) := by
  refine ⟨fun c hc hm => ?_, fun cell hcell => ?_, ?_, ?_⟩
  · cases c with
    | reg r =>
      have h6' : r ≠ 6 := fun h => hc (by simp [h])
      have h6 : r.toNat ≠ 6 := fun e => h6' (BitVec.eq_of_toNat_eq e)
      have h7' : r ≠ 7 := fun h => hc (by simp [h])
      have h7 : r.toNat ≠ 7 := fun e => h7' (BitVec.eq_of_toNat_eq e)
      simp [Component.Agrees, movsStep_gpr, gprIndex, Ne.symm h6, Ne.symm h7]
    | flags => rfl
    | rip => exact absurd (by simp) hc
    | mem a len => exact absurd hm (by simp [Component.isMem])
    | xmm x => exact Component.agrees_xmm_of_zmm rfl x
    | mxcsr => rfl
    | fpr x => exact Component.agrees_fpr_of_fp87 rfl x
    | fsw => rfl
    | fcc => rfl
    | ftw => rfl
    | fcw => rfl
    | fsBase => rfl
    | gsBase => rfl
    | fpuPtr => rfl
    | df => rfl
  · rw [movsStep_external]
    exact memStore_cellByte _ _ _ cell (hcell _ (by simp))
  · simp only [fixedPart, afterStep, finishStep, movsSpec, movsStrideSpec, Operand.write, dataAccess, afterFetches,
      beforeFetch, resetStepFields]
  · rw [movsStep_external]
    exact memStore_grows _ _ _

/-- One `rep movs` iteration changes only RSI, RDI, RCX, the bytes stored and RIP (besides the
bookkeeping and the repeat flag). -/
theorem AgreesExcept.repMovsStride (s : X86.State σ) (len n : Nat) (ip displacement : BitVec 64) :
    AgreesExcept [.reg 6, .reg 7, .reg 1, .mem (rdi.read s) (n / 8), .rip] (clearRep s)
      (clearRep (afterStep s len fun t => repCount (movsStrideSpec n displacement { t with Next_IP := ip }))) := by
  refine ⟨fun c hc hm => ?_, fun cell hcell => ?_, ?_, ?_⟩
  · cases c with
    | reg r =>
      have h1' : r ≠ 1 := fun h => hc (by simp [h])
      have h1 : r.toNat ≠ 1 := fun e => h1' (BitVec.eq_of_toNat_eq e)
      have h6' : r ≠ 6 := fun h => hc (by simp [h])
      have h6 : r.toNat ≠ 6 := fun e => h6' (BitVec.eq_of_toNat_eq e)
      have h7' : r ≠ 7 := fun h => hc (by simp [h])
      have h7 : r.toNat ≠ 7 := fun e => h7' (BitVec.eq_of_toNat_eq e)
      simp [Component.Agrees, clearRep, repMovsStride_gpr, gprIndex, Ne.symm h1, Ne.symm h6,
        Ne.symm h7]
    | flags => rfl
    | rip => exact absurd (by simp) hc
    | mem a len => exact absurd hm (by simp [Component.isMem])
    | xmm x => exact Component.agrees_xmm_of_zmm rfl x
    | mxcsr => rfl
    | fpr x => exact Component.agrees_fpr_of_fp87 rfl x
    | fsw => rfl
    | fcc => rfl
    | ftw => rfl
    | fcw => rfl
    | fsBase => rfl
    | gsBase => rfl
    | fpuPtr => rfl
    | df => rfl
  · rw [clearRep_external, clearRep_external, repMovsStride_external]
    exact memStore_cellByte _ _ _ cell (hcell _ (by simp))
  · simp only [fixedPart, clearRep, repCount, afterStep, finishStep, movsStrideSpec,
      Operand.write, dataAccess, afterFetches, beforeFetch, resetStepFields]
  · rw [clearRep_external, clearRep_external, repMovsStride_external]
    exact memStore_grows _ _ _

theorem AgreesExcept.repMovsStep (s : X86.State σ) (len n : Nat) (ip : BitVec 64) :
    AgreesExcept [.reg 6, .reg 7, .reg 1, .mem (rdi.read s) (n / 8), .rip] (clearRep s)
      (clearRep (afterStep s len fun t => repCount (movsSpec n { t with Next_IP := ip }))) :=
  AgreesExcept.repMovsStride s len n ip _

/-- One direction-general `rep movs` iteration changes only RSI, RDI, RCX, the bytes stored and
RIP (besides the bookkeeping and the repeat flag). -/
theorem AgreesExcept.repMovsDirStep (s : X86.State σ) (len n : Nat) (ip : BitVec 64) :
    AgreesExcept [.reg 6, .reg 7, .reg 1, .mem (rdi.read s) (n / 8), .rip] (clearRep s)
      (clearRep (afterStep s len fun t => repCount (movsDirSpec n { t with Next_IP := ip }))) := by
  refine ⟨fun c hc hm => ?_, fun cell hcell => ?_, ?_, ?_⟩
  · cases c with
    | reg r =>
      have h1' : r ≠ 1 := fun h => hc (by simp [h])
      have h1 : r.toNat ≠ 1 := fun e => h1' (BitVec.eq_of_toNat_eq e)
      have h6' : r ≠ 6 := fun h => hc (by simp [h])
      have h6 : r.toNat ≠ 6 := fun e => h6' (BitVec.eq_of_toNat_eq e)
      have h7' : r ≠ 7 := fun h => hc (by simp [h])
      have h7 : r.toNat ≠ 7 := fun e => h7' (BitVec.eq_of_toNat_eq e)
      simp [Component.Agrees, clearRep, repMovsDirStep_gpr, gprIndex, Ne.symm h1, Ne.symm h6,
        Ne.symm h7]
    | flags =>
      simp only [Component.Agrees, clearRep, afterStep, finishStep, repCount, movsDirSpec]
      split <;> rfl
    | rip => exact absurd (by simp) hc
    | mem a len => exact absurd hm (by simp [Component.isMem])
    | xmm x =>
      apply Component.agrees_xmm_of_zmm _ x
      simp only [clearRep, afterStep, finishStep, repCount, movsDirSpec]
      split <;> rfl
    | mxcsr =>
      simp only [Component.Agrees, clearRep, afterStep, finishStep, repCount, movsDirSpec]
      split <;> rfl
    | fpr x =>
      apply Component.agrees_fpr_of_fp87 _ x
      simp only [clearRep, afterStep, finishStep, repCount, movsDirSpec]
      split <;> rfl
    | fsw =>
      simp only [Component.Agrees, clearRep, afterStep, finishStep, repCount, movsDirSpec]
      split <;> rfl
    | fcc =>
      simp only [Component.Agrees, clearRep, afterStep, finishStep, repCount, movsDirSpec]
      split <;> rfl
    | ftw =>
      simp only [Component.Agrees, clearRep, afterStep, finishStep, repCount, movsDirSpec]
      split <;> rfl
    | fcw =>
      simp only [Component.Agrees, clearRep, afterStep, finishStep, repCount, movsDirSpec]
      split <;> rfl
    | fsBase =>
      simp only [Component.Agrees, clearRep, afterStep, finishStep, repCount, movsDirSpec]
      split <;> rfl
    | gsBase =>
      simp only [Component.Agrees, clearRep, afterStep, finishStep, repCount, movsDirSpec]
      split <;> rfl
    | fpuPtr =>
      simp only [Component.Agrees, clearRep, afterStep, finishStep, repCount, movsDirSpec]
      split <;> rfl
    | df =>
      simp only [Component.Agrees, clearRep, afterStep, finishStep, repCount, movsDirSpec]
      split <;> rfl
  · rw [clearRep_external, clearRep_external, repMovsDirStep_external]
    exact memStore_cellByte _ _ _ cell (hcell _ (by simp))
  · simp only [fixedPart, clearRep, repCount, afterStep, finishStep, movsDirSpec]
    split <;>
      simp only [movsSpec, movsStrideSpec, movsDownSpec, Operand.write, dataAccess, afterFetches, beforeFetch,
        resetStepFields]
  · rw [clearRep_external, clearRep_external, repMovsDirStep_external]
    exact memStore_grows _ _ _

end Facts

section Steps

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {pre : X86.State σ → Prop} {code : CodeMap} {n : Nat} {p : BitVec 64} {len : Nat}

/--
A step of `movs` of `n` bits at `p` (`len` bytes) with its effect, on any machine with a data
model: if from every ready state with the code and `pre` (which gives `DataMovsPre`) one `step`
runs `movsSpec n` with `Next_IP` = `p + len`, the step reaches a ready state with the effect
`movsEffect n p len`: the bytes at the old RDI read back those at the old RSI, RSI and RDI
advanced, and every other register and storage cell unchanged.
-/
theorem StepEffect.of_movs (hn : n % 8 = 0) (h128 : n ≤ 128)
    (hpre : ∀ s, pre s → DataMovsPre p (n / 8) s)
    (hstep : ∀ s, ReadyToStep s → CodeIn code s → pre s →
      X86.Machine.step s translation events = some (.next (afterStep s len fun t =>
        movsSpec n { t with Next_IP := BitVec.add p (BitVec.ofNat 64 len) }))) :
    StepEffect pre code (movsEffect n p len) := by
  intro s h hcode hs
  have hp := hpre s hs
  have hfixed : fixedPart (afterStep s len fun t =>
      movsSpec n { t with Next_IP := BitVec.add p (BitVec.ofNat 64 len) }) = fixedPart s := by
    simp only [fixedPart, afterStep, finishStep, movsSpec, movsStrideSpec, Operand.write, dataAccess, afterFetches,
      beforeFetch, resetStepFields]
  refine ⟨_, hstep s h hcode hs, h.of_fixedPart_model hfixed
    (DataModel.modelReady_memStore (rdi.read s) ((Operand.mem (rsi.read s) : Operand n).read s)
      h.model hp.write.low hp.write.safe hfixed rfl), ?_, ⟨?_, ?_, ?_⟩, trivial, ?_⟩
  · simp [afterStep, finishStep, movsSpec, movsStrideSpec, Operand.write, dataAccess, afterFetches,
      beforeFetch, resetStepFields, h.ready.repeatClear, h.ready.msr, movsEffect]
  · simp [Operand.read, movsStep_gpr, gprIndex, Vector.getElem_set]
    rfl
  · simp [Operand.read, movsStep_gpr, gprIndex, Vector.getElem_set]
    rfl
  · show Operand.read _ _ = _
    simp only [Operand.read, movsStep_external]
    exact memLoad_memStore_of_accessible _ _ hn h128 _ hp.write.mem hp.write.low
  · rw [movsEffect_components]
    exact AgreesExcept.movsStep s len n _

omit [DataModel σ] in
/-- A step of `movs` writes memory exactly as `movsEffect` says: the memory after it is the start
state's with the `n` bits at RSI stored at RDI. -/
theorem StepExact.of_movs
    (hstep : ∀ s, ReadyToStep s → CodeIn code s → pre s →
      X86.Machine.step s translation events = some (.next (afterStep s len fun t =>
        movsSpec n { t with Next_IP := BitVec.add p (BitVec.ofNat 64 len) }))) :
    StepExact pre code (movsEffect n p len) :=
  StepExact.of_step fun s h hcode hs => ⟨_, hstep s h hcode hs, by
    simp only [movsEffect, applyWrites, List.foldl, Write.apply, Operand.write]
    rfl⟩

theorem StepEffectRep.of_repMovsStride
    (displacement : X86.State σ→BitVec 64) (hn : n % 8 = 0) (h128 : n ≤ 128)
    (hpre : ∀ s, pre s → s.RIP=p ∧ DataWritable s (rdi.read s) (n / 8))
    (hstep : ∀ s, ReadyMidRep s → CodeIn code s → pre s →
      X86.Machine.step s translation events = some (.next (afterStep s len fun t =>
        repCount (movsStrideSpec n (displacement s) { t with Next_IP := BitVec.add p (BitVec.ofNat 64 len) })))) :
    StepEffectRep pre code (fun s => repMovsStrideEffect n p len (displacement s) s) repIterFlag := by
  intro s h hcode hs
  have hp := hpre s hs
  have hfixed : fixedPart (clearRep (afterStep s len fun t =>
      repCount (movsStrideSpec n (displacement s) { t with Next_IP := BitVec.add p (BitVec.ofNat 64 len) }))) =
      fixedPart (clearRep s) := by
    simp only [fixedPart, clearRep, repCount, afterStep, finishStep, movsStrideSpec, Operand.write,
      dataAccess, afterFetches, beforeFetch, resetStepFields]
  refine ⟨_, hstep s h hcode hs, ReadyToStep.of_fixedPart_model (s := clearRep s) h hfixed
    (DataModel.modelReady_memStore (rdi.read s) ((Operand.mem (rsi.read s) : Operand n).read s)
      (ReadyToStep.model h) hp.2.low hp.2.safe hfixed rfl),
    repMovsStride_repeat s len n _ _, ?_, ⟨?_, ?_, ?_, ?_⟩, trivial, ?_⟩
  · rw [clearRep_RIP, repMovsStride_rip s len n _ _ h.msr, hp.1]
    rfl
  · rw [Operand.read_clearRep]
    simp [Operand.read, repMovsStride_gpr, gprIndex, Vector.getElem_set]
    rfl
  · rw [Operand.read_clearRep]
    simp [Operand.read, repMovsStride_gpr, gprIndex, Vector.getElem_set]
    rfl
  · rw [Operand.read_clearRep]
    simp [Operand.read, repMovsStride_gpr, gprIndex]
  · show Operand.read _ _ = _
    rw [Operand.read_clearRep]
    simp only [Operand.read, repMovsStride_external]
    exact memLoad_memStore_of_accessible _ _ hn h128 _ hp.2.mem hp.2.low
  · rw [repMovsStrideEffect_components]
    exact AgreesExcept.repMovsStride s len n _ _

/--
One iteration of `rep movs` of `n` bits at `p` (`len` bytes) with its effect, on any machine
with a data model: if from every state ready mid-REP with the code and `pre` (which gives
`DataRepMovsPre`: RCX ≠ 0 among it) one `step` runs one iteration (`repCount (movsSpec n …)`)
with `Next_IP` = `p + len`, the step reaches a state ready mid-REP with the repeat flag
`repIterFlag` (RCX still non-zero) and the effect `repMovsIterEffect n p len` up to the flag.
-/
theorem StepEffectRep.of_repMovs (hn : n % 8 = 0) (h128 : n ≤ 128)
    (hpre : ∀ s, pre s → DataRepMovsPre p (n / 8) s)
    (hstep : ∀ s, ReadyMidRep s → CodeIn code s → pre s →
      X86.Machine.step s translation events = some (.next (afterStep s len fun t =>
        repCount (movsSpec n { t with Next_IP := BitVec.add p (BitVec.ofNat 64 len) })))) :
    StepEffectRep pre code (repMovsIterEffect n p len) repIterFlag :=
  StepEffectRep.of_repMovsStride (fun _=>BitVec.ofNat 64 (n / 8)) hn h128
    (fun s hs=>⟨(hpre s hs).rip,(hpre s hs).write⟩) hstep

omit [DataModel σ] in
/-- One iteration of `rep movs` writes memory exactly as `repMovsIterEffect` says: the memory
after it is the start state's with the `n` bits at RSI stored at RDI. -/
theorem StepExactRep.of_repMovsStride (displacement : X86.State σ→BitVec 64)
    (hstep : ∀ s, ReadyMidRep s → CodeIn code s → pre s →
      X86.Machine.step s translation events = some (.next (afterStep s len fun t =>
        repCount (movsStrideSpec n (displacement s) { t with Next_IP := BitVec.add p (BitVec.ofNat 64 len) })))) :
    StepExactRep pre code (fun s=>repMovsStrideEffect n p len (displacement s) s) := by
  intro s h hcode hs s' hs'
  rw [hstep s h hcode hs] at hs'
  cases hs'
  simp only [repMovsStrideEffect, applyWrites, List.foldl, Write.apply, Operand.write]
  rfl

omit [DataModel σ] in
/-- One iteration of `rep movs` writes memory exactly as `repMovsIterEffect` says: the memory
after it is the start state's with the `n` bits at RSI stored at RDI. -/
theorem StepExactRep.of_repMovs
    (hstep : ∀ s, ReadyMidRep s → CodeIn code s → pre s →
      X86.Machine.step s translation events = some (.next (afterStep s len fun t =>
        repCount (movsSpec n { t with Next_IP := BitVec.add p (BitVec.ofNat 64 len) })))) :
    StepExactRep pre code (repMovsIterEffect n p len) :=
  StepExactRep.of_repMovsStride (fun _=>BitVec.ofNat 64 (n / 8)) hstep

/-- Direction-general one-iteration effect of `rep movs` of `n` bits at `p` (`len` bytes) on any
machine with a data model (`DF = 0` or `DF = 1`). -/
theorem StepEffectRep.of_repMovsDir (hn : n % 8 = 0) (h128 : n ≤ 128)
    (hpre : ∀ s, pre s → DataRepMovsDirPre p (n / 8) s)
    (hstep : ∀ s, ReadyMidRep s → CodeIn code s → pre s →
      X86.Machine.step s translation events = some (.next (afterStep s len fun t =>
        repCount (movsDirSpec n { t with Next_IP := BitVec.add p (BitVec.ofNat 64 len) })))) :
    StepEffectRep pre code (repMovsDirIterEffect n p len) repIterFlag := by
  intro s h hcode hs
  have hp := hpre s hs
  have hfixed : fixedPart (clearRep (afterStep s len fun t =>
      repCount (movsDirSpec n { t with Next_IP := BitVec.add p (BitVec.ofNat 64 len) }))) =
      fixedPart (clearRep s) := by
    simp only [fixedPart, clearRep, repCount, afterStep, finishStep, movsDirSpec]
    split <;>
      simp only [movsSpec, movsStrideSpec, movsDownSpec, Operand.write, dataAccess, afterFetches, beforeFetch,
        resetStepFields]
  refine ⟨_, hstep s h hcode hs, ReadyToStep.of_fixedPart_model (s := clearRep s) h hfixed
    (DataModel.modelReady_memStore (rdi.read s) ((Operand.mem (rsi.read s) : Operand n).read s)
      (ReadyToStep.model h) hp.write.low hp.write.safe hfixed
      (repMovsDirStep_external s len n _)),
    repMovsDirStep_repeat s len n _, ?_, ⟨?_, ?_, ?_, ?_⟩, trivial, ?_⟩
  · rw [clearRep_RIP, repMovsDirStep_rip s len n _ h.msr, hp.rip]
    rfl
  · rw [Operand.read_clearRep]
    by_cases hdf : dfBit s.RFLAGS = 0 <;>
      · simp [Operand.read, repMovsDirStep_gpr, gprIndex, Vector.getElem_set, hdf]
        rfl
  · rw [Operand.read_clearRep]
    by_cases hdf : dfBit s.RFLAGS = 0 <;>
      · simp [Operand.read, repMovsDirStep_gpr, gprIndex, Vector.getElem_set, hdf]
        rfl
  · rw [Operand.read_clearRep]
    simp [Operand.read, repMovsDirStep_gpr, gprIndex]
  · show Operand.read _ _ = _
    rw [Operand.read_clearRep]
    simp only [Operand.read, repMovsDirStep_external]
    exact memLoad_memStore_of_accessible _ _ hn h128 _ hp.write.mem hp.write.low
  · rw [repMovsDirIterEffect_components]
    exact AgreesExcept.repMovsDirStep s len n _

omit [DataModel σ] in
/-- One direction-general iteration of `rep movs` writes memory exactly as `repMovsDirIterEffect`
says. -/
theorem StepExactRep.of_repMovsDir
    (hstep : ∀ s, ReadyMidRep s → CodeIn code s → pre s →
      X86.Machine.step s translation events = some (.next (afterStep s len fun t =>
        repCount (movsDirSpec n { t with Next_IP := BitVec.add p (BitVec.ofNat 64 len) })))) :
    StepExactRep pre code (repMovsDirIterEffect n p len) := by
  intro s h hcode hs s' hs'
  rw [hstep s h hcode hs] at hs'
  cases hs'
  rw [repMovsDirStep_external]
  simp only [repMovsDirIterEffect, applyWrites, List.foldl, Write.apply, Operand.write]

end Steps

attribute [x86_compose] movsEffect repMovsIterEffect repMovsDirIterEffect

/-- `movsEffect` reads only the observable state, at a width of whole bytes. -/
theorem movsEffect_local_of {τ : Type} [PhysicalMemory τ] {n : Nat} (hn : n % 8 = 0)
    {p : BitVec 64} {len : Nat} : Effect.Local (σ := τ) (movsEffect n p len) := by
  effect_local [movsEffect, hn]

/-- `repMovsIterEffect` reads only the observable state, at a width of whole bytes. -/
theorem repMovsIterEffect_local_of {τ : Type} [PhysicalMemory τ] {n : Nat} (hn : n % 8 = 0)
    {p : BitVec 64} {len : Nat} : Effect.Local (σ := τ) (repMovsIterEffect n p len) := by
  effect_local [repMovsIterEffect, repMovsStrideEffect, hn]

@[x86_local] theorem movsEffect_local8 {τ : Type} [PhysicalMemory τ] {p : BitVec 64} {len : Nat} :
    Effect.Local (σ := τ) (movsEffect 8 p len) :=
  movsEffect_local_of (by decide)

@[x86_local] theorem movsEffect_local16 {τ : Type} [PhysicalMemory τ] {p : BitVec 64} {len : Nat} :
    Effect.Local (σ := τ) (movsEffect 16 p len) :=
  movsEffect_local_of (by decide)

@[x86_local] theorem movsEffect_local32 {τ : Type} [PhysicalMemory τ] {p : BitVec 64} {len : Nat} :
    Effect.Local (σ := τ) (movsEffect 32 p len) :=
  movsEffect_local_of (by decide)

@[x86_local] theorem movsEffect_local64 {τ : Type} [PhysicalMemory τ] {p : BitVec 64} {len : Nat} :
    Effect.Local (σ := τ) (movsEffect 64 p len) :=
  movsEffect_local_of (by decide)

@[x86_local] theorem repMovsIterEffect_local8 {τ : Type} [PhysicalMemory τ] {p : BitVec 64}
    {len : Nat} : Effect.Local (σ := τ) (repMovsIterEffect 8 p len) :=
  repMovsIterEffect_local_of (by decide)

@[x86_local] theorem repMovsIterEffect_local16 {τ : Type} [PhysicalMemory τ] {p : BitVec 64}
    {len : Nat} : Effect.Local (σ := τ) (repMovsIterEffect 16 p len) :=
  repMovsIterEffect_local_of (by decide)

@[x86_local] theorem repMovsIterEffect_local32 {τ : Type} [PhysicalMemory τ] {p : BitVec 64}
    {len : Nat} : Effect.Local (σ := τ) (repMovsIterEffect 32 p len) :=
  repMovsIterEffect_local_of (by decide)

@[x86_local] theorem repMovsIterEffect_local64 {τ : Type} [PhysicalMemory τ] {p : BitVec 64}
    {len : Nat} : Effect.Local (σ := τ) (repMovsIterEffect 64 p len) :=
  repMovsIterEffect_local_of (by decide)

/-- `repMovsDirIterEffect` reads only the observable state (including DF), at a width of whole
bytes. -/
theorem repMovsDirIterEffect_local_of {τ : Type} [PhysicalMemory τ] {n : Nat} (hn : n % 8 = 0)
    {p : BitVec 64} {len : Nat} : Effect.Local (σ := τ) (repMovsDirIterEffect n p len) := by
  effect_local [repMovsDirIterEffect, hn]

@[x86_local] theorem repMovsDirIterEffect_local8 {τ : Type} [PhysicalMemory τ] {p : BitVec 64}
    {len : Nat} : Effect.Local (σ := τ) (repMovsDirIterEffect 8 p len) :=
  repMovsDirIterEffect_local_of (by decide)

@[x86_local] theorem repMovsDirIterEffect_local16 {τ : Type} [PhysicalMemory τ] {p : BitVec 64}
    {len : Nat} : Effect.Local (σ := τ) (repMovsDirIterEffect 16 p len) :=
  repMovsDirIterEffect_local_of (by decide)

@[x86_local] theorem repMovsDirIterEffect_local32 {τ : Type} [PhysicalMemory τ] {p : BitVec 64}
    {len : Nat} : Effect.Local (σ := τ) (repMovsDirIterEffect 32 p len) :=
  repMovsDirIterEffect_local_of (by decide)

@[x86_local] theorem repMovsDirIterEffect_local64 {τ : Type} [PhysicalMemory τ] {p : BitVec 64}
    {len : Nat} : Effect.Local (σ := τ) (repMovsDirIterEffect 64 p len) :=
  repMovsDirIterEffect_local_of (by decide)

end X86Proofs
