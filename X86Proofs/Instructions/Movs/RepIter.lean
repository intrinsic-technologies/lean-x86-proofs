import X86Proofs.Instructions.Movs.RepStep
import X86Proofs.Instructions.Movs.Effect

/-!
# One iteration of `rep movsq`, on any machine

On a machine whose `REP` string instructions step one iteration at a time
(`Prelude.UnitStringStride`, as on LinuxUser), one `step` of `rep movsq` (`F3 REX.W A5`) is one
iteration, and the states between iterations are ready mid-REP (`ReadyMidRep`), so each is a
step of its own (`StepEffectRep`):

- `rep_movsq_iter_effect_step_data`, `rep_movsq_iter_effect_exact_data`: with RCX ≠ 0
  (`DataRepMovsPre p 8`), the effect `repMovsIterEffect 64 p 3`: the quadword at RSI copied to
  RDI, RSI and RDI advanced by 8, RCX decremented, RIP past the instruction if RCX reaches 0 and
  on it otherwise; the repeat flag is left `repIterFlag` (RCX still non-zero).
- `rep_movsq_zero_effect_step_data`, `rep_movsq_zero_effect_exact_data`: with RCX = 0
  (`RepZeroPre p`), the effect `repZeroEffect p 3`: RIP past the instruction, nothing else.

The state an iteration leaves is ready mid-REP, so the next iteration's theorem applies to it; when
the repeat flag is clear (RCX reached 0) it is ready to step (`ReadyMidRep.ready`), and from a
state ready to step an iteration that clears the flag is a `StepEffect` step
(`StepEffectRep.stepEffect`).
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ] [inst : Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [StringModel σ]

/-- One iteration of `rep movsq` at `p` with RCX ≠ 0, on any machine with a data and a string model
whose stride binding answers 1: from a state ready mid-REP with the instruction in memory and
`DataRepMovsPre p 8`, one `step` reaches a state ready mid-REP with the repeat flag `repIterFlag`
and the effect `repMovsIterEffect 64 p 3`. -/
theorem rep_movsq_iter_effect_step_data [DataModel σ] (hstride : Prelude.UnitStringStride inst)
    (p : BitVec 64) (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) :
    StepEffectRep (σ := σ) (DataRepMovsPre p 8) (codeRange p [0xF3, rex, 0xA5])
      (repMovsIterEffect 64 p 3) repIterFlag :=
  StepEffectRep.of_repMovs (n := 64) (by decide) (by decide) (fun _ h => h)
    fun s h hcode hpre => by
      have hp := hpre.rip
      subst hp
      exact rep_movsq_step_data hstride s h rex hrex hpre.df hcode.bytesAt
        (by simpa using hcode.below (by simp) (by simp)) hpre.rcx hpre.read hpre.write

/-- One iteration of `rep movsq` with RCX ≠ 0 writes memory exactly as `repMovsIterEffect` says:
the memory after it is the start state's with the quadword at RSI stored at RDI. -/
theorem rep_movsq_iter_effect_exact_data [DataModel σ] (hstride : Prelude.UnitStringStride inst)
    (p : BitVec 64) (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) :
    StepExactRep (σ := σ) (DataRepMovsPre p 8) (codeRange p [0xF3, rex, 0xA5])
      (repMovsIterEffect 64 p 3) :=
  StepExactRep.of_repMovs fun s h hcode hpre => by
    have hp := hpre.rip
    subst hp
    exact rep_movsq_step_data hstride s h rex hrex hpre.df hcode.bytesAt
      (by simpa using hcode.below (by simp) (by simp)) hpre.rcx hpre.read hpre.write

/-- The step of `rep movsq` at `p` with RCX = 0, on any machine with a string model: from a state
ready mid-REP, it moves RIP past the instruction and changes nothing else (`repZeroEffect p 3`),
and clears the repeat flag. -/
theorem rep_movsq_zero_effect_step_data (p : BitVec 64) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) :
    StepEffectRep (σ := σ) (RepZeroPre p) (codeRange p [0xF3, rex, 0xA5]) (repZeroEffect p 3)
      (fun _ => false) :=
  StepEffectRep.of_repZero fun s h hcode hpre => by
    have hp := hpre.rip
    subst hp
    exact rep_movsq_step_zero_data s h rex hrex hcode.bytesAt
      (by simpa using hcode.below (by simp) (by simp)) hpre.rcxZero

/-- The step of `rep movsq` with RCX = 0 keeps memory. -/
theorem rep_movsq_zero_effect_exact_data (p : BitVec 64) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) :
    StepExactRep (σ := σ) (RepZeroPre p) (codeRange p [0xF3, rex, 0xA5]) (repZeroEffect p 3) :=
  StepExactRep.of_repZero fun s h hcode hpre => by
    have hp := hpre.rip
    subst hp
    exact rep_movsq_step_zero_data s h rex hrex hcode.bytesAt
      (by simpa using hcode.below (by simp) (by simp)) hpre.rcxZero

structure RepMovsStridePre [DataModel σ] (width : Nat) (p : BitVec 64) (s : X86.State σ) : Prop where
  rip : s.RIP = p
  count : rcx.read s ≠ 0
  source : DataReadable s (rsi.read s) width
  target : DataWritable s (rdi.read s) width

abbrev RepMovsqStridePre [DataModel σ] (p : BitVec 64) (s : X86.State σ) :=
  RepMovsStridePre 8 p s

private theorem rep_movsq_stride_iter_step [DataModel σ] (stride : Prelude.UnitStringStride inst)
    (p : BitVec 64) (rex : UInt8) (wide : RexWPrefix rex.toBitVec)
    (s : X86.State σ) (ready : ReadyMidRep s) (code : CodeIn (codeRange p [0xF3,rex,0xA5]) s)
    (pre : RepMovsqStridePre p s) :
    X86.Machine.step s translation events = some (.next (afterStep s 3 fun t =>
      repCount (movsStrideSpec 64 (movsDelta 64 (dfBit s.RFLAGS)) { t with Next_IP := BitVec.add p 3 }))) := by
  have ip := pre.rip
  subst p
  exact rep_movsq_stride_step_data stride s ready rex wide code.bytesAt
    (by simpa using code.below (by simp) (by simp)) pre.count pre.source pre.target

theorem rep_movsq_stride_iter_effect_step_data [DataModel σ] (stride : Prelude.UnitStringStride inst)
    (p : BitVec 64) (rex : UInt8) (wide : RexWPrefix rex.toBitVec) :
    StepEffectRep (σ:=σ) (RepMovsqStridePre p) (codeRange p [0xF3,rex,0xA5])
      (fun s=>repMovsStrideEffect 64 p 3 (movsDelta 64 (dfBit s.RFLAGS)) s) repIterFlag :=
  StepEffectRep.of_repMovsStride _ (by decide) (by decide) (fun _ pre=>⟨pre.rip,pre.target⟩)
    (rep_movsq_stride_iter_step stride p rex wide)

theorem rep_movsq_stride_iter_effect_exact_data [DataModel σ] (stride : Prelude.UnitStringStride inst)
    (p : BitVec 64) (rex : UInt8) (wide : RexWPrefix rex.toBitVec) :
    StepExactRep (σ:=σ) (RepMovsqStridePre p) (codeRange p [0xF3,rex,0xA5])
      (fun s=>repMovsStrideEffect 64 p 3 (movsDelta 64 (dfBit s.RFLAGS)) s) :=
  StepExactRep.of_repMovsStride _ (rep_movsq_stride_iter_step stride p rex wide)

end X86Proofs
