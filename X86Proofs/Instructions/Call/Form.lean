import X86Proofs.Program.ReadWrite.Stack
import X86Proofs.Instructions.Branch.Form

/-!
# Layer 2: CALL and RET forms

lean-x86's near call (`Operations.CALL_NEAR`) computes the target, asks whether the CET shadow
stack is on (`isShadowStackEnabled_run`: no), checks the target (`Check_New_RIP`:
`checkNewRIP_run`, below 4 GiB), pushes `Next_IP` (`Push_Stack`: `pushStack_run`), sets RSP,
branches (RIP := target, `Branch_Taken`) and asks whether CET end-branch tracking is on
(`isEndBranchEnabledAndNotSuppressed_run`: no). The near return (`Operations.RET_NEAR`) pops 8 bytes
(`popStack_run`), skips the shadow stack, checks and branches to them, and sets RSP to the popped
RSP + 0 (the `imm16` of `C2`, here 0).

Results:
- `callState t ret target`: `pushState t ret` (the 8 bytes at RSP - 8 := `ret`, RSP := RSP - 8)
  with RIP := `target` and `Branch_Taken`.
- `retState t`: the pop's bookkeeping (`dataAccess t "load"`), RIP := `stackTop t` (the 8 bytes
  at RSP), `Branch_Taken`, RSP := RSP + 8.

Operation lemmas: `call_operation_rel` (relative, `E8`), `call_operation_abs` (absolute, indirect:
`FF /2`), `ret_operation`, and `ret_imm_operation` (`C2 iw`: RSP := RSP + 8 + `imm`, the state
`retImmState`; for the generated `Instructions/Ret`). Form lemmas: `call_rel32_form` (`E8 rel32`),
`call_r_form` (`FF /2` register), `call_m_seg_form` (`FF /2` memory; the address
computation as a hypothesis, any segment, the pointer read at its linear address, as for
`mov_r_m_form`) and `call_m_form` (its flat-segment case), `ret_form` (`C3`).

These are stepped by hand (`spec_bind_with` with explicit lemmas and `get_run`): `spec_run`'s
`rfl` steps over `get` and over `CheckedSlice.read`/`Sign_Extend` leave the kernel to rediscover
states and values (`extractLsb' 0 64 x` for `x`), and it times out.

On any machine with a data and a stack model (`StackModel`: SS a stack segment, a push's
translation, CET off): `call_operation_rel_data`, `call_operation_abs_data`, `ret_operation_data`,
`ret_imm_operation_data` (the bare machine's `call_operation_rel`, … are their instances), and the
form lemmas `call_rel32_form`, `call_r_form`, `call_m_seg_form`, `call_m_form`, `ret_form`. The
states `callState`, `stackTop`, `retState`, `retImmState` are defined for any memory.

**A call whose push faults**, for following a stack growth (`LinuxUserProofs/Step/Growth/`): the
near call raises what its push of the return address raises (`call_operation_rel_error`,
`call_operation_abs_error`), and so do the forms (`call_rel32_form_error`, `call_r_form_error`,
`call_m_seg_form_error`).
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

/-- The state after a near call from `t` that pushes `ret` and branches to `target`. -/
def callState {σ : Type} [PhysicalMemory σ] (t : X86.State σ) (ret target : BitVec 64) :
    X86.State σ :=
  { pushState t ret with RIP := target, Branch_Taken := true }

/-- A state ready for data accesses has what a taken branch's checks need. -/
theorem DataReady.branchReady [Bindings] {t : RamState} (h : DataReady t) : BranchReady t :=
  ⟨h.cs, h.efer.lma, h.cpl, h.cr0, h.cr4, h.efer.lme, h.lam⟩

/-- `Branch_Near`: RIP := `target` and `Branch_Taken`. -/
theorem branchNear_run {σ : Type} (t : X86.State σ) (target : BitVec 64) :
    (Branch_Near target).run t = (.ok (), { t with RIP := target, Branch_Taken := true }) := rfl

section Model

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

/-- `Operations.CALL_NEAR 64` relative (`E8`), from `t` with `Next_IP` set, on any machine with a
data and a stack model: push `Next_IP`, branch to `Next_IP + off`. Needs SS a stack segment, the
target below the model's limit and the 8 bytes at RSP - 8 writable in place. -/
theorem call_operation_rel_data [Bindings] [MemoryModel σ] [DataModel σ] [StackModel σ]
    (t : X86.State σ) (ctx : Instruction_Context) (off : BitVec 64)
    (h : DataModel.DataReady t) (hss : t.SS.is_stack = some true) (hmode : In64BitMode t)
    (htarget : (BitVec.add t.Next_IP off).toNat < memoryLimit σ)
    (hw : DataWritable t (pushAddr t) 8) :
    (X86.Instructions.Operations.CALL_NEAR 64 ctx off true false false).run t =
      (.ok (), callState t t.Next_IP (BitVec.add t.Next_IP off)) := by
  have hcpl := DataModel.dataReady_cpl h
  have hcet := StackModel.dataReady_cet h
  have hend := isEndBranchEnabledAndNotSuppressed_run_of_cet
    ({ (Operand.reg 4 : Operand 64).write ((Operand.mem (stackPtr t - 8) : Operand 64).write
      (stackAccess t) t.Next_IP)
      (stackPtr t - 8) with RIP := BitVec.add t.Next_IP off, Branch_Taken := true } : X86.State σ)
    (by dsimp only [Operand.write, stackAccess]; exact hcpl)
    (by dsimp only [Operand.write, stackAccess]; exact hcet)
  unfold X86.Instructions.Operations.CALL_NEAR
  simp only [bitSlice_get_bits_self]
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (signExtend64_run off t)
  spec_bind_with (relativeBranchWrap_run t _ _ hmode)
  repeat spec_bind_rfl
  spec_bind_with (isShadowStackEnabled_run_of_cet t hcpl hcet)
  spec_bind_rfl
  simp only [HAnd.hAnd, AndOp.and, strictAnd, Bool.false_and, Bool.not_false, ↓reduceIte]
  spec_bind_with (get_run t)
  spec_bind_with (checkNewRIP_run_data t _ h htarget)
  spec_bind_with (get_run t)
  spec_bind_with (rsp_run t)
  spec_bind_with (get_run t)
  spec_bind_with (get_run t)
  spec_bind_with (pushStack_run_data t h hss (stackPtr t) t.Next_IP hw)
  simp only [Bool.false_eq_true, ↓reduceIte]
  spec_bind_with (rspWrite_run _ _)
  spec_bind_with (branchNear_run _ _)
  spec_bind_with (get_run _)
  spec_bind_with hend
  rfl

/-- `Operations.CALL_NEAR 64` absolute and indirect (`FF /2`), from `t` with `Next_IP` set, on any
machine with a data and a stack model: push `Next_IP`, branch to `target`. -/
theorem call_operation_abs_data [Bindings] [MemoryModel σ] [DataModel σ] [StackModel σ]
    (t : X86.State σ) (ctx : Instruction_Context) (target : BitVec 64) (noTrack : Bool)
    (h : DataModel.DataReady t) (hss : t.SS.is_stack = some true)
    (htarget : target.toNat < memoryLimit σ) (hw : DataWritable t (pushAddr t) 8) :
    (X86.Instructions.Operations.CALL_NEAR 64 ctx target false true noTrack).run t =
      (.ok (), callState t t.Next_IP target) := by
  have hcpl := DataModel.dataReady_cpl h
  have hcet := StackModel.dataReady_cet h
  have hend := isEndBranchEnabledAndNotSuppressed_run_of_cet
    ({ (Operand.reg 4 : Operand 64).write ((Operand.mem (stackPtr t - 8) : Operand 64).write
      (stackAccess t) t.Next_IP)
      (stackPtr t - 8) with RIP := target, Branch_Taken := true } : X86.State σ)
    (by dsimp only [Operand.write, stackAccess]; exact hcpl)
    (by dsimp only [Operand.write, stackAccess]; exact hcet)
  unfold X86.Instructions.Operations.CALL_NEAR
  simp only [bitSlice_get_bits_self]
  spec_bind_rfl
  simp only [Bool.false_eq_true, ↓reduceIte]
  spec_bind_with (zeroExtend_full_run t target)
  spec_bind_with (get_run t)
  spec_bind_with (isShadowStackEnabled_run_of_cet t hcpl hcet)
  spec_bind_rfl
  simp only [HAnd.hAnd, AndOp.and, strictAnd, Bool.false_and, Bool.not_false, ↓reduceIte]
  spec_bind_with (get_run t)
  spec_bind_with (checkNewRIP_run_data t _ h htarget)
  spec_bind_with (get_run t)
  spec_bind_with (rsp_run t)
  spec_bind_with (get_run t)
  spec_bind_with (get_run t)
  spec_bind_with (pushStack_run_data t h hss (stackPtr t) t.Next_IP hw)
  simp only [Bool.false_eq_true, ↓reduceIte]
  spec_bind_with (rspWrite_run _ _)
  spec_bind_with (branchNear_run _ _)
  spec_bind_with (get_run _)
  spec_bind_with hend
  simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- `Operations.CALL_NEAR 64` relative (`E8`), from `t` with `Next_IP` set, raises what its push of
`Next_IP` raises (`call_operation_rel_data`'s checks before the push pass). -/
theorem call_operation_rel_error [Bindings] [MemoryModel σ] [DataModel σ] [StackModel σ]
    (t : X86.State σ) (ctx : Instruction_Context) (off : BitVec 64)
    (h : DataModel.DataReady t) (hmode : In64BitMode t)
    (htarget : (BitVec.add t.Next_IP off).toNat < memoryLimit σ)
    (e : X86.Runtime.Error X86.Exception) (u : X86.State σ)
    (hpush : (Push_Stack t.SS (stackPtr t) t.CS 64 64 t.Next_IP).run t = (.error e, u)) :
    (X86.Instructions.Operations.CALL_NEAR 64 ctx off true false false).run t =
      (.error e, u) := by
  have hcpl := DataModel.dataReady_cpl h
  have hcet := StackModel.dataReady_cet h
  unfold X86.Instructions.Operations.CALL_NEAR
  simp only [bitSlice_get_bits_self]
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (signExtend64_run off t)
  spec_bind_with (relativeBranchWrap_run t _ _ hmode)
  repeat spec_bind_rfl
  spec_bind_with (isShadowStackEnabled_run_of_cet t hcpl hcet)
  spec_bind_rfl
  simp only [HAnd.hAnd, AndOp.and, strictAnd, Bool.false_and, Bool.not_false, ↓reduceIte]
  spec_bind_with (get_run t)
  spec_bind_with (checkNewRIP_run_data t _ h htarget)
  spec_bind_with (get_run t)
  spec_bind_with (rsp_run t)
  spec_bind_with (get_run t)
  spec_bind_with (get_run t)
  exact specM_bind_run_error _ _ hpush

/-- `Operations.CALL_NEAR 64` absolute and indirect (`FF /2`), from `t` with `Next_IP` set, raises
what its push of `Next_IP` raises (`call_operation_abs_data`'s checks before the push pass). -/
theorem call_operation_abs_error [Bindings] [MemoryModel σ] [DataModel σ] [StackModel σ]
    (t : X86.State σ) (ctx : Instruction_Context) (target : BitVec 64) (noTrack : Bool)
    (h : DataModel.DataReady t)
    (htarget : target.toNat < memoryLimit σ) (e : X86.Runtime.Error X86.Exception) (u : X86.State σ)
    (hpush : (Push_Stack t.SS (stackPtr t) t.CS 64 64 t.Next_IP).run t = (.error e, u)) :
    (X86.Instructions.Operations.CALL_NEAR 64 ctx target false true noTrack).run t =
      (.error e, u) := by
  have hcpl := DataModel.dataReady_cpl h
  have hcet := StackModel.dataReady_cet h
  unfold X86.Instructions.Operations.CALL_NEAR
  simp only [bitSlice_get_bits_self]
  spec_bind_rfl
  simp only [Bool.false_eq_true, ↓reduceIte]
  spec_bind_with (zeroExtend_full_run t target)
  spec_bind_with (get_run t)
  spec_bind_with (isShadowStackEnabled_run_of_cet t hcpl hcet)
  spec_bind_rfl
  simp only [HAnd.hAnd, AndOp.and, strictAnd, Bool.false_and, Bool.not_false, ↓reduceIte]
  spec_bind_with (get_run t)
  spec_bind_with (checkNewRIP_run_data t _ h htarget)
  spec_bind_with (get_run t)
  spec_bind_with (rsp_run t)
  spec_bind_with (get_run t)
  spec_bind_with (get_run t)
  exact specM_bind_run_error _ _ hpush

end Model

/-- `Operations.CALL_NEAR 64` relative (`E8`), from `t` with `Next_IP` set: push `Next_IP`, branch
to `Next_IP + off`. Needs the target below 4 GiB and the 8 bytes at RSP - 8 writable in place
(`call_operation_rel_data` on the bare machine). -/
theorem call_operation_rel [Bindings] (t : RamState) (ctx : Instruction_Context) (off : BitVec 64)
    (h : DataReady t) (hss : t.SS = userStackSegment) (hmode : In64BitMode t)
    (htarget : (BitVec.add t.Next_IP off).toNat < 2^32) (hw : MemWritable t (pushAddr t) 8) :
    (X86.Instructions.Operations.CALL_NEAR 64 ctx off true false false).run t =
      (.ok (), callState t t.Next_IP (BitVec.add t.Next_IP off)) :=
  call_operation_rel_data t ctx off h (by rw [hss]; rfl) hmode htarget hw.writable

/-- `Operations.CALL_NEAR 64` absolute and indirect (`FF /2`), from `t` with `Next_IP` set: push
`Next_IP`, branch to `target` (`call_operation_abs_data` on the bare machine). -/
theorem call_operation_abs [Bindings] (t : RamState) (ctx : Instruction_Context)
    (target : BitVec 64) (noTrack : Bool)
    (h : DataReady t) (hss : t.SS = userStackSegment)
    (htarget : target.toNat < 2^32) (hw : MemWritable t (pushAddr t) 8) :
    (X86.Instructions.Operations.CALL_NEAR 64 ctx target false true noTrack).run t =
      (.ok (), callState t t.Next_IP target) :=
  call_operation_abs_data t ctx target noTrack h (by rw [hss]; rfl) htarget hw.writable

/-- The 8 bytes at RSP: what a `ret` pops. -/
def stackTop {σ : Type} [PhysicalMemory σ] (t : X86.State σ) : BitVec 64 :=
  (Operand.mem (stackPtr t) : Operand 64).read t

/-- The state after a near return from `t`: RIP := `stackTop t`, RSP := RSP + 8. -/
def retState {σ : Type} [PhysicalMemory σ] (t : X86.State σ) : X86.State σ :=
  (Operand.reg 4 : Operand 64).write
    { dataAccess t "load" with RIP := stackTop t, Branch_Taken := true } (stackPtr t + 8)

theorem zeroExtend16_zero_run {σ : Type} (t : X86.State σ) :
    (Std.Bits.Zero_Extend (source_size := 16) (0 : BitVec 16) 64 :
      X86.Runtime.SpecM X86.Exception (X86.State σ) (BitVec 64)).run t = (.ok 0, t) := by
  simp [x86_runtime, pure, ExceptT.pure, ExceptT.run, ExceptT.mk, StateT.pure]

section Model

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

/-- `Operations.RET_NEAR 64 64 0` on any machine with a data and a stack model: pop the 8 bytes at
RSP into RIP, RSP := RSP + 8. Needs SS a stack segment with a flat null data segment, the 8 bytes
readable and their value below the model's limit. -/
theorem ret_operation_data [Bindings] [MemoryModel σ] [DataModel σ] [StackModel σ]
    (t : X86.State σ) (h : DataModel.DataReady t) (hss : t.SS.is_stack = some true)
    (hcode : t.SS.is_code.isSome) (hm64 : t.SS.is_64bit_mode_data_segment.isSome)
    (hr : DataReadable t (stackPtr t) 8) (htarget : (stackTop t).toNat < memoryLimit σ) :
    (X86.Instructions.Operations.RET_NEAR 64 64 0).run t = (.ok (), retState t) := by
  have hb : DataModel.DataReady (dataAccess t "load") := DataModel.dataReady_of_fixedPart h rfl rfl
  unfold X86.Instructions.Operations.RET_NEAR
  simp only [bitSlice_get_bits_self, assignSlice_bits_self]
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (get_run t)
  spec_bind_with (rsp_run t)
  spec_bind_with (popStack_run_data t h hss hcode hm64 (stackPtr t) hr)
  spec_bind_with (get_run _)
  spec_bind_with (isShadowStackEnabled_run_of_cet (dataAccess t "load")
    (DataModel.dataReady_cpl (s := t) h) (StackModel.dataReady_cet (s := t) h))
  simp only [Bool.false_eq_true, ↓reduceIte]
  spec_bind_with (get_run _)
  spec_bind_with (checkNewRIP_run_data _ _ hb htarget)
  spec_bind_with (branchNear_run _ _)
  spec_bind_with (zeroExtend16_zero_run _)
  spec_bind_with (rsp_run _)
  refine (rspWrite_run _ _).trans ?_
  have e : stackPtr t + 8 + (0 : BitVec 64) = stackPtr t + 8 := BitVec.add_zero _
  rw [e]
  rfl

end Model

/-- `Operations.RET_NEAR 64 64 0`: pop the 8 bytes at RSP into RIP, RSP := RSP + 8. Needs them
readable and their value below 4 GiB (`ret_operation_data` on the bare machine). -/
theorem ret_operation [Bindings] (t : RamState) (h : DataReady t) (hss : t.SS = userStackSegment)
    (hr : MemReadable t (stackPtr t) 8)
    (htarget : (stackTop t).toNat < 2^32) :
    (X86.Instructions.Operations.RET_NEAR 64 64 0).run t = (.ok (), retState t) :=
  ret_operation_data t h (by rw [hss]; rfl) (by rw [hss]; rfl) (by rw [hss]; rfl) hr.readable
    htarget

/-- The state after a near return with an immediate from `t` (`RET imm16`): RIP := `stackTop t`,
RSP := RSP + 8 + `imm` (zero-extended). -/
def retImmState {σ : Type} [PhysicalMemory σ] (t : X86.State σ) (imm : BitVec 16) :
    X86.State σ :=
  (Operand.reg 4 : Operand 64).write
    { dataAccess t "load" with RIP := stackTop t, Branch_Taken := true }
    (stackPtr t + 8 + imm.setWidth 64)

section Model

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

/-- `Operations.RET_NEAR 64 64 imm` (`C2 iw`) on any machine with a data and a stack model: pop the
8 bytes at RSP into RIP, then RSP := RSP + 8 + `imm`. Needs SS a stack segment with a flat null
data segment, the 8 bytes readable and their value below the model's limit. -/
theorem ret_imm_operation_data [Bindings] [MemoryModel σ] [DataModel σ] [StackModel σ]
    (t : X86.State σ) (h : DataModel.DataReady t) (hss : t.SS.is_stack = some true)
    (hcode : t.SS.is_code.isSome) (hm64 : t.SS.is_64bit_mode_data_segment.isSome)
    (hr : DataReadable t (stackPtr t) 8) (htarget : (stackTop t).toNat < memoryLimit σ)
    (imm : BitVec 16) :
    (X86.Instructions.Operations.RET_NEAR 64 64 imm).run t = (.ok (), retImmState t imm) := by
  have hb : DataModel.DataReady (dataAccess t "load") := DataModel.dataReady_of_fixedPart h rfl rfl
  have hz : ∀ u : X86.State σ, (Std.Bits.Zero_Extend (source_size := 16) imm 64 :
      X86.Runtime.SpecM X86.Exception (X86.State σ) (BitVec 64)).run u =
        (.ok (imm.setWidth 64), u) :=
    fun u => by simp [x86_runtime, pure, ExceptT.pure, ExceptT.run, ExceptT.mk, StateT.pure]
  unfold X86.Instructions.Operations.RET_NEAR
  simp only [bitSlice_get_bits_self, assignSlice_bits_self]
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (get_run t)
  spec_bind_with (rsp_run t)
  spec_bind_with (popStack_run_data t h hss hcode hm64 (stackPtr t) hr)
  spec_bind_with (get_run _)
  spec_bind_with (isShadowStackEnabled_run_of_cet (dataAccess t "load")
    (DataModel.dataReady_cpl (s := t) h) (StackModel.dataReady_cet (s := t) h))
  simp only [Bool.false_eq_true, ↓reduceIte]
  spec_bind_with (get_run _)
  spec_bind_with (checkNewRIP_run_data _ _ hb htarget)
  spec_bind_with (branchNear_run _ _)
  spec_bind_with (hz _)
  spec_bind_with (rsp_run _)
  exact (rspWrite_run _ _).trans rfl

/-- Layer 2 for `CALL_NEAR_RELBRd` (`E8 rel32`), on any machine with a data and a stack model:
`ip` is the address of the displacement. If fetching it returns `disp` and leaves `v`, the form
pushes `ip + 4` and branches to `ip + 4 + sext disp`. -/
theorem call_rel32_form [Bindings] [MemoryModel σ] [DataModel σ] [StackModel σ]
    (u v : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (disp : BitVec 32) (hlock : ctx.lock_prefix_present = false)
    (hrex2 : ctx.rex2_prefix_present = false)
    (hfetch : (Mem_Fetch ip 32).run u = (.ok disp, v)) (hmode : In64BitMode v)
    (h : DataModel.DataReady v) (hss : v.SS.is_stack = some true)
    (htarget : (BitVec.add (BitVec.add ip 4#64) (disp.signExtend 64)).toNat < memoryLimit σ)
    (hw : DataWritable v (pushAddr v) 8) :
    (X86.Instructions.CALL_NEAR_RELBRd ip ctx).run u =
      (.ok (), callState (withNextIP v (BitVec.add ip 4#64)) (BitVec.add ip 4#64)
        (BitVec.add (BitVec.add ip 4#64) (disp.signExtend 64))) := by
  unfold X86.Instructions.CALL_NEAR_RELBRd
  refine (specM_bind_run _ _ hfetch).trans ?_
  spec_bind_rfl
  simp only [hrex2, hlock, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 4)) _ (s := v)
    (value := BitVec.add ip 4#64) rfl).trans ?_
  refine (specM_bind_run _ _ (s := v) (t := withNextIP v (BitVec.add ip 4#64)) (value := ()) rfl).trans ?_
  exact call_operation_rel_data _ ctx _ (DataModel.dataReady_of_fixedPart h rfl rfl) hss
    (hmode.of_cs_lma_eq rfl rfl) htarget (hw.of_external_eq rfl)

/-- Layer 2 for `CALL_NEAR_GPRv` (`FF /2`, `mod = 3`), on any machine with a data and a stack model:
in 64-bit mode (operand size 64 whatever the prefixes) without LOCK, push `ip` and branch to
register `rm` (extended by REX.B). -/
theorem call_r_form [Bindings] [MemoryModel σ] [DataModel σ] [StackModel σ] (t : X86.State σ)
    (ip : BitVec 64)
    (ctx : Instruction_Context) (rm : BitVec 3) (hmode64 : ctx.is_mode64 = true)
    (hlock : ctx.lock_prefix_present = false) (hmode : In64BitMode t) (h : DataModel.DataReady t)
    (hss : t.SS.is_stack = some true)
    (htarget : ((Operand.reg (gprNumber ctx.rex_b4 ctx.rex_b3 rm) : Operand 64).read t).toNat <
      memoryLimit σ)
    (hw : DataWritable t (pushAddr t) 8) :
    (X86.Instructions.CALL_NEAR_GPRv ip ctx rm).run t =
      (.ok (), callState (withNextIP t ip) ip
        ((Operand.reg (gprNumber ctx.rex_b4 ctx.rex_b3 rm) : Operand 64).read t)) := by
  have hcontext : ({ ctx with is_mode64 := true, lock_prefix_present := false } :
      Instruction_Context) = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  simp only [Operand.read_reg64] at htarget ⊢
  unfold X86.Instructions.CALL_NEAR_GPRv
  spec_run [Read_GPR => readGPR64_run _ _ hmode,
    X86.Instructions.Operations.CALL_NEAR => call_operation_abs_data (withNextIP t ip) _ _ _
      (DataModel.dataReady_of_fixedPart h rfl rfl) hss htarget (hw.of_external_eq rfl)]

/-- Layer 2 for `CALL_NEAR_MEMv` (`FF /2`, `mod ≠ 3`) through any segment, on any machine with a
data and a stack model: if the address computation returns `off` in segment `seg` and leaves `t`,
RIP-relative handling gives `addr`, and `addr`'s linear address in `seg` is `lin` (`SegAccess`:
`addr` itself for a flat segment, the base plus `addr` for FS or GS), at any address size `asz`
(64, or 32 after `67`), the form reads the 8 bytes at `lin` (`dataAccess t "load"`), sets
`Next_IP := next`, pushes `next` (on SS, which takes no override) and branches to the value
read. -/
theorem call_m_seg_form [Bindings] [MemoryModel σ] [DataModel σ] [StackModel σ] {asz : Int}
    (s t : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (rm : BitVec 3)
    (hmode64 : ctx.is_mode64 = true) (haddr : ctx.address_size = asz)
    (hlock : ctx.lock_prefix_present = false) (off next addr : BitVec 64) (seg : Segment)
    (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s = (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin)
    (h : DataModel.DataReady t) (hss : t.SS.is_stack = some true) (hread : DataReadable t lin 8)
    (htarget : ((Operand.mem lin : Operand 64).read t).toNat < memoryLimit σ)
    (hw : DataWritable t (pushAddr t) 8) :
    (X86.Instructions.CALL_NEAR_MEMv ip ctx mod rm).run s =
      (.ok (), callState (withNextIP (dataAccess t "load") next) next
        ((Operand.mem lin : Operand 64).read t)) := by
  have hcontext :
      ({ ctx with is_mode64 := true, address_size := asz, lock_prefix_present := false } :
        Instruction_Context) = ctx := by
    cases ctx
    simp_all
  rw [← hcontext] at hea
  rw [← hcontext]
  have hread' := logicalMemRead_run_seg t h seg addr lin hseg 64 (by decide) .Memory_Read
    (.inl rfl) hread.low hread.mem
  have hd : DataModel.DataReady (withNextIP (dataAccess t "load") next) :=
    DataModel.dataReady_of_fixedPart h rfl rfl
  unfold X86.Instructions.CALL_NEAR_MEMv
  refine (specM_bind_run _ _ hea).trans ?_
  refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
  spec_run [Logical_Mem_Read => hread',
    X86.Instructions.Operations.CALL_NEAR => call_operation_abs_data _ _ _ _ hd hss htarget
      (hw.of_external_eq rfl)]

/-- Layer 2 for `CALL_NEAR_MEMv` (`FF /2`, `mod ≠ 3`), on any machine with a data and a stack
model: if the address computation returns `off` in a flat data segment and leaves `t`, and
RIP-relative handling gives `addr`, the form reads the 8 bytes at `addr` (`dataAccess t "load"`),
sets `Next_IP := next`, pushes `next` and branches to the value read (`call_m_seg_form` with
`SegAccess.flat`). -/
theorem call_m_form [Bindings] [MemoryModel σ] [DataModel σ] [StackModel σ] (s t : X86.State σ)
    (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (rm : BitVec 3)
    (hmode64 : ctx.is_mode64 = true) (haddr : ctx.address_size = 64)
    (hlock : ctx.lock_prefix_present = false) (off next addr : BitVec 64) (isStack isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address 64 ctx mod rm 1 ip).run s =
      (.ok (off, flatData isStack, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address 64 isRip off next = .ok addr)
    (h : DataModel.DataReady t) (hss : t.SS.is_stack = some true) (hread : DataReadable t addr 8)
    (htarget : ((Operand.mem addr : Operand 64).read t).toNat < memoryLimit σ)
    (hw : DataWritable t (pushAddr t) 8) :
    (X86.Instructions.CALL_NEAR_MEMv ip ctx mod rm).run s =
      (.ok (), callState (withNextIP (dataAccess t "load") next) next
        ((Operand.mem addr : Operand 64).read t)) :=
  call_m_seg_form s t ip ctx mod rm hmode64 haddr hlock off next addr _ isRip hea hrip addr
    (SegAccess.flat isStack addr) h hss hread htarget hw

/-- `CALL_NEAR_RELBRd` (`E8 rel32`) raises what its push of `ip + 4` raises, after fetching the
displacement (`call_rel32_form` up to the push). -/
theorem call_rel32_form_error [Bindings] [MemoryModel σ] [DataModel σ] [StackModel σ]
    (u v : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (disp : BitVec 32) (hlock : ctx.lock_prefix_present = false)
    (hrex2 : ctx.rex2_prefix_present = false)
    (hfetch : (Mem_Fetch ip 32).run u = (.ok disp, v)) (hmode : In64BitMode v)
    (h : DataModel.DataReady v)
    (htarget : (BitVec.add (BitVec.add ip 4#64) (disp.signExtend 64)).toNat < memoryLimit σ)
    (e : X86.Runtime.Error X86.Exception) (u' : X86.State σ)
    (hpush : (Push_Stack (withNextIP v (BitVec.add ip 4#64)).SS
        (stackPtr (withNextIP v (BitVec.add ip 4#64))) (withNextIP v (BitVec.add ip 4#64)).CS 64 64
        (BitVec.add ip 4#64)).run (withNextIP v (BitVec.add ip 4#64)) = (.error e, u')) :
    (X86.Instructions.CALL_NEAR_RELBRd ip ctx).run u = (.error e, u') := by
  unfold X86.Instructions.CALL_NEAR_RELBRd
  refine (specM_bind_run _ _ hfetch).trans ?_
  spec_bind_rfl
  simp only [hrex2, hlock, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 4)) _ (s := v)
    (value := BitVec.add ip 4#64) rfl).trans ?_
  refine (specM_bind_run _ _ (s := v) (t := withNextIP v (BitVec.add ip 4#64)) (value := ())
    rfl).trans ?_
  exact call_operation_rel_error (withNextIP v (BitVec.add ip 4#64)) ctx (disp.signExtend 64)
    (DataModel.dataReady_of_fixedPart h rfl rfl) (hmode.of_cs_lma_eq rfl rfl) htarget e u' hpush

/-- `CALL_NEAR_GPRv` (`FF /2`, `mod = 3`) raises what its push of `ip` raises (`call_r_form` up to
the push). -/
theorem call_r_form_error [Bindings] [MemoryModel σ] [DataModel σ] [StackModel σ]
    (t : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (rm : BitVec 3) (hmode64 : ctx.is_mode64 = true)
    (hlock : ctx.lock_prefix_present = false) (hmode : In64BitMode t) (h : DataModel.DataReady t)
    (htarget : ((Operand.reg (gprNumber ctx.rex_b4 ctx.rex_b3 rm) : Operand 64).read t).toNat <
      memoryLimit σ)
    (e : X86.Runtime.Error X86.Exception) (u' : X86.State σ)
    (hpush : (Push_Stack (withNextIP t ip).SS (stackPtr (withNextIP t ip)) (withNextIP t ip).CS
        64 64 ip).run (withNextIP t ip) = (.error e, u')) :
    (X86.Instructions.CALL_NEAR_GPRv ip ctx rm).run t = (.error e, u') := by
  have hcontext : ({ ctx with is_mode64 := true, lock_prefix_present := false } :
      Instruction_Context) = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  simp only [Operand.read_reg64] at htarget ⊢
  unfold X86.Instructions.CALL_NEAR_GPRv
  spec_run [Read_GPR => readGPR64_run _ _ hmode,
    X86.Instructions.Operations.CALL_NEAR => call_operation_abs_error (withNextIP t ip) _ _ _
      (DataModel.dataReady_of_fixedPart h rfl rfl) htarget e u' hpush]

/-- `CALL_NEAR_MEMv` (`FF /2`, `mod ≠ 3`) through any segment raises what its push of `next`
raises, after loading the target (`call_m_seg_form` up to the push). -/
theorem call_m_seg_form_error [Bindings] [MemoryModel σ] [DataModel σ] [StackModel σ] {asz : Int}
    (s t : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (rm : BitVec 3)
    (hmode64 : ctx.is_mode64 = true) (haddr : ctx.address_size = asz)
    (hlock : ctx.lock_prefix_present = false) (off next addr : BitVec 64) (seg : Segment)
    (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin)
    (h : DataModel.DataReady t) (hread : DataReadable t lin 8)
    (htarget : ((Operand.mem lin : Operand 64).read t).toNat < memoryLimit σ)
    (e : X86.Runtime.Error X86.Exception) (u' : X86.State σ)
    (hpush : (Push_Stack (withNextIP (dataAccess t "load") next).SS
        (stackPtr (withNextIP (dataAccess t "load") next))
        (withNextIP (dataAccess t "load") next).CS 64 64 next).run
      (withNextIP (dataAccess t "load") next) = (.error e, u')) :
    (X86.Instructions.CALL_NEAR_MEMv ip ctx mod rm).run s = (.error e, u') := by
  have hcontext :
      ({ ctx with is_mode64 := true, address_size := asz, lock_prefix_present := false } :
        Instruction_Context) = ctx := by
    cases ctx
    simp_all
  rw [← hcontext] at hea
  rw [← hcontext]
  have hread' := logicalMemRead_run_seg t h seg addr lin hseg 64 (by decide) .Memory_Read
    (.inl rfl) hread.low hread.mem
  have hd : DataModel.DataReady (withNextIP (dataAccess t "load") next) :=
    DataModel.dataReady_of_fixedPart h rfl rfl
  unfold X86.Instructions.CALL_NEAR_MEMv
  refine (specM_bind_run _ _ hea).trans ?_
  refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
  spec_run [Logical_Mem_Read => hread',
    X86.Instructions.Operations.CALL_NEAR => call_operation_abs_error _ _ _ _ hd htarget
      e u' hpush]

/-- Layer 2 for `RET_NEAR` (`C3`), on any machine with a data and a stack model: in 64-bit mode
without LOCK, `Next_IP := ip`, then `ret_operation_data`. -/
theorem ret_form [Bindings] [MemoryModel σ] [DataModel σ] [StackModel σ] (t : X86.State σ)
    (ip : BitVec 64) (ctx : Instruction_Context)
    (hmode64 : ctx.is_mode64 = true) (hlock : ctx.lock_prefix_present = false)
    (hmode : In64BitMode t) (h : DataModel.DataReady t) (hss : t.SS.is_stack = some true)
    (hcode : t.SS.is_code.isSome) (hm64 : t.SS.is_64bit_mode_data_segment.isSome)
    (hr : DataReadable t (stackPtr t) 8) (htarget : (stackTop t).toNat < memoryLimit σ) :
    (X86.Instructions.RET_NEAR ip ctx).run t = (.ok (), retState (withNextIP t ip)) := by
  have hcontext : ({ ctx with is_mode64 := true, lock_prefix_present := false } :
      Instruction_Context) = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  have hsas : (Stack_Address_Size t.SS).run t = (.ok 64, t) :=
    stackAddressSize_run_of_stack t _ hss hmode
  unfold X86.Instructions.RET_NEAR
  spec_run [MonadState.get => get_run _, Stack_Address_Size => hsas,
    X86.Instructions.Operations.RET_NEAR => ret_operation_data (withNextIP t ip)
      (DataModel.dataReady_of_fixedPart h rfl rfl) hss hcode hm64 (hr.of_external_eq rfl) htarget]

end Model

/-- `Operations.RET_NEAR 64 64 imm` (`C2 iw`): pop the 8 bytes at RSP into RIP, then RSP :=
RSP + 8 + `imm`. Needs them readable and their value below 4 GiB (`ret_imm_operation_data` on the
bare machine). -/
theorem ret_imm_operation [Bindings] (t : RamState) (h : DataReady t)
    (hss : t.SS = userStackSegment) (hr : MemReadable t (stackPtr t) 8)
    (htarget : (stackTop t).toNat < 2^32) (imm : BitVec 16) :
    (X86.Instructions.Operations.RET_NEAR 64 64 imm).run t = (.ok (), retImmState t imm) :=
  ret_imm_operation_data t h (by rw [hss]; rfl) (by rw [hss]; rfl) (by rw [hss]; rfl) hr.readable
    htarget imm

end X86Proofs
