import X86Proofs.Step.Memory
import X86Proofs.Step.Address
import X86Proofs.Step.DecodeAt

/-!
# The stack and control flow, for any machine

What a push, a pop, a near call, a near return and a near jump ask of a machine, beside its data
model (`DataModel`, `Step/DataAccess.lean`). Their lean-x86 helpers read three things a data access
through `Logical_Mem_Read` or `Logical_Mem_Write` does not:

- the stack segment's flags: `Push_Stack`, `Pop_Stack` and `Stack_Address_Size` assert that SS
  is a stack segment (`is_stack`);
- the privilege of a push: `Push_Stack` builds its linear address itself
  (`Create_Linear_Address`) and translates it at the privilege of the code segment's selector
  (`RPL CS.selector`), not at the CPL a data access uses;
- CET: a near call and a near return ask whether the shadow stack is on
  (`CET.Is_Shadow_Stack_Enabled`), a near call and an absolute or relative `JMP_NEAR` whether
  end-branch tracking is (`Is_End_Branch_Enabled_And_Not_Suppressed`). Both are off with CR4.CET
  clear.

`StackModel σ` states these as laws, each proved once per machine: the bare machine's instance
is here (SS is `userStackSegment`, the identity map's translation does not read the privilege,
CR4.CET is clear in `Prelude.SupportedIntegerCR4`), a LinuxUser process's in
`LinuxUserProofs/Step/StackModel.lean` (the profile's SS is a stack segment and its CS selector has
RPL 3, the CPL; Linux's CR4 has CET clear).

A branch target's canonical check (`Check_New_RIP`) needs no law of its own: it is the data
model's for a 1-byte access (`isCanonicalWrtPagingMode_zero_run`).

`ReadyToStep.dataReadyAt` and `ReadyToStep.stackAt`: the state a form runs in, after the fetches,
is ready for data accesses, and its SS is a stack segment that can carry one.

For the memory operands of `CALL`, `JMP`, `PUSH` and `POP` (`op /reg` after any prefix list the
scan covers), on any machine: `stackMem_ea`, `stackMem_ea32` (the address computation at address
size 64 and 32; the segment is `effSegment ctx` of SS or DS) and `stackMem_segAccess` (the access
through that segment is at `segAddr`).
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

/--
What the library's stack and control-flow lemmas ask of a machine, beside its `MemoryModel` and
`DataModel`. Each law is proved once per machine.
-/
class StackModel (σ : Type) [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] : Prop where
  /-- SS is a stack segment: `Push_Stack`, `Pop_Stack` and `Stack_Address_Size` assert it. -/
  modelReady_stack : ∀ {s : X86.State σ}, MemoryModel.ModelReady s → s.SS.is_stack = some true
  /-- Control-flow enforcement (the shadow stack, end-branch tracking) is off. -/
  dataReady_cet : ∀ {s : X86.State σ}, DataModel.DataReady s →
    Prelude.CR4.ControlFlowEnforcementDisabled s.CR4
  /-- The translation of a push's write of `count` bytes (at most a page) below the model's limit,
  to bytes a write may touch, at the privilege of the code segment's selector (`Push_Stack`'s):
  as `DataModel.translate`, a record that puts byte `i` at its linear address, and the state is
  unchanged. -/
  translateStack : ∀ {s : X86.State σ}, DataModel.DataReady s → ∀ (linear : Address_Translation)
    (count : Nat), linear.num_bytes = count → 0 < count → count ≤ 4096 →
    linear.is_shadow_stack_access = false → linear.is_implicit_supervisor_mode_access = false →
    linear.translation_cpl = X86.Runtime.Unsigned (Segment_Selector.RPL s.CS.selector) →
    linear.linear_address.toNat + count ≤ MemoryLayout.limit (σ := σ) →
    DataModel.Accessible .Memory_Write s.external linear.linear_address count →
    ∃ p, (Translate_Linear_To_Physical.interpreted linear .Memory_Write).run s = (.ok p, s) ∧
      IdentityAccess p linear.linear_address count

/--
The bare machine's stack model: SS is `userStackSegment`, CR4.CET is clear
(`Prelude.SupportedIntegerCR4`), and the identity map translates a push at any privilege in range
(`userCodeSegment`'s selector has RPL 3) as it does a data access.
-/
instance [Bindings] : StackModel Ram where
  modelReady_stack h := by
    change RamReady _ at h
    rw [h.cpu.ss]
    rfl
  dataReady_cet h := h.cr4.toControlFlowEnforcementDisabled
  translateStack h linear count hnum hpos _ hshadow _ hcpl hlow _ :=
    ⟨dataPhysical linear,
      translateLinearToPhysical_run_of_dataReady _ h linear .Memory_Write count hnum hpos hshadow
        hlow,
      identityAccess_dataPhysical linear count hnum (by rw [hcpl, h.cs]; decide)⟩

section Model

variable {σ : Type} [PhysicalMemory σ] [Translate_Linear_To_Physical.Semantics σ]
  [Handle_Vectored_Event.Semantics σ]

/-- The state a form runs in, after the bookkeeping reset and `k` fetches, is ready for data
accesses. -/
theorem ReadyToStep.dataReadyAt [Bindings] [MemoryModel σ] [DataModel σ] {s : X86.State σ}
    (h : ReadyToStep s) (k : Nat) : DataModel.DataReady (afterFetches (beforeFetch s) k) :=
  DataModel.dataReady_of_fixedPart (DataModel.modelReady_dataReady h.model)
    (by simp only [fixedPart, afterFetches, beforeFetch, resetStepFields]) rfl

/-- The stack segment of a state ready to step is a stack segment whose code and 64-bit-mode
flags are initialized (so `Null_Segment` of it carries a flat access, `SegAccess.nullData`). -/
theorem ReadyToStep.stackAt [Bindings] [MemoryModel σ] [DataModel σ] [StackModel σ]
    {s : X86.State σ} (h : ReadyToStep s) :
    s.SS.is_stack = some true ∧ s.SS.is_code.isSome ∧ s.SS.is_64bit_mode_data_segment.isSome :=
  ⟨StackModel.modelReady_stack h.model, DataModel.modelReady_segments h.model true⟩

/-- The address computation of a memory operand `am` of `pre ++ op :: am.modrm reg :: am.tail`
(after any prefix list `pre` whose context `ctx` the operand allows, `SegAddrContext`), on any
machine: the offset, the segment `Get_Effective_Segment` picks (`effSegment ctx` of SS or DS) and
the address after the tail. -/
theorem stackMem_ea [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s)
    (pre : List UInt8) (op : UInt8) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (ctx : Instruction_Context) (hctx : SegAddrContext ctx am)
    (hcode : BytesAt s s.RIP (pre ++ op :: am.modrm reg :: am.tail))
    (hlow : s.RIP.toNat + (pre ++ op :: am.modrm reg :: am.tail).length ≤ memoryLimit σ)
    (h15 : pre.length + 2 + am.tail.length ≤ 15) :
    (Effective_Address 64 ctx am.mod am.rm 1
        (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2)))).run
        (afterFetches (beforeFetch s) (pre.length + 3)) =
      (.ok (am.offset (beforeFetch s), effSegment ctx (if am.isStack = true then s.SS else s.DS),
        BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length)), am.isRip,
        am.baseUsesRsp),
        afterFetches (beforeFetch s) (pre.length + 3 + am.tail.length)) := by
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP (pre ++ op :: am.modrm reg :: am.tail) :=
    hcode
  exact effectiveAddress_run_of_segment (beforeFetch s) (pre.length + 3) h.fetchReady am hv ctx
    hctx (fun b => effSegment ctx (if b = true then s.SS else s.DS)) (fun _ => rfl) hc hlow
    (pre.length + 2) (fun j _ => getElem?_pre_tail _ _ _ _ j) (by simp; omega) h15

/-- `stackMem_ea` at address size 32 (an address-size prefix): `Effective_Address` returns
`am.offset32`. -/
theorem stackMem_ea32 [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s)
    (pre : List UInt8) (op : UInt8) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (ctx : Instruction_Context) (hctx : SegAddrContext ctx am)
    (hcode : BytesAt s s.RIP (pre ++ op :: am.modrm reg :: am.tail))
    (hlow : s.RIP.toNat + (pre ++ op :: am.modrm reg :: am.tail).length ≤ memoryLimit σ)
    (h15 : pre.length + 2 + am.tail.length ≤ 15) :
    (Effective_Address 32 ctx am.mod am.rm 1
        (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2)))).run
        (afterFetches (beforeFetch s) (pre.length + 3)) =
      (.ok (am.offset32 (beforeFetch s),
        effSegment ctx (if am.isStack = true then s.SS else s.DS),
        BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length)), am.isRip,
        am.baseUsesRsp),
        afterFetches (beforeFetch s) (pre.length + 3 + am.tail.length)) := by
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP (pre ++ op :: am.modrm reg :: am.tail) :=
    hcode
  exact effectiveAddress32_run_of_segment (beforeFetch s) (pre.length + 3) h.fetchReady am hv ctx
    hctx (fun b => effSegment ctx (if b = true then s.SS else s.DS)) (fun _ => rfl) hc hlow
    (pre.length + 2) (fun j _ => getElem?_pre_tail _ _ _ _ j) (by simp; omega) h15

/-- The access through the segment `stackMem_ea` returns is at `segAddr ctx off`, on any machine:
through the null data segment of SS or DS (flat; they can carry a data access in a state ready to
step) without a segment prefix, through the ready override segment (FS or GS) with one. -/
theorem stackMem_segAccess [Bindings] [MemoryModel σ] [DataModel σ] {s : X86.State σ}
    (h : ReadyToStep s) {ctx : Instruction_Context} {am : AddrMode}
    (hctx : SegAddrContext ctx am) (off : BitVec 64) :
    SegAccess (effSegment ctx (if am.isStack = true then s.SS else s.DS)) off
      (segAddr ctx off) := by
  unfold effSegment segAddr
  cases hs : ctx.seg_prefix_present
  · exact SegAccess.nullData _ (DataModel.modelReady_segments h.model am.isStack).1
      (DataModel.modelReady_segments h.model am.isStack).2 off
  · exact (hctx.seg hs).access off

end Model

end X86Proofs
