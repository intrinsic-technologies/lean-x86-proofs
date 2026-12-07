import X86Proofs.Program.ReadWrite.Stack

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem push_imm32_form [Bindings] [MemoryModel σ] [DataModel σ] [StackModel σ]
    (u v : X86.State σ) (ip : BitVec 64) (ctx : Instruction_Context)
    (imm : BitVec 32) (hmode64 : ctx.is_mode64 = true)
    (hosz : ctx.osz_prefix_present = false)
    (hlock : ctx.lock_prefix_present = false)
    (hfetch : (Mem_Fetch ip 32).run u = (.ok imm, v)) (h : DataModel.DataReady v)
    (hss : v.SS.is_stack = some true) (hw : DataWritable v (pushAddr v) 8) :
    (X86.Instructions.PUSH_IMMz ip ctx).run u =
      (.ok (), pushState { v with Next_IP := BitVec.add ip 4#64 } (imm.signExtend 64)) := by
  have hpush := push_operation_data { v with Next_IP := BitVec.add ip 4#64 }
    (DataModel.dataReady_of_fixedPart h rfl rfl) hss (imm.signExtend 64) (hw.of_external_eq rfl)
  have hw1 : ∀ w : BitVec 1, w = 0 ∨ w = 1 := by decide
  have hcontext : ({ ctx with
      is_mode64 := true, osz_prefix_present := false, lock_prefix_present := false,
      rex_w := ctx.rex_w } : Instruction_Context) = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  generalize ctx.rex_w = w
  rcases hw1 w with rfl | rfl <;>
  · unfold X86.Instructions.PUSH_IMMz
    spec_run [Mem_Fetch => hfetch, X86.Instructions.Operations.PUSH => hpush]

omit events in
/-- `PUSH_IMMz` at 64 bits raises what its push raises, after fetching the immediate: if
`Operations.PUSH 64` of the immediate sign-extended, from `v` with `Next_IP := ip + 4`,
raises `e` and leaves `u'`, so does the form (for following a stack growth,
`LinuxUserProofs/Step/Growth/`). -/
theorem push_imm32_form_error [Bindings] (u v : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (imm : BitVec 32) (hmode64 : ctx.is_mode64 = true)
    (hosz : ctx.osz_prefix_present = false) (hlock : ctx.lock_prefix_present = false)
    (hfetch : (Mem_Fetch ip 32).run u = (.ok imm, v))
    (e : X86.Runtime.Error X86.Exception) (u' : X86.State σ)
    (hpush : (X86.Instructions.Operations.PUSH 64 (imm.signExtend 64)).run
      { v with Next_IP := BitVec.add ip 4#64 } = (.error e, u')) :
    (X86.Instructions.PUSH_IMMz ip ctx).run u = (.error e, u') := by
  have hw1 : ∀ w : BitVec 1, w = 0 ∨ w = 1 := by decide
  have hcontext : ({ ctx with
      is_mode64 := true, osz_prefix_present := false, lock_prefix_present := false,
      rex_w := ctx.rex_w } : Instruction_Context) = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  generalize ctx.rex_w = w
  rcases hw1 w with rfl | rfl <;>
  · unfold X86.Instructions.PUSH_IMMz
    spec_run [Mem_Fetch => hfetch, X86.Instructions.Operations.PUSH => hpush]

theorem push16_imm16_form [Bindings] (u v : RamState) (ip : BitVec 64) (ctx : Instruction_Context)
    (imm : BitVec 16) (hmode64 : ctx.is_mode64 = true)
    (hosz : ctx.osz_prefix_present = true) (hw0 : ctx.rex_w = 0)
    (hlock : ctx.lock_prefix_present = false)
    (hfetch : (Mem_Fetch ip 16).run u = (.ok imm, v)) (h : DataReady v)
    (hss : v.SS = userStackSegment) (hw : MemWritable v (pushAddr16 v) 2) :
    (X86.Instructions.PUSH_IMMz ip ctx).run u =
      (.ok (), pushState16 { v with Next_IP := BitVec.add ip 2#64 } (imm.signExtend 16)) := by
  have hpush := push16_operation { v with Next_IP := BitVec.add ip 2#64 } (h.of_sameControls
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl h.tables) hss
    (imm.signExtend 16) (hw.of_external_eq rfl)
  have hcontext : ({ ctx with
      is_mode64 := true, osz_prefix_present := true, lock_prefix_present := false,
      rex_w := 0 } : Instruction_Context) = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  unfold X86.Instructions.PUSH_IMMz
  spec_run [Mem_Fetch => hfetch, X86.Instructions.Operations.PUSH => hpush]

end X86Proofs
