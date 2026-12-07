import X86Proofs.Instructions.Call.Form

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem ret_imm16_form [Bindings] [MemoryModel σ] [DataModel σ] [StackModel σ]
    (u v : X86.State σ) (ip : BitVec 64) (ctx : Instruction_Context)
    (imm : BitVec 16) (hmode64 : ctx.is_mode64 = true) (hlock : ctx.lock_prefix_present = false)
    (hmodeu : In64BitMode u) (hssu : u.SS.is_stack = some true)
    (hfetch : (Mem_Fetch ip 16).run u = (.ok imm, v)) (h : DataModel.DataReady v)
    (hss : v.SS.is_stack = some true) (hcode : v.SS.is_code.isSome)
    (hm64 : v.SS.is_64bit_mode_data_segment.isSome) (hr : DataReadable v (stackPtr v) 8)
    (htarget : (stackTop v).toNat < memoryLimit σ) :
    (X86.Instructions.RET_NEAR_IMMw ip ctx).run u =
      (.ok (), retImmState (withNextIP v (BitVec.add ip 2#64)) imm) := by
  have hcontext : ({ ctx with is_mode64 := true, lock_prefix_present := false } :
      Instruction_Context) = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  have hsas : (Stack_Address_Size u.SS).run u = (.ok 64, u) :=
    stackAddressSize_run_of_stack u _ hssu hmodeu
  unfold X86.Instructions.RET_NEAR_IMMw
  spec_run [MonadState.get => get_run _, Stack_Address_Size => hsas, Mem_Fetch => hfetch,
    X86.Instructions.Operations.RET_NEAR => ret_imm_operation_data
      (withNextIP v (BitVec.add ip 2#64)) (DataModel.dataReady_of_fixedPart h rfl rfl) hss hcode
      hm64 (hr.of_external_eq rfl) htarget imm]

end X86Proofs
