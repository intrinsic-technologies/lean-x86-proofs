import X86Proofs.Step.Address
import X86Proofs.Program.ReadWrite.WritePair
import X86Proofs.Instructions.Idiv.Operation

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem idiv_m8_form [Bindings] [MemoryModel σ] [DataModel σ] {asz : Int}
    (s t : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context)
    (mod : BitVec 2) (rm : BitVec 3) (haddr : ctx.address_size = asz)
    (hlock : ctx.lock_prefix_present = false) (off next addr : BitVec 64) (seg : Segment)
    (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s = (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin)
    (ht : DataModel.DataReady t) (hlow : lin.toNat + 1 ≤ memoryLimit σ)
    (hmem : DataModel.Accessible .Memory_Read t.external lin (1))
    (hdef : IdivDefined ((Operand.reg 0 : Operand 16).read t) ((Operand.mem lin : Operand 8).read t)) :
    (X86.Instructions.IDIV_MEMb ip ctx mod rm).run s =
      let u := dataAccess t "load"
      let r := idivSpec (fun i => oracleBit (oracleSkip u.oracle i))
        ((Operand.reg 0 : Operand 16).read t) ((Operand.mem lin : Operand 8).read t)
      (.ok (), writeOutputs u (.reg 0 : Operand 16) (r.2.1 ++ r.1, r.2.2) 6 next) := by
  have hcontext : {ctx with address_size := asz, lock_prefix_present := false} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  have hread := logicalMemRead_run_seg t ht seg addr lin hseg 8 (by decide) .Memory_Read
    (.inl rfl) hlow hmem
  unfold X86.Instructions.IDIV_MEMb
  refine (specM_bind_run _ _ hea).trans ?_
  refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
  spec_run [
    Logical_Mem_Read => hread,
    X86.Instructions.Operations.IDIV => idiv_operation8 _ _ (by exact hdef)]

end X86Proofs
