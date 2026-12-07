import X86Proofs.Step.Sse
import X86Proofs.Program.ReadWrite.Store
import X86Proofs.Instructions.Movups.Form
import X86Proofs.Instructions.Movd.Operation

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

theorem movq_m64_xmm_form {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] {asz : Int} (s t : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (reg rm : BitVec 3)
    (haddr : ctx.address_size = asz)
    (hrep : ctx.rep_prefix = 0)
    (hlock : ctx.lock_prefix_present = false)
    (hosz : ctx.osz_prefix_present = true)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin)
    (ht : DataModel.DataReady t) (hmode : In64BitMode t)
    (hsse : Prelude.SupportedSSE Bindings.processor t)
    (hmw : DataWritable t lin 8) :
    (X86.Instructions.MOVQ_MEMq_XMMq_0FD6_1 ip ctx mod reg rm).run s =
      let src : Operand 128 := .xmm (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
      (.ok (), writeResult (dataAccess t "store") (.mem lin : Operand 64)
        (movdSpec 64 64 (src.read t)) next) := by
  have hwrite := logicalMemWrite_run_seg_align (withNextIP t next)
    (DataModel.dataReady_of_fixedPart ht rfl rfl) seg addr lin hseg 64
    (by decide)
    (movdSpec 64 64 ((Operand.xmm (gprNumber ctx.rex_r4 ctx.rex_r3 reg) : Operand 128).read t))
    .Normal_Alignment (AlignmentOk.normal _ _) hmw.low hmw.mem
  unfold X86.Instructions.MOVQ_MEMq_XMMq_0FD6_1
  simp only [haddr, hrep, hlock, hosz]
  refine (specM_bind_run _ _ hea).trans ?_
  refine (specM_bind_run _ _ (readXMM128_run _ _ hmode)).trans ?_
  refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
  spec_run [
    X86.CR4.OSFXSR => cr4OSFXSR_run hsse,
    X86.CR0.EM => cr0EM_run hsse,
    X86.CR0.TS => cr0TS_run hsse,
    liftM => liftM_run_of_ok (mov_wdq_operation 64 128 64 (by decide) (by decide) (by decide) _) _]
  exact hwrite

end X86Proofs
