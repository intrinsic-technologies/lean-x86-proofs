import X86Proofs.Instructions.Andps.Generated.DataLoad.Form

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

theorem andps_xmm_m_form {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] {asz : Int} (s t : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (reg rm : BitVec 3) (haddr : ctx.address_size = asz)
    (hrep : ctx.rep_prefix = 0) (hlock : ctx.lock_prefix_present = false)
    (hosz : ctx.osz_prefix_present = false)
    (hvex : ctx.vex_prefix_present = false) (hevex : ctx.evex_prefix_present = false)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin)
    (ht : DataModel.DataReady t) (hmode : In64BitMode t)
    (hsse : Prelude.SupportedSSE Bindings.processor t)
    (halign : lin.toNat % 16 = 0) (hlow : lin.toNat + 16 ≤ memoryLimit σ)
    (hmem : DataModel.Accessible .Memory_Read t.external lin 16) :
    (X86.Instructions.ANDPS_XMMxud_MEMxud ip ctx mod reg rm).run s =
      let dst : Operand 128 := .xmm (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
      let x := (Operand.mem lin : Operand 128).read t
      (.ok (), writeResult (dataAccess t "load") dst ((dst.read t) &&& x) next) := by
  exact andps_xmm_m128_form s t ip ctx mod reg rm haddr hrep hlock hosz hvex hevex
    off next addr seg isRip hea hrip lin hseg ht hmode hsse halign hlow hmem

end X86Proofs
