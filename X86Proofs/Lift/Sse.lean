import X86Proofs.Lift.Footprint
import X86Proofs.Program.ReadWrite.Aligned

/-!
# Aligned memory operands in the lifted IR

An SSE move whose memory operand must be aligned (`movaps`, `movdqa`, … with `Explicitly_Aligned`)
faults unless the operand's address is a multiple of 16. The lifted IR states the alignment in the
instruction's guard, beside the bytes it reads or writes, since the lifted state determines the
address:

`DataAlignedLoadPre p addr len align` and `DataAlignedStorePre p addr len align`
(`Program/ReadWrite/Aligned.lean`): a load's or a store's, and `addr s` a multiple of `align`.

Both carry over from an instruction state that has the memory operand's registers
(`DataAlignedLoadPre.of_addr`, `DataAlignedStorePre.of_addr`), as `DataLoadPre` and `DataStorePre`
do. An SSE effect's footprint reads its XMM registers at their full width
(`Operand.read_xmm128_get`, which `lift_reads` takes for the SSE effects, `tools/lift/forms.py`).

That SSE is enabled is not part of the guard: the lifted state cannot state it, and on a LinuxUser
process every state ready to step has it (`LinuxUserProofs/Instructions/Sse.lean`).
-/

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs

/-- An XMM register read at its full width is the lifted register's value: the normal form
`lift_reads` puts an SSE effect's reads in (`Operand.read_xmm_get` at 128 bits, with no side
condition for `simp` to discharge). -/
theorem Operand.read_xmm128_get {σ : Type} [PhysicalMemory σ] (t : X86.State σ) (r : BitVec 5) :
    (Operand.xmm r : Operand 128).read t = ((Reg.xmm r).read t).get 128 :=
  Operand.read_xmm_get t r (Nat.le_refl 128)

variable {σ : Type} [PhysicalMemory σ] [Bindings] [Translate_Linear_To_Physical.Semantics σ]
  [Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]

/-- An aligned load's precondition at a memory operand whose address registers the instruction
state has. -/
theorem DataAlignedLoadPre.of_addr {p q : BitVec 64} {am : AddrMode} {len align : Nat}
    {L : List Reg} (h : addrRegsIn am L = true) :
    ∀ s : X86.State σ, s.RIP = p → DataAlignedLoadPre p (fun s => am.addr s q) len align
      (stateOf p (entriesOf L s) s.external) →
        DataAlignedLoadPre p (fun s => am.addr s q) len align s := by
  intro s hrip ⟨hload, haligned⟩
  refine ⟨DataLoadPre.of_addr h s hrip hload, ?_⟩
  rwa [addr_stateOf am s (fun _ => mem_of_addrRegsIn h) q] at haligned

/-- An aligned store's precondition at a memory operand whose address registers the instruction
state has. -/
theorem DataAlignedStorePre.of_addr {p q : BitVec 64} {am : AddrMode} {len align : Nat}
    {L : List Reg} (h : addrRegsIn am L = true) :
    ∀ s : X86.State σ, s.RIP = p → DataAlignedStorePre p (fun s => am.addr s q) len align
      (stateOf p (entriesOf L s) s.external) →
        DataAlignedStorePre p (fun s => am.addr s q) len align s := by
  intro s hrip ⟨hstore, haligned⟩
  refine ⟨DataStorePre.of_addr h s hrip hstore, ?_⟩
  rwa [addr_stateOf am s (fun _ => mem_of_addrRegsIn h) q] at haligned

end X86Proofs.Lift
