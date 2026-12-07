import X86Proofs.Program.ReadWrite.Load
import X86Proofs.Program.ReadWrite.Store

/-!
# Aligned memory operands

An SSE move whose memory operand must be aligned (`movaps`, `movdqa`, … with `Explicitly_Aligned`)
faults unless the operand's address is a multiple of 16. Its precondition on any machine with a
data model adds the alignment to a load's or a store's:

- `DataAlignedLoadPre p addr len align`: `DataLoadPre p addr len`, and `addr s` a multiple of
  `align`;
- `DataAlignedStorePre p addr len align`: `DataStorePre p addr len`, and `addr s` a multiple of
  `align`.
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

section Data

variable {σ : Type} [PhysicalMemory σ] [Bindings] [Translate_Linear_To_Physical.Semantics σ]
  [Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]

/-- A load at `p` of the `len` bytes at `addr s` on any machine with a data model, whose address is
a multiple of `align`: `DataLoadPre p addr len`, and the alignment. -/
structure DataAlignedLoadPre (p : BitVec 64) (addr : X86.State σ → BitVec 64) (len align : Nat)
    (s : X86.State σ) : Prop where
  load : DataLoadPre p addr len s
  aligned : (addr s).toNat % align = 0

/-- A store at `p` of the `len` bytes at `addr s` on any machine with a data model, whose address
is a multiple of `align`: `DataStorePre p addr len`, and the alignment. -/
structure DataAlignedStorePre (p : BitVec 64) (addr : X86.State σ → BitVec 64) (len align : Nat)
    (s : X86.State σ) : Prop where
  store : DataStorePre p addr len s
  aligned : (addr s).toNat % align = 0

end Data

end X86Proofs
