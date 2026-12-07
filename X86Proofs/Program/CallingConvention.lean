import Prelude.Execution.CallingConvention

/-!
# lean-x86's System V calling convention

What the library reads of lean-x86's calling convention
(`Prelude.Execution.CallingConvention`), each of its definitions unfolded here alone:

- `x87StackEmpty_of_ftw`: x87 mode (`X87StackEmpty`, every x87 register empty) is the x87 tag
  word's alone, so a callee that keeps the tag word keeps it (a System V callee return's
  `x87Mode`).
-/

namespace X86Proofs

/-- lean-x86's x87 mode (`Prelude.Execution.CallingConvention.X87StackEmpty`: every x87 register
empty) depends on the x87 tag word alone: a state with the tag word of one in x87 mode is too. -/
theorem x87StackEmpty_of_ftw {σ σ' : Type} {s : X86.State σ} {t : X86.State σ'}
    (h : t.FP87_Tag_Word = s.FP87_Tag_Word)
    (hs : Prelude.Execution.CallingConvention.X87StackEmpty s) :
    Prelude.Execution.CallingConvention.X87StackEmpty t := by
  unfold Prelude.Execution.CallingConvention.X87StackEmpty at hs ⊢
  rw [h, hs]

end X86Proofs
