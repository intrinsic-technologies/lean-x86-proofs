import X86Proofs.UserProofs.Memcpy.Lifted.Evals
import X86Proofs.UserProofs.Memcpy.Lifted.Fn.memcpy
import X86Proofs.UserProofs.Memcpy.Lifted.Fn.memcpy.Instrs
import X86Proofs.UserProofs.Memcpy.Lifted.Frames

/-!
# `memcpy`, lifted and frozen

The modules of `memcpy`'s frozen lift (`tools/userproofs`): its definitions, step equations,
certificate at every placement and frame.
-/
