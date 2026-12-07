import X86Proofs.UserProofs.Sha256Digest.Lifted.Evals
import X86Proofs.UserProofs.Sha256Digest.Lifted.Fn.sha256Digest
import X86Proofs.UserProofs.Sha256Digest.Lifted.Fn.sha256Digest.Env
import X86Proofs.UserProofs.Sha256Digest.Lifted.Fn.sha256Digest.Instrs
import X86Proofs.UserProofs.Sha256Digest.Lifted.Frames

/-!
# `sha256Digest`, lifted and frozen

The modules of `sha256Digest`'s frozen lift (`tools/userproofs`): its definitions, step equations,
certificate at every placement, frame and fragment of its code.
-/
