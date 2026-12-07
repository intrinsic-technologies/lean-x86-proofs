/- Frozen by tools/userproofs/userproofs.py from tools/lift/lift.py's lift (lean-x86-proofs 9f826d776ba8); not regenerated. -/

import X86Proofs.VM.EnvAttr

namespace X86Proofs.UserProofs.PutRecord.Lifted.Fn.put_record

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM

/-- `put_record`'s fragment of its code (frozen): the functions it calls or jumps to by name, at
their signatures in this binary, each spec a placeholder (its theorems choose what they assume),
the pointer slots it calls or jumps through and the read-only constants it reads. -/
@[vm_env "put_record" frozen]
def env : VmEnvironmentFragment Ram where
  callees := [
    { name := "memcpy", sig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩,
      spec := fun _ _ => ⟨PUnit, fun _ _ _ => False, fun _ _ => True⟩ }]
  slots := [⟨"slot:memcpy", "memcpy"⟩]

end X86Proofs.UserProofs.PutRecord.Lifted.Fn.put_record
