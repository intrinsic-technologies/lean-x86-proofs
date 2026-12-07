/- Frozen by tools/userproofs/userproofs.py from tools/lift/lift.py's lift (lean-x86-proofs 9f826d776ba8); not regenerated. -/

import X86Proofs.Lift.Eval
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.Xor
import X86Proofs.UserProofs.Zero16.Lifted.Fn.zero16

namespace X86Proofs.UserProofs.Zero16.Lifted

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM

namespace Fn.zero16

section Steps

set_option maxHeartbeats 1600000 in
theorem b0_eval (cm : CodeMap) (mem : Ram) (π : Placement) (v : Values Value Reg.count) :
    Block.eval (dialect cm) (b0 π) v mem =
      Transfer.jump
        { label := Target.fn "memset",
          arguments :=
            #v[v[0], v[1], { width := 64, bits := 16 }, v[3], v[4], v[5], { width := 64, bits := 0 }, v[7], v[8], v[9],
              v[10], v[11], v[12], v[13], v[14], v[15], v[16], v[17], v[18], v[19], v[20], v[21], v[22], v[23], v[24],
              v[25], v[26], v[27], v[28], v[29], v[30], v[31], v[32], v[33], v[34], v[35], v[36], v[37], v[38], v[39],
              v[40], v[41], v[42], v[43], v[44], v[45], v[46], v[47], v[48], v[49], v[50], v[51], v[52], v[53], v[54]],
          store := mem } := by
  cfg_eval
  cfg_name_stores
  rfl

end Steps

end Fn.zero16

end X86Proofs.UserProofs.Zero16.Lifted
