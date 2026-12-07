/- Frozen by tools/userproofs/userproofs.py from tools/lift/lift.py's lift (lean-x86-proofs 9f826d776ba8); not regenerated. -/

import X86Proofs.Lift.Eval
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Jmp
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.UserProofs.PutRecord.Lifted.Fn.put_record

namespace X86Proofs.UserProofs.PutRecord.Lifted

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM

namespace Fn.put_record

section Steps

set_option maxHeartbeats 1600000 in
theorem b0_eval (cm : CodeMap) (mem : Ram) (π : Placement) (v : Values Value Reg.count) :
    Block.eval (dialect cm) (b0 π) v mem =
      let mem₁ := memStore mem (Value.get 64 v[7]) (Value.get 64 v[2]);
      if StoreOk cm mem (Value.get 64 v[7]) 8 (π.pc code 0) 3 then
        if
            memLoad mem₁ (π.pc code 2 + 6 + BitVec.signExtend 64 (π.rel32 code 0)) 64 = π.sym "memcpy" ∧
              LoadOk mem₁ (π.pc code 2 + 6 + BitVec.signExtend 64 (π.rel32 code 0)) 8 ∧
                (memLoad mem₁ (π.pc code 2 + 6 + BitVec.signExtend 64 (π.rel32 code 0)) 64).toNat < 2 ^ 32 then
          Transfer.jump
            { label := Target.fn "memcpy",
              arguments :=
                #v[v[0], v[1], v[2], v[3], v[4], v[5], v[6], { width := 64, bits := Value.get 64 v[7] + 8 }, v[8], v[9],
                  v[10], v[11], v[12], v[13], v[14], v[15], v[16], v[17], v[18], v[19], v[20], v[21], v[22], v[23], v[24],
                  v[25], v[26], v[27], v[28], v[29], v[30], v[31], v[32], v[33], v[34], v[35], v[36], v[37], v[38], v[39],
                  v[40], v[41], v[42], v[43], v[44], v[45], v[46], v[47], v[48], v[49], v[50], v[51], v[52], v[53], v[54]],
              store := mem₁ }
        else Transfer.stuck
      else Transfer.stuck := by
  cfg_eval
  cfg_name_stores
  rfl

end Steps

end Fn.put_record

end X86Proofs.UserProofs.PutRecord.Lifted
