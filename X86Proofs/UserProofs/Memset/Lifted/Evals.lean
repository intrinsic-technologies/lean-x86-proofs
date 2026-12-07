/- Frozen by tools/userproofs/userproofs.py from tools/lift/lift.py's lift (lean-x86-proofs ecb9714ca128); not regenerated. -/

import X86Proofs.Lift.Eval
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmov
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Imul
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Neg
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Stos
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.UserProofs.Memset.Lifted.Fn.memset

namespace X86Proofs.UserProofs.Memset.Lifted

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM

namespace Fn.memset

section Steps

set_option maxHeartbeats 1600000 in
theorem b0_eval (cm : CodeMap) (mem : Ram) (π : Placement) (v : Values Value Reg.count) :
    Block.eval (dialect cm) (b0 π) v mem =
      let mem₁ :=
        memFill mem (Value.get 64 v[7])
          (BitVec.setWidth 8
            ((72340172838076673 : BitVec 64) *
              BitVec.setWidth 64 (BitVec.setWidth 8 (Value.get 64 v[6]))))
          (if
                (cmpSpec (Value.get 64 v[2])
                      (BitVec.setWidth 64
                        (-BitVec.setWidth 32 (Value.get 64 v[7]) &&& (7 : BitVec 32)))).CF =
                  true then
              Value.get 64 v[2]
            else
              BitVec.setWidth 64
                (-BitVec.setWidth 32 (Value.get 64 v[7]) &&& (7 : BitVec 32))).toNat;
      let mem₂ :=
        memFill mem₁
          (Value.get 64 v[7] +
            BitVec.ofNat 64
              (if
                    (cmpSpec (Value.get 64 v[2])
                          (BitVec.setWidth 64
                            (-BitVec.setWidth 32 (Value.get 64 v[7]) &&&
                              (7 : BitVec 32)))).CF =
                      true then
                  Value.get 64 v[2]
                else
                  BitVec.setWidth 64
                    (-BitVec.setWidth 32 (Value.get 64 v[7]) &&& (7 : BitVec 32))).toNat)
          ((72340172838076673 : BitVec 64) *
            BitVec.setWidth 64 (BitVec.setWidth 8 (Value.get 64 v[6])))
          ((Value.get 64 v[2] -
                if
                    (cmpSpec (Value.get 64 v[2])
                          (BitVec.setWidth 64
                            (-BitVec.setWidth 32 (Value.get 64 v[7]) &&&
                              (7 : BitVec 32)))).CF =
                      true then
                  Value.get 64 v[2]
                else
                  BitVec.setWidth 64
                    (-BitVec.setWidth 32 (Value.get 64 v[7]) &&& (7 : BitVec 32))) >>>
              3).toNat;
      let mem₃ :=
        memFill mem₂
          (Value.get 64 v[7] +
              BitVec.ofNat 64
                (if
                      (cmpSpec (Value.get 64 v[2])
                            (BitVec.setWidth 64
                              (-BitVec.setWidth 32 (Value.get 64 v[7]) &&&
                                (7 : BitVec 32)))).CF =
                        true then
                    Value.get 64 v[2]
                  else
                    BitVec.setWidth 64
                      (-BitVec.setWidth 32 (Value.get 64 v[7]) &&& (7 : BitVec 32))).toNat +
            BitVec.ofNat 64
              (8 *
                ((Value.get 64 v[2] -
                      if
                          (cmpSpec (Value.get 64 v[2])
                                (BitVec.setWidth 64
                                  (-BitVec.setWidth 32 (Value.get 64 v[7]) &&&
                                    (7 : BitVec 32)))).CF =
                            true then
                        Value.get 64 v[2]
                      else
                        BitVec.setWidth 64
                          (-BitVec.setWidth 32 (Value.get 64 v[7]) &&& (7 : BitVec 32))) >>>
                    3).toNat))
          (BitVec.setWidth 8
            ((72340172838076673 : BitVec 64) *
              BitVec.setWidth 64 (BitVec.setWidth 8 (Value.get 64 v[6]))))
          (BitVec.setWidth 64
              (BitVec.setWidth 32
                  (Value.get 64 v[2] -
                    if
                        (cmpSpec (Value.get 64 v[2])
                              (BitVec.setWidth 64
                                (-BitVec.setWidth 32 (Value.get 64 v[7]) &&&
                                  (7 : BitVec 32)))).CF =
                          true then
                      Value.get 64 v[2]
                    else
                      BitVec.setWidth 64
                        (-BitVec.setWidth 32 (Value.get 64 v[7]) &&& (7 : BitVec 32))) &&&
                (7 : BitVec 32))).toNat;
      if
          (if
                  (cmpSpec (Value.get 64 v[2])
                        (BitVec.setWidth 64
                          (-BitVec.setWidth 32 (Value.get 64 v[7]) &&&
                            (7 : BitVec 32)))).CF =
                    true then
                Value.get 64 v[2]
              else
                BitVec.setWidth 64
                  (-BitVec.setWidth 32 (Value.get 64 v[7]) &&& (7 : BitVec 32))) =
              (0 : BitVec 64) ∨
            RepStosOk cm mem (Value.get 1 v[22]) (Value.get 64 v[7])
              (if
                  (cmpSpec (Value.get 64 v[2])
                        (BitVec.setWidth 64
                          (-BitVec.setWidth 32 (Value.get 64 v[7]) &&&
                            (7 : BitVec 32)))).CF =
                    true then
                Value.get 64 v[2]
              else
                BitVec.setWidth 64
                  (-BitVec.setWidth 32 (Value.get 64 v[7]) &&& (7 : BitVec 32)))
              1 (π.pc code 14) 2 then
        if
            (Value.get 64 v[2] -
                    if
                        (cmpSpec (Value.get 64 v[2])
                              (BitVec.setWidth 64
                                (-BitVec.setWidth 32 (Value.get 64 v[7]) &&&
                                  (7 : BitVec 32)))).CF =
                          true then
                      Value.get 64 v[2]
                    else
                      BitVec.setWidth 64
                        (-BitVec.setWidth 32 (Value.get 64 v[7]) &&& (7 : BitVec 32))) >>>
                  3 =
                (0 : BitVec 64) ∨
              RepStosOk cm mem₁ (Value.get 1 v[22])
                (Value.get 64 v[7] +
                  BitVec.ofNat 64
                    (if
                          (cmpSpec (Value.get 64 v[2])
                                (BitVec.setWidth 64
                                  (-BitVec.setWidth 32 (Value.get 64 v[7]) &&&
                                    (7 : BitVec 32)))).CF =
                            true then
                        Value.get 64 v[2]
                      else
                        BitVec.setWidth 64
                          (-BitVec.setWidth 32 (Value.get 64 v[7]) &&&
                            (7 : BitVec 32))).toNat)
                ((Value.get 64 v[2] -
                    if
                        (cmpSpec (Value.get 64 v[2])
                              (BitVec.setWidth 64
                                (-BitVec.setWidth 32 (Value.get 64 v[7]) &&&
                                  (7 : BitVec 32)))).CF =
                          true then
                      Value.get 64 v[2]
                    else
                      BitVec.setWidth 64
                        (-BitVec.setWidth 32 (Value.get 64 v[7]) &&& (7 : BitVec 32))) >>>
                  3)
                8 (π.pc code 16) 3 then
          if
              BitVec.setWidth 64
                    (BitVec.setWidth 32
                        (Value.get 64 v[2] -
                          if
                              (cmpSpec (Value.get 64 v[2])
                                    (BitVec.setWidth 64
                                      (-BitVec.setWidth 32 (Value.get 64 v[7]) &&&
                                        (7 : BitVec 32)))).CF =
                                true then
                            Value.get 64 v[2]
                          else
                            BitVec.setWidth 64
                              (-BitVec.setWidth 32 (Value.get 64 v[7]) &&&
                                (7 : BitVec 32))) &&&
                      (7 : BitVec 32)) =
                  (0 : BitVec 64) ∨
                RepStosOk cm mem₂ (Value.get 1 v[22])
                  (Value.get 64 v[7] +
                      BitVec.ofNat 64
                        (if
                              (cmpSpec (Value.get 64 v[2])
                                    (BitVec.setWidth 64
                                      (-BitVec.setWidth 32 (Value.get 64 v[7]) &&&
                                        (7 : BitVec 32)))).CF =
                                true then
                            Value.get 64 v[2]
                          else
                            BitVec.setWidth 64
                              (-BitVec.setWidth 32 (Value.get 64 v[7]) &&&
                                (7 : BitVec 32))).toNat +
                    BitVec.ofNat 64
                      (8 *
                        ((Value.get 64 v[2] -
                              if
                                  (cmpSpec (Value.get 64 v[2])
                                        (BitVec.setWidth 64
                                          (-BitVec.setWidth 32 (Value.get 64 v[7]) &&&
                                            (7 : BitVec 32)))).CF =
                                    true then
                                Value.get 64 v[2]
                              else
                                BitVec.setWidth 64
                                  (-BitVec.setWidth 32 (Value.get 64 v[7]) &&&
                                    (7 : BitVec 32))) >>>
                            3).toNat))
                  (BitVec.setWidth 64
                    (BitVec.setWidth 32
                        (Value.get 64 v[2] -
                          if
                              (cmpSpec (Value.get 64 v[2])
                                    (BitVec.setWidth 64
                                      (-BitVec.setWidth 32 (Value.get 64 v[7]) &&&
                                        (7 : BitVec 32)))).CF =
                                true then
                            Value.get 64 v[2]
                          else
                            BitVec.setWidth 64
                              (-BitVec.setWidth 32 (Value.get 64 v[7]) &&&
                                (7 : BitVec 32))) &&&
                      (7 : BitVec 32)))
                  1 (π.pc code 18) 2 then
            if
                LoadOk mem₃ (Value.get 64 v[4]) 8 ∧
                  (memLoad mem₃ (Value.get 64 v[4]) 64).toNat < 2 ^ 32 then
              Transfer.returned
                {
                  values :=
                    #v[{ width := 64, bits := Value.get 64 v[7] },
                      { width := 64, bits := (0 : BitVec 64) },
                      { width := 64, bits := Value.get 64 v[7] }, v[3],
                      { width := 64, bits := Value.get 64 v[4] + (8 : BitVec 64) },
                      v[5],
                      { width := 64,
                        bits :=
                          (Value.get 64 v[2] -
                              if
                                  (cmpSpec (Value.get 64 v[2])
                                        (BitVec.setWidth 64
                                          (-BitVec.setWidth 32 (Value.get 64 v[7]) &&&
                                            (7 : BitVec 32)))).CF =
                                    true then
                                Value.get 64 v[2]
                              else
                                BitVec.setWidth 64
                                  (-BitVec.setWidth 32 (Value.get 64 v[7]) &&&
                                    (7 : BitVec 32))) >>>
                            3 },
                      { width := 64,
                        bits :=
                          Value.get 64 v[7] +
                                BitVec.ofNat 64
                                  (if
                                        (cmpSpec (Value.get 64 v[2])
                                              (BitVec.setWidth 64
                                                (-BitVec.setWidth 32 (Value.get 64 v[7]) &&&
                                                  (7 : BitVec 32)))).CF =
                                          true then
                                      Value.get 64 v[2]
                                    else
                                      BitVec.setWidth 64
                                        (-BitVec.setWidth 32 (Value.get 64 v[7]) &&&
                                          (7 : BitVec 32))).toNat +
                              BitVec.ofNat 64
                                (8 *
                                  ((Value.get 64 v[2] -
                                        if
                                            (cmpSpec (Value.get 64 v[2])
                                                  (BitVec.setWidth 64
                                                    (-BitVec.setWidth 32 (Value.get 64 v[7]) &&&
                                                      (7 : BitVec 32)))).CF =
                                              true then
                                          Value.get 64 v[2]
                                        else
                                          BitVec.setWidth 64
                                            (-BitVec.setWidth 32 (Value.get 64 v[7]) &&&
                                              (7 : BitVec 32))) >>>
                                      3).toNat) +
                            BitVec.ofNat 64
                              (BitVec.setWidth 64
                                  (BitVec.setWidth 32
                                      (Value.get 64 v[2] -
                                        if
                                            (cmpSpec (Value.get 64 v[2])
                                                  (BitVec.setWidth 64
                                                    (-BitVec.setWidth 32 (Value.get 64 v[7]) &&&
                                                      (7 : BitVec 32)))).CF =
                                              true then
                                          Value.get 64 v[2]
                                        else
                                          BitVec.setWidth 64
                                            (-BitVec.setWidth 32 (Value.get 64 v[7]) &&&
                                              (7 : BitVec 32))) &&&
                                    (7 : BitVec 32))).toNat },
                      { width := 64,
                        bits :=
                          BitVec.setWidth 64
                            (BitVec.setWidth 32
                                (Value.get 64 v[2] -
                                  if
                                      (cmpSpec (Value.get 64 v[2])
                                            (BitVec.setWidth 64
                                              (-BitVec.setWidth 32 (Value.get 64 v[7]) &&&
                                                (7 : BitVec 32)))).CF =
                                        true then
                                    Value.get 64 v[2]
                                  else
                                    BitVec.setWidth 64
                                      (-BitVec.setWidth 32 (Value.get 64 v[7]) &&&
                                        (7 : BitVec 32))) &&&
                              (7 : BitVec 32)) },
                      v[9], v[10], v[11], v[12], v[13], v[14],
                      v[15], v[16], v[17], v[18], v[19], v[20],
                      v[21], v[22], v[23], v[24], v[25], v[26],
                      v[27], v[28], v[29], v[30], v[31], v[32],
                      v[33], v[34], v[35], v[36], v[37], v[38],
                      v[39], v[40], v[41], v[42], v[43], v[44],
                      v[45], v[46], v[47], v[48], v[49], v[50],
                      v[51], v[52], v[53], v[54]],
                  tag := some { width := 64, bits := memLoad mem₃ (Value.get 64 v[4]) 64 },
                  store := mem₃ }
            else Transfer.stuck
          else Transfer.stuck
        else Transfer.stuck
      else Transfer.stuck := by
  cfg_eval
  cfg_name_stores
  rfl

end Steps

end Fn.memset

end X86Proofs.UserProofs.Memset.Lifted
