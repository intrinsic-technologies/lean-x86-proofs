/- Frozen by tools/userproofs/userproofs.py from tools/lift/lift.py's lift (lean-x86-proofs 9f826d776ba8); not regenerated. -/

import X86Proofs.Lift.Eval
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Bswap
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Inc
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Or
import X86Proofs.Lift.Generated.Values.Pop
import X86Proofs.Lift.Generated.Values.Push
import X86Proofs.Lift.Generated.Values.Rep
import X86Proofs.Lift.Generated.Values.Shl
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Xor
import X86Proofs.UserProofs.Sha256Digest.Lifted.Fn.sha256Digest

namespace X86Proofs.UserProofs.Sha256Digest.Lifted

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM

namespace Fn.sha256Digest

section Steps

set_option maxHeartbeats 1600000 in
theorem b0_eval (cm : CodeMap) (mem : Ram) (π : Placement) (v : Values Value Reg.count) :
    Block.eval (dialect cm) (b0 π) v mem =
      let mem₁ :=
        memStore mem (Value.get 64 v[4] - (8 : BitVec 64)) (Value.get 64 v[15]);
      let mem₂ :=
        memStore mem₁ (Value.get 64 v[4] - (16 : BitVec 64)) (Value.get 64 v[14]);
      let mem₃ :=
        memStore mem₂ (Value.get 64 v[4] - (24 : BitVec 64)) (Value.get 64 v[13]);
      let mem₄ :=
        memStore mem₃ (Value.get 64 v[4] - (32 : BitVec 64)) (Value.get 64 v[12]);
      let mem₅ :=
        memStore mem₄ (Value.get 64 v[4] - (40 : BitVec 64)) (Value.get 64 v[3]);
      let mem₆ :=
        memStore mem₅ (Value.get 64 v[4] - (56 : BitVec 64))
          (6620516960021240235 : BitVec 64);
      let mem₇ :=
        memStore mem₆ (Value.get 64 v[4] - (64 : BitVec 64))
          (11170449402626986623 : BitVec 64);
      let mem₈ :=
        memStore mem₇ (Value.get 64 v[4] - (72 : BitVec 64))
          (11912009169889063794 : BitVec 64);
      let mem₉ :=
        memStore mem₈ (Value.get 64 v[4] - (80 : BitVec 64))
          (13503953895726638695 : BitVec 64);
      let mem₁₀ := memStore mem₉ (Value.get 64 v[4] - (48 : BitVec 64)) (0 : BitVec 64);
      let mem₁₁ := memStore mem₁₀ (Value.get 64 v[4] - (81 : BitVec 64)) (0 : BitVec 8);
      if
          StoreOk cm mem (Value.get 64 v[4] - (8 : BitVec 64)) 8 (π.pc code 0)
            2 then
        if
            StoreOk cm mem₁ (Value.get 64 v[4] - (16 : BitVec 64)) 8 (π.pc code 1)
              2 then
          if
              StoreOk cm mem₂ (Value.get 64 v[4] - (24 : BitVec 64)) 8 (π.pc code 2)
                2 then
            if
                StoreOk cm mem₃ (Value.get 64 v[4] - (32 : BitVec 64)) 8
                  (π.pc code 3) 2 then
              if
                  StoreOk cm mem₄ (Value.get 64 v[4] - (40 : BitVec 64)) 8
                    (π.pc code 4) 1 then
                if
                    StoreOk cm mem₅ (Value.get 64 v[4] - (56 : BitVec 64)) 8
                      (π.pc code 10) 8 then
                  if
                      StoreOk cm mem₆ (Value.get 64 v[4] - (64 : BitVec 64)) 8
                        (π.pc code 12) 8 then
                    if
                        StoreOk cm mem₇ (Value.get 64 v[4] - (72 : BitVec 64)) 8
                          (π.pc code 14) 8 then
                      if
                          StoreOk cm mem₈ (Value.get 64 v[4] - (80 : BitVec 64)) 8
                            (π.pc code 16) 8 then
                        if
                            StoreOk cm mem₉ (Value.get 64 v[4] - (48 : BitVec 64)) 8
                              (π.pc code 17) 12 then
                          if
                              StoreOk cm mem₁₀ (Value.get 64 v[4] - (81 : BitVec 64)) 1
                                (π.pc code 18) 8 then
                            if
                                (!((cmpSpec (Value.get 64 v[6]) (63 : BitVec 64)).CF ||
                                      (cmpSpec (Value.get 64 v[6]) (63 : BitVec 64)).ZF)) =
                                  true then
                              Transfer.jump
                                { label := Target.local 3,
                                  arguments :=
                                    #v[{ width := 64, bits := (13503953895726638695 : BitVec 64) },
                                      v[1], v[2],
                                      { width := 64, bits := Value.get 64 v[2] },
                                      { width := 64,
                                        bits := Value.get 64 v[4] - (312 : BitVec 64) },
                                      v[5], { width := 64, bits := Value.get 64 v[7] },
                                      v[7], v[8], v[9], v[10], v[11], v[12],
                                      v[13], { width := 64, bits := Value.get 64 v[6] },
                                      v[15],
                                      Value.ofBool
                                        (cmpSpec (Value.get 64 v[6]) (63 : BitVec 64)).CF,
                                      v[17], v[18],
                                      Value.ofBool
                                        (cmpSpec (Value.get 64 v[6]) (63 : BitVec 64)).ZF,
                                      v[20], v[21], v[22], v[23], v[24],
                                      v[25], v[26], v[27], v[28], v[29],
                                      v[30], v[31], v[32], v[33], v[34],
                                      v[35], v[36], v[37], v[38], v[39],
                                      v[40], v[41], v[42], v[43], v[44],
                                      v[45], v[46], v[47], v[48], v[49],
                                      v[50], v[51], v[52], v[53], v[54]],
                                  store := mem₁₁ }
                            else
                              Transfer.jump
                                { label := Target.local 1,
                                  arguments :=
                                    #v[{ width := 64, bits := (13503953895726638695 : BitVec 64) },
                                      v[1], v[2],
                                      { width := 64, bits := Value.get 64 v[2] },
                                      { width := 64,
                                        bits := Value.get 64 v[4] - (312 : BitVec 64) },
                                      v[5], { width := 64, bits := Value.get 64 v[7] },
                                      v[7], v[8], v[9], v[10], v[11], v[12],
                                      v[13], { width := 64, bits := Value.get 64 v[6] },
                                      v[15],
                                      Value.ofBool
                                        (cmpSpec (Value.get 64 v[6]) (63 : BitVec 64)).CF,
                                      v[17], v[18],
                                      Value.ofBool
                                        (cmpSpec (Value.get 64 v[6]) (63 : BitVec 64)).ZF,
                                      v[20], v[21], v[22], v[23], v[24],
                                      v[25], v[26], v[27], v[28], v[29],
                                      v[30], v[31], v[32], v[33], v[34],
                                      v[35], v[36], v[37], v[38], v[39],
                                      v[40], v[41], v[42], v[43], v[44],
                                      v[45], v[46], v[47], v[48], v[49],
                                      v[50], v[51], v[52], v[53], v[54]],
                                  store := mem₁₁ }
                          else Transfer.stuck
                        else Transfer.stuck
                      else Transfer.stuck
                    else Transfer.stuck
                  else Transfer.stuck
                else Transfer.stuck
              else Transfer.stuck
            else Transfer.stuck
          else Transfer.stuck
        else Transfer.stuck
      else Transfer.stuck := by
  cfg_eval
  cfg_name_stores
  rfl

set_option maxHeartbeats 1600000 in
theorem b1_eval (cm : CodeMap) (mem : Ram) (π : Placement) (v : Values Value Reg.count) :
    Block.eval (dialect cm) (b1 π) v mem =
      let mem₁ :=
        memStore mem (Value.get 64 v[4] - (8 : BitVec 64))
          (π.pc code 23 + (6 : BitVec 64));
      if
          memLoad mem
                (π.pc code 23 + (6 : BitVec 64) + BitVec.signExtend 64 (π.rel32 code 0))
                64 =
              π.sym "memcpy" ∧
            (StoreOk cm mem (Value.get 64 v[4] - (8 : BitVec 64)) 8 (π.pc code 23)
                  6 ∧
                (memLoad mem
                      (π.pc code 23 + (6 : BitVec 64) +
                        BitVec.signExtend 64 (π.rel32 code 0))
                      64).toNat <
                  2 ^ 32) ∧
              LoadOk mem
                (π.pc code 23 + (6 : BitVec 64) + BitVec.signExtend 64 (π.rel32 code 0))
                8 then
        Transfer.call
          { label := Target.fn "memcpy",
            arguments :=
              #v[v[0], v[1], { width := 64, bits := Value.get 64 v[14] },
                v[3], { width := 64, bits := Value.get 64 v[4] - (8 : BitVec 64) },
                v[5], v[6],
                { width := 64, bits := Value.get 64 v[4] + (168 : BitVec 64) },
                v[8], v[9], v[10], v[11], v[12], v[13], v[14],
                v[15], v[16], v[17], v[18], v[19], v[20], v[21],
                v[22], v[23], v[24], v[25], v[26], v[27], v[28],
                v[29], v[30], v[31], v[32], v[33], v[34], v[35],
                v[36], v[37], v[38], v[39], v[40], v[41], v[42],
                v[43], v[44], v[45], v[46], v[47], v[48], v[49],
                v[50], v[51], v[52], v[53], v[54]],
            store := mem₁ }
          { size := 0, target := Target.local 2, kept := #v[], arity := rfl,
            guard := some { width := 64, bits := π.pc code 24 } }
      else Transfer.stuck := by
  cfg_eval
  cfg_name_stores
  rfl

set_option maxHeartbeats 1600000 in
theorem b2_eval (cm : CodeMap) (mem : Ram) (π : Placement) (v : Values Value Reg.count) :
    Block.eval (dialect cm) (b2 π) v mem =
      let mem₁ :=
        memStore mem (Value.get 64 v[4] + (231 : BitVec 64))
          (BitVec.setWidth 8 (Value.get 64 v[14]));
      if
          StoreOk cm mem (Value.get 64 v[4] + (231 : BitVec 64)) 1 (π.pc code 24)
            8 then
        Transfer.jump
          { label := Target.local 5,
            arguments :=
              #v[v[0], v[1], v[2], v[3], v[4], v[5], v[6],
                v[7], v[8], v[9], v[10], v[11], v[12], v[13],
                v[14], v[15], v[16], v[17], v[18], v[19], v[20],
                v[21], v[22], v[23], v[24], v[25], v[26], v[27],
                v[28], v[29], v[30], v[31], v[32], v[33], v[34],
                v[35], v[36], v[37], v[38], v[39], v[40], v[41],
                v[42], v[43], v[44], v[45], v[46], v[47], v[48],
                v[49], v[50], v[51], v[52], v[53], v[54]],
            store := mem₁ }
      else Transfer.stuck := by
  cfg_eval
  cfg_name_stores
  rfl

set_option maxHeartbeats 1600000 in
theorem b3_eval (cm : CodeMap) (mem : Ram) (π : Placement) (v : Values Value Reg.count) :
    Block.eval (dialect cm) (b3 π) v mem =
      let mem₁ :=
        memStore mem (Value.get 64 v[4] + (264 : BitVec 64))
          (Value.get 64 v[14] >>> 6);
      let mem₂ := memStore mem₁ (Value.get 64 v[4] - (8 : BitVec 64)) (π.pc code 35);
      if
          StoreOk cm mem (Value.get 64 v[4] + (264 : BitVec 64)) 8 (π.pc code 33)
            8 then
        if
            StoreOk cm mem₁ (Value.get 64 v[4] - (8 : BitVec 64)) 8 (π.pc code 34)
              5 then
          Transfer.call
            { label := Target.fn "sha256Compress",
              arguments :=
                #v[v[0], v[1],
                  { width := 64, bits := Value.get 64 v[14] >>> 6 }, v[3],
                  { width := 64, bits := Value.get 64 v[4] - (8 : BitVec 64) },
                  v[5], v[6],
                  { width := 64, bits := Value.get 64 v[4] + (232 : BitVec 64) },
                  v[8], v[9], v[10], v[11], v[12], v[13],
                  { width := 64,
                    bits :=
                      BitVec.setWidth 64
                        (BitVec.setWidth 32 (Value.get 64 v[14]) &&& (63 : BitVec 32)) },
                  { width := 64,
                    bits :=
                      ((9223372036854775744 : BitVec 64) &&& Value.get 64 v[14]) +
                        Value.get 64 v[6] },
                  v[16], v[17], v[18], v[19], v[20], v[21], v[22],
                  v[23], v[24], v[25], v[26], v[27], v[28], v[29],
                  v[30], v[31], v[32], v[33], v[34], v[35], v[36],
                  v[37], v[38], v[39], v[40], v[41], v[42], v[43],
                  v[44], v[45], v[46], v[47], v[48], v[49], v[50],
                  v[51], v[52], v[53], v[54]],
              store := mem₂ }
            { size := 0, target := Target.local 4, kept := #v[], arity := rfl,
              guard := some { width := 64, bits := π.pc code 35 } }
        else Transfer.stuck
      else Transfer.stuck := by
  cfg_eval
  cfg_name_stores
  rfl

set_option maxHeartbeats 1600000 in
theorem b4_eval (cm : CodeMap) (mem : Ram) (π : Placement) (v : Values Value Reg.count) :
    Block.eval (dialect cm) (b4 π) v mem =
      let mem₁ :=
        memStore mem (Value.get 64 v[4] + (231 : BitVec 64))
          (BitVec.setWidth 8 (Value.get 64 v[14]));
      let mem₂ :=
        memStore mem₁ (Value.get 64 v[4] - (8 : BitVec 64))
          (π.pc code 39 + (6 : BitVec 64));
      if
          StoreOk cm mem (Value.get 64 v[4] + (231 : BitVec 64)) 1 (π.pc code 35)
            8 then
        if
            memLoad mem₁
                  (π.pc code 39 + (6 : BitVec 64) + BitVec.signExtend 64 (π.rel32 code 2))
                  64 =
                π.sym "memcpy" ∧
              (StoreOk cm mem₁ (Value.get 64 v[4] - (8 : BitVec 64)) 8
                    (π.pc code 39) 6 ∧
                  (memLoad mem₁
                        (π.pc code 39 + (6 : BitVec 64) +
                          BitVec.signExtend 64 (π.rel32 code 2))
                        64).toNat <
                    2 ^ 32) ∧
                LoadOk mem₁
                  (π.pc code 39 + (6 : BitVec 64) + BitVec.signExtend 64 (π.rel32 code 2))
                  8 then
          Transfer.call
            { label := Target.fn "memcpy",
              arguments :=
                #v[v[0], v[1], { width := 64, bits := Value.get 64 v[14] },
                  v[3],
                  { width := 64, bits := Value.get 64 v[4] - (8 : BitVec 64) },
                  v[5], { width := 64, bits := Value.get 64 v[15] },
                  { width := 64, bits := Value.get 64 v[4] + (168 : BitVec 64) },
                  v[8], v[9], v[10], v[11], v[12], v[13], v[14],
                  v[15], v[16], v[17], v[18], v[19], v[20], v[21],
                  v[22], v[23], v[24], v[25], v[26], v[27], v[28],
                  v[29], v[30], v[31], v[32], v[33], v[34], v[35],
                  v[36], v[37], v[38], v[39], v[40], v[41], v[42],
                  v[43], v[44], v[45], v[46], v[47], v[48], v[49],
                  v[50], v[51], v[52], v[53], v[54]],
              store := mem₂ }
            { size := 0, target := Target.local 5, kept := #v[], arity := rfl,
              guard := some { width := 64, bits := π.pc code 40 } }
        else Transfer.stuck
      else Transfer.stuck := by
  cfg_eval
  cfg_name_stores
  rfl

set_option maxHeartbeats 1600000 in
theorem b5_eval (cm : CodeMap) (mem : Ram) (π : Placement) (v : Values Value Reg.count) :
    Block.eval (dialect cm) (b5 π) v mem =
      let mem₁ :=
        memCopy mem (Value.get 64 v[4]) (Value.get 64 v[4] + (168 : BitVec 64))
          104;
      let mem₂ :=
        memStore mem₁
          (Value.get 64 v[4] +
            BitVec.setWidth 64
              (memLoad mem₁ (Value.get 64 v[4] + (63 : BitVec 64)) 8))
          (128 : BitVec 8);
      let mem₃ :=
        memStore mem₂ (Value.get 64 v[4] - (8 : BitVec 64))
          (π.pc code 54 + (6 : BitVec 64));
      if
          False ∨
            RepMovsOk cm mem (Value.get 1 v[22])
              (Value.get 64 v[4] + (168 : BitVec 64)) (Value.get 64 v[4])
              (13 : BitVec 64) 8 (π.pc code 43) 3 then
        if LoadOk mem₁ (Value.get 64 v[4] + (63 : BitVec 64)) 1 then
          if LoadOk mem₁ (Value.get 64 v[4] + (96 : BitVec 64)) 8 then
            if
                StoreOk cm mem₁
                  (Value.get 64 v[4] +
                    BitVec.setWidth 64
                      (memLoad mem₁ (Value.get 64 v[4] + (63 : BitVec 64)) 8))
                  1 (π.pc code 49) 5 then
              if
                  memLoad mem₂
                        (π.pc code 54 + (6 : BitVec 64) +
                          BitVec.signExtend 64 (π.rel32 code 3))
                        64 =
                      π.sym "memset" ∧
                    (StoreOk cm mem₂ (Value.get 64 v[4] - (8 : BitVec 64)) 8
                          (π.pc code 54) 6 ∧
                        (memLoad mem₂
                              (π.pc code 54 + (6 : BitVec 64) +
                                BitVec.signExtend 64 (π.rel32 code 3))
                              64).toNat <
                          2 ^ 32) ∧
                      LoadOk mem₂
                        (π.pc code 54 + (6 : BitVec 64) +
                          BitVec.signExtend 64 (π.rel32 code 3))
                        8 then
                Transfer.call
                  { label := Target.fn "memset",
                    arguments :=
                      #v[v[0], { width := 64, bits := (0 : BitVec 64) },
                        { width := 64,
                          bits :=
                            BitVec.setWidth 64
                                (memLoad mem₁ (Value.get 64 v[4] + (63 : BitVec 64)) 8) ^^^
                              (63 : BitVec 64) },
                        v[3],
                        { width := 64, bits := Value.get 64 v[4] - (8 : BitVec 64) },
                        v[5], { width := 64, bits := (0 : BitVec 64) },
                        { width := 64,
                          bits :=
                            Value.get 64 v[4] +
                                BitVec.setWidth 64
                                  (memLoad mem₁ (Value.get 64 v[4] + (63 : BitVec 64)) 8) +
                              (1 : BitVec 64) },
                        v[8], v[9], v[10], v[11],
                        { width := 64,
                          bits :=
                            BitVec.setWidth 64
                              (memLoad mem₁ (Value.get 64 v[4] + (63 : BitVec 64)) 8) },
                        { width := 64,
                          bits := memLoad mem₁ (Value.get 64 v[4] + (96 : BitVec 64)) 64 },
                        { width := 64, bits := Value.get 64 v[4] + (64 : BitVec 64) },
                        { width := 64,
                          bits :=
                            BitVec.setWidth 64
                                (memLoad mem₁ (Value.get 64 v[4] + (63 : BitVec 64)) 8) ^^^
                              (63 : BitVec 64) },
                        v[16], v[17], v[18], v[19], v[20], v[21],
                        v[22], v[23], v[24], v[25], v[26], v[27],
                        v[28], v[29], v[30], v[31], v[32], v[33],
                        v[34], v[35], v[36], v[37], v[38], v[39],
                        v[40], v[41], v[42], v[43], v[44], v[45],
                        v[46], v[47], v[48], v[49], v[50], v[51],
                        v[52], v[53], v[54]],
                    store := mem₃ }
                  { size := 0, target := Target.local 6, kept := #v[], arity := rfl,
                    guard := some { width := 64, bits := π.pc code 55 } }
              else Transfer.stuck
            else Transfer.stuck
          else Transfer.stuck
        else Transfer.stuck
      else Transfer.stuck := by
  cfg_eval
  cfg_name_stores
  rfl

set_option maxHeartbeats 1600000 in
theorem b6_eval (cm : CodeMap) (mem : Ram) (π : Placement) (v : Values Value Reg.count) :
    Block.eval (dialect cm) (b6 π) v mem =
      if
          (!((cmpSpec (Value.get 64 v[15]) (7 : BitVec 64)).CF ||
                (cmpSpec (Value.get 64 v[15]) (7 : BitVec 64)).ZF)) =
            true then
        Transfer.jump
          { label := Target.local 9,
            arguments :=
              #v[v[0], v[1], v[2], v[3], v[4], v[5], v[6],
                v[7], v[8], v[9], v[10], v[11], v[12], v[13],
                v[14], v[15],
                Value.ofBool (cmpSpec (Value.get 64 v[15]) (7 : BitVec 64)).CF, v[17],
                v[18], Value.ofBool (cmpSpec (Value.get 64 v[15]) (7 : BitVec 64)).ZF,
                v[20], v[21], v[22], v[23], v[24], v[25], v[26],
                v[27], v[28], v[29], v[30], v[31], v[32], v[33],
                v[34], v[35], v[36], v[37], v[38], v[39], v[40],
                v[41], v[42], v[43], v[44], v[45], v[46], v[47],
                v[48], v[49], v[50], v[51], v[52], v[53], v[54]],
            store := mem }
      else
        Transfer.jump
          { label := Target.local 7,
            arguments :=
              #v[v[0], v[1], v[2], v[3], v[4], v[5], v[6],
                v[7], v[8], v[9], v[10], v[11], v[12], v[13],
                v[14], v[15],
                Value.ofBool (cmpSpec (Value.get 64 v[15]) (7 : BitVec 64)).CF, v[17],
                v[18], Value.ofBool (cmpSpec (Value.get 64 v[15]) (7 : BitVec 64)).ZF,
                v[20], v[21], v[22], v[23], v[24], v[25], v[26],
                v[27], v[28], v[29], v[30], v[31], v[32], v[33],
                v[34], v[35], v[36], v[37], v[38], v[39], v[40],
                v[41], v[42], v[43], v[44], v[45], v[46], v[47],
                v[48], v[49], v[50], v[51], v[52], v[53], v[54]],
            store := mem } := by
  cfg_eval
  cfg_name_stores
  rfl

set_option maxHeartbeats 1600000 in
theorem b7_eval (cm : CodeMap) (mem : Ram) (π : Placement) (v : Values Value Reg.count) :
    Block.eval (dialect cm) (b7 π) v mem =
      let mem₁ :=
        memStore mem (Value.get 64 v[4] + (160 : BitVec 64))
          (memLoad mem (Value.get 64 v[4] + (56 : BitVec 64)) 64);
      let mem₂ :=
        memStore mem₁ (Value.get 64 v[4] + (152 : BitVec 64))
          (memLoad mem₁ (Value.get 64 v[4] + (48 : BitVec 64)) 64);
      let mem₃ :=
        memStore mem₂ (Value.get 64 v[4] + (144 : BitVec 64))
          (memLoad mem₂ (Value.get 64 v[4] + (40 : BitVec 64)) 64);
      let mem₄ :=
        memStore mem₃ (Value.get 64 v[4] + (136 : BitVec 64))
          (memLoad mem₃ (Value.get 64 v[4] + (32 : BitVec 64)) 64);
      let mem₅ :=
        memStore mem₄ (Value.get 64 v[4] + (128 : BitVec 64))
          (memLoad mem₄ (Value.get 64 v[4] + (24 : BitVec 64)) 64);
      let mem₆ :=
        memStore mem₅ (Value.get 64 v[4] + (120 : BitVec 64))
          (memLoad mem₅ (Value.get 64 v[4] + (16 : BitVec 64)) 64);
      let mem₇ :=
        memStore mem₆ (Value.get 64 v[4] + (112 : BitVec 64))
          (memLoad mem₆ (Value.get 64 v[4] + (8 : BitVec 64)) 64);
      let mem₈ :=
        memStore mem₇ (Value.get 64 v[4] + (104 : BitVec 64))
          (memLoad mem₆ (Value.get 64 v[4]) 64);
      let mem₉ := memStore mem₈ (Value.get 64 v[4] - (8 : BitVec 64)) (π.pc code 77);
      if LoadOk mem (Value.get 64 v[4] + (56 : BitVec 64)) 8 then
        if
            StoreOk cm mem (Value.get 64 v[4] + (160 : BitVec 64)) 8 (π.pc code 58)
              8 then
          if LoadOk mem₁ (Value.get 64 v[4] + (48 : BitVec 64)) 8 then
            if
                StoreOk cm mem₁ (Value.get 64 v[4] + (152 : BitVec 64)) 8
                  (π.pc code 60) 8 then
              if LoadOk mem₂ (Value.get 64 v[4] + (40 : BitVec 64)) 8 then
                if
                    StoreOk cm mem₂ (Value.get 64 v[4] + (144 : BitVec 64)) 8
                      (π.pc code 62) 8 then
                  if LoadOk mem₃ (Value.get 64 v[4] + (32 : BitVec 64)) 8 then
                    if
                        StoreOk cm mem₃ (Value.get 64 v[4] + (136 : BitVec 64)) 8
                          (π.pc code 64) 8 then
                      if LoadOk mem₄ (Value.get 64 v[4] + (24 : BitVec 64)) 8 then
                        if
                            StoreOk cm mem₄ (Value.get 64 v[4] + (128 : BitVec 64)) 8
                              (π.pc code 66) 8 then
                          if LoadOk mem₅ (Value.get 64 v[4] + (16 : BitVec 64)) 8 then
                            if
                                StoreOk cm mem₅ (Value.get 64 v[4] + (120 : BitVec 64)) 8
                                  (π.pc code 68) 5 then
                              if LoadOk mem₆ (Value.get 64 v[4]) 8 then
                                if LoadOk mem₆ (Value.get 64 v[4] + (8 : BitVec 64)) 8 then
                                  if
                                      StoreOk cm mem₆ (Value.get 64 v[4] + (112 : BitVec 64))
                                        8 (π.pc code 71) 5 then
                                    if
                                        StoreOk cm mem₇ (Value.get 64 v[4] + (104 : BitVec 64))
                                          8 (π.pc code 72) 5 then
                                      if
                                          StoreOk cm mem₈ (Value.get 64 v[4] - (8 : BitVec 64))
                                            8 (π.pc code 76) 5 then
                                        Transfer.call
                                          { label := Target.fn "sha256Compress",
                                            arguments :=
                                              #v[{ width := 64,
                                                   bits := memLoad mem₆ (Value.get 64 v[4]) 64 },
                                                { width := 64,
                                                  bits :=
                                                    memLoad mem₆
                                                      (Value.get 64 v[4] + (8 : BitVec 64))
                                                      64 },
                                                { width := 64, bits := (1 : BitVec 64) }, v[3],
                                                { width := 64,
                                                  bits := Value.get 64 v[4] - (8 : BitVec 64) },
                                                v[5],
                                                { width := 64,
                                                  bits := Value.get 64 v[4] + (104 : BitVec 64) },
                                                { width := 64, bits := Value.get 64 v[14] },
                                                v[8], v[9], v[10], v[11], v[12],
                                                v[13], v[14], v[15], v[16], v[17],
                                                v[18], v[19], v[20], v[21], v[22],
                                                v[23], v[24], v[25], v[26], v[27],
                                                v[28], v[29], v[30], v[31], v[32],
                                                v[33], v[34], v[35], v[36], v[37],
                                                v[38], v[39], v[40], v[41], v[42],
                                                v[43], v[44], v[45], v[46], v[47],
                                                v[48], v[49], v[50], v[51], v[52],
                                                v[53], v[54]],
                                            store := mem₉ }
                                          { size := 0, target := Target.local 8, kept := #v[], arity := rfl,
                                            guard := some { width := 64, bits := π.pc code 77 } }
                                      else Transfer.stuck
                                    else Transfer.stuck
                                  else Transfer.stuck
                                else Transfer.stuck
                              else Transfer.stuck
                            else Transfer.stuck
                          else Transfer.stuck
                        else Transfer.stuck
                      else Transfer.stuck
                    else Transfer.stuck
                  else Transfer.stuck
                else Transfer.stuck
              else Transfer.stuck
            else Transfer.stuck
          else Transfer.stuck
        else Transfer.stuck
      else Transfer.stuck := by
  cfg_eval
  cfg_name_stores
  rfl

set_option maxHeartbeats 1600000 in
theorem b8_eval (cm : CodeMap) (mem : Ram) (π : Placement) (v : Values Value Reg.count) :
    Block.eval (dialect cm) (b8 π) v mem =
      let mem₁ := memStore mem (Value.get 64 v[4]) (0 : BitVec 64);
      let mem₂ := memStore mem₁ (Value.get 64 v[4] + (8 : BitVec 64)) (0 : BitVec 64);
      let mem₃ := memStore mem₂ (Value.get 64 v[4] + (16 : BitVec 64)) (0 : BitVec 64);
      let mem₄ := memStore mem₃ (Value.get 64 v[4] + (24 : BitVec 64)) (0 : BitVec 64);
      let mem₅ := memStore mem₄ (Value.get 64 v[4] + (32 : BitVec 64)) (0 : BitVec 64);
      let mem₆ := memStore mem₅ (Value.get 64 v[4] + (40 : BitVec 64)) (0 : BitVec 64);
      let mem₇ := memStore mem₆ (Value.get 64 v[4] + (48 : BitVec 64)) (0 : BitVec 64);
      if StoreOk cm mem (Value.get 64 v[4]) 8 (π.pc code 77) 8 then
        if
            StoreOk cm mem₁ (Value.get 64 v[4] + (8 : BitVec 64)) 8 (π.pc code 78)
              9 then
          if
              StoreOk cm mem₂ (Value.get 64 v[4] + (16 : BitVec 64)) 8
                (π.pc code 79) 9 then
            if
                StoreOk cm mem₃ (Value.get 64 v[4] + (24 : BitVec 64)) 8
                  (π.pc code 80) 9 then
              if
                  StoreOk cm mem₄ (Value.get 64 v[4] + (32 : BitVec 64)) 8
                    (π.pc code 81) 9 then
                if
                    StoreOk cm mem₅ (Value.get 64 v[4] + (40 : BitVec 64)) 8
                      (π.pc code 82) 9 then
                  if
                      StoreOk cm mem₆ (Value.get 64 v[4] + (48 : BitVec 64)) 8
                        (π.pc code 83) 9 then
                    Transfer.jump
                      { label := Target.local 9,
                        arguments :=
                          #v[v[0], v[1], v[2], v[3], v[4], v[5],
                            v[6], v[7], v[8], v[9], v[10], v[11],
                            v[12], v[13], v[14], v[15], v[16], v[17],
                            v[18], v[19], v[20], v[21], v[22], v[23],
                            v[24], v[25], v[26], v[27], v[28], v[29],
                            v[30], v[31], v[32], v[33], v[34], v[35],
                            v[36], v[37], v[38], v[39], v[40], v[41],
                            v[42], v[43], v[44], v[45], v[46], v[47],
                            v[48], v[49], v[50], v[51], v[52], v[53],
                            v[54]],
                        store := mem₇ }
                  else Transfer.stuck
                else Transfer.stuck
              else Transfer.stuck
            else Transfer.stuck
          else Transfer.stuck
        else Transfer.stuck
      else Transfer.stuck := by
  cfg_eval
  cfg_name_stores
  rfl

set_option maxHeartbeats 1600000 in
theorem b9_eval (cm : CodeMap) (mem : Ram) (π : Placement) (v : Values Value Reg.count) :
    Block.eval (dialect cm) (b9 π) v mem =
      let mem₁ :=
        memStore mem (Value.get 64 v[4] + (56 : BitVec 64))
          (bswapSpec
            (BitVec.setWidth 64 (BitVec.setWidth 32 (Value.get 64 v[12]) <<< 3) |||
              Value.get 64 v[13] <<< 9));
      let mem₂ :=
        memStore mem₁ (Value.get 64 v[4] + (160 : BitVec 64))
          (bswapSpec
            (BitVec.setWidth 64 (BitVec.setWidth 32 (Value.get 64 v[12]) <<< 3) |||
              Value.get 64 v[13] <<< 9));
      let mem₃ :=
        memStore mem₂ (Value.get 64 v[4] + (152 : BitVec 64))
          (memLoad mem₂ (Value.get 64 v[4] + (48 : BitVec 64)) 64);
      let mem₄ :=
        memStore mem₃ (Value.get 64 v[4] + (144 : BitVec 64))
          (memLoad mem₃ (Value.get 64 v[4] + (40 : BitVec 64)) 64);
      let mem₅ :=
        memStore mem₄ (Value.get 64 v[4] + (136 : BitVec 64))
          (memLoad mem₄ (Value.get 64 v[4] + (32 : BitVec 64)) 64);
      let mem₆ :=
        memStore mem₅ (Value.get 64 v[4] + (128 : BitVec 64))
          (memLoad mem₅ (Value.get 64 v[4] + (24 : BitVec 64)) 64);
      let mem₇ :=
        memStore mem₆ (Value.get 64 v[4] + (120 : BitVec 64))
          (memLoad mem₆ (Value.get 64 v[4] + (16 : BitVec 64)) 64);
      let mem₈ :=
        memStore mem₇ (Value.get 64 v[4] + (112 : BitVec 64))
          (memLoad mem₇ (Value.get 64 v[4] + (8 : BitVec 64)) 64);
      let mem₉ :=
        memStore mem₈ (Value.get 64 v[4] + (104 : BitVec 64))
          (memLoad mem₇ (Value.get 64 v[4]) 64);
      let mem₁₀ := memStore mem₉ (Value.get 64 v[4] - (8 : BitVec 64)) (π.pc code 108);
      if
          StoreOk cm mem (Value.get 64 v[4] + (56 : BitVec 64)) 8 (π.pc code 88)
            5 then
        if
            StoreOk cm mem₁ (Value.get 64 v[4] + (160 : BitVec 64)) 8 (π.pc code 89)
              8 then
          if LoadOk mem₂ (Value.get 64 v[4] + (48 : BitVec 64)) 8 then
            if
                StoreOk cm mem₂ (Value.get 64 v[4] + (152 : BitVec 64)) 8
                  (π.pc code 91) 8 then
              if LoadOk mem₃ (Value.get 64 v[4] + (40 : BitVec 64)) 8 then
                if
                    StoreOk cm mem₃ (Value.get 64 v[4] + (144 : BitVec 64)) 8
                      (π.pc code 93) 8 then
                  if LoadOk mem₄ (Value.get 64 v[4] + (32 : BitVec 64)) 8 then
                    if
                        StoreOk cm mem₄ (Value.get 64 v[4] + (136 : BitVec 64)) 8
                          (π.pc code 95) 8 then
                      if LoadOk mem₅ (Value.get 64 v[4] + (24 : BitVec 64)) 8 then
                        if
                            StoreOk cm mem₅ (Value.get 64 v[4] + (128 : BitVec 64)) 8
                              (π.pc code 97) 8 then
                          if LoadOk mem₆ (Value.get 64 v[4] + (16 : BitVec 64)) 8 then
                            if
                                StoreOk cm mem₆ (Value.get 64 v[4] + (120 : BitVec 64)) 8
                                  (π.pc code 99) 5 then
                              if LoadOk mem₇ (Value.get 64 v[4]) 8 then
                                if LoadOk mem₇ (Value.get 64 v[4] + (8 : BitVec 64)) 8 then
                                  if
                                      StoreOk cm mem₇ (Value.get 64 v[4] + (112 : BitVec 64))
                                        8 (π.pc code 102) 5 then
                                    if
                                        StoreOk cm mem₈ (Value.get 64 v[4] + (104 : BitVec 64))
                                          8 (π.pc code 103) 5 then
                                      if
                                          StoreOk cm mem₉ (Value.get 64 v[4] - (8 : BitVec 64))
                                            8 (π.pc code 107) 5 then
                                        Transfer.call
                                          { label := Target.fn "sha256Compress",
                                            arguments :=
                                              #v[{ width := 64,
                                                   bits := memLoad mem₇ (Value.get 64 v[4]) 64 },
                                                { width := 64,
                                                  bits :=
                                                    memLoad mem₇
                                                      (Value.get 64 v[4] + (8 : BitVec 64))
                                                      64 },
                                                { width := 64, bits := (1 : BitVec 64) }, v[3],
                                                { width := 64,
                                                  bits := Value.get 64 v[4] - (8 : BitVec 64) },
                                                v[5],
                                                { width := 64,
                                                  bits := Value.get 64 v[4] + (104 : BitVec 64) },
                                                { width := 64, bits := Value.get 64 v[14] },
                                                v[8], v[9], v[10], v[11],
                                                { width := 64,
                                                  bits :=
                                                    bswapSpec
                                                      (BitVec.setWidth 64
                                                          (BitVec.setWidth 32
                                                              (Value.get 64 v[12]) <<<
                                                            3) |||
                                                        Value.get 64 v[13] <<< 9) },
                                                { width := 64,
                                                  bits := Value.get 64 v[13] <<< 9 },
                                                v[14], v[15], v[16], v[17], v[18],
                                                v[19], v[20], v[21], v[22], v[23],
                                                v[24], v[25], v[26], v[27], v[28],
                                                v[29], v[30], v[31], v[32], v[33],
                                                v[34], v[35], v[36], v[37], v[38],
                                                v[39], v[40], v[41], v[42], v[43],
                                                v[44], v[45], v[46], v[47], v[48],
                                                v[49], v[50], v[51], v[52], v[53],
                                                v[54]],
                                            store := mem₁₀ }
                                          { size := 0, target := Target.local 10, kept := #v[], arity := rfl,
                                            guard := some { width := 64, bits := π.pc code 108 } }
                                      else Transfer.stuck
                                    else Transfer.stuck
                                  else Transfer.stuck
                                else Transfer.stuck
                              else Transfer.stuck
                            else Transfer.stuck
                          else Transfer.stuck
                        else Transfer.stuck
                      else Transfer.stuck
                    else Transfer.stuck
                  else Transfer.stuck
                else Transfer.stuck
              else Transfer.stuck
            else Transfer.stuck
          else Transfer.stuck
        else Transfer.stuck
      else Transfer.stuck := by
  cfg_eval
  cfg_name_stores
  rfl

set_option maxHeartbeats 1600000 in
theorem b10_eval (cm : CodeMap) (mem : Ram) (π : Placement) (v : Values Value Reg.count) :
    Block.eval (dialect cm) (b10 π) v mem =
      let mem₁ :=
        memStore mem (Value.get 64 v[3])
          (bswapSpec (memLoad mem (Value.get 64 v[4] + (64 : BitVec 64)) 32));
      let mem₂ :=
        memStore mem₁ (Value.get 64 v[3] + (4 : BitVec 64))
          (bswapSpec (memLoad mem (Value.get 64 v[4] + (68 : BitVec 64)) 32));
      let mem₃ :=
        memStore mem₂ (Value.get 64 v[3] + (8 : BitVec 64))
          (bswapSpec (memLoad mem (Value.get 64 v[4] + (72 : BitVec 64)) 32));
      let mem₄ :=
        memStore mem₃ (Value.get 64 v[3] + (12 : BitVec 64))
          (bswapSpec (memLoad mem (Value.get 64 v[4] + (76 : BitVec 64)) 32));
      let mem₅ :=
        memStore mem₄ (Value.get 64 v[3] + (16 : BitVec 64))
          (bswapSpec (memLoad mem (Value.get 64 v[4] + (80 : BitVec 64)) 32));
      let mem₆ :=
        memStore mem₅ (Value.get 64 v[3] + (20 : BitVec 64))
          (bswapSpec (memLoad mem (Value.get 64 v[4] + (84 : BitVec 64)) 32));
      let mem₇ :=
        memStore mem₆ (Value.get 64 v[3] + (24 : BitVec 64))
          (bswapSpec (memLoad mem (Value.get 64 v[4] + (88 : BitVec 64)) 32));
      let mem₈ :=
        memStore mem₇ (Value.get 64 v[3] + (28 : BitVec 64))
          (bswapSpec (memLoad mem (Value.get 64 v[4] + (92 : BitVec 64)) 32));
      if LoadOk mem (Value.get 64 v[4] + (64 : BitVec 64)) 4 then
        if LoadOk mem (Value.get 64 v[4] + (68 : BitVec 64)) 4 then
          if LoadOk mem (Value.get 64 v[4] + (72 : BitVec 64)) 4 then
            if LoadOk mem (Value.get 64 v[4] + (76 : BitVec 64)) 4 then
              if LoadOk mem (Value.get 64 v[4] + (80 : BitVec 64)) 4 then
                if LoadOk mem (Value.get 64 v[4] + (84 : BitVec 64)) 4 then
                  if LoadOk mem (Value.get 64 v[4] + (88 : BitVec 64)) 4 then
                    if LoadOk mem (Value.get 64 v[4] + (92 : BitVec 64)) 4 then
                      if StoreOk cm mem (Value.get 64 v[3]) 4 (π.pc code 124) 2 then
                        if
                            StoreOk cm mem₁ (Value.get 64 v[3] + (4 : BitVec 64)) 4
                              (π.pc code 125) 3 then
                          if
                              StoreOk cm mem₂ (Value.get 64 v[3] + (8 : BitVec 64)) 4
                                (π.pc code 126) 3 then
                            if
                                StoreOk cm mem₃ (Value.get 64 v[3] + (12 : BitVec 64)) 4
                                  (π.pc code 127) 3 then
                              if
                                  StoreOk cm mem₄ (Value.get 64 v[3] + (16 : BitVec 64)) 4
                                    (π.pc code 128) 3 then
                                if
                                    StoreOk cm mem₅ (Value.get 64 v[3] + (20 : BitVec 64)) 4
                                      (π.pc code 129) 4 then
                                  if
                                      StoreOk cm mem₆ (Value.get 64 v[3] + (24 : BitVec 64))
                                        4 (π.pc code 130) 4 then
                                    if
                                        StoreOk cm mem₇ (Value.get 64 v[3] + (28 : BitVec 64))
                                          4 (π.pc code 131) 4 then
                                      if
                                          LoadOk mem₈ (Value.get 64 v[4] + (272 : BitVec 64))
                                            8 then
                                        if
                                            LoadOk mem₈ (Value.get 64 v[4] + (280 : BitVec 64))
                                              8 then
                                          if
                                              LoadOk mem₈ (Value.get 64 v[4] + (288 : BitVec 64))
                                                8 then
                                            if
                                                LoadOk mem₈ (Value.get 64 v[4] + (296 : BitVec 64))
                                                  8 then
                                              if
                                                  LoadOk mem₈
                                                    (Value.get 64 v[4] + (304 : BitVec 64))
                                                    8 then
                                                if
                                                    LoadOk mem₈
                                                        (Value.get 64 v[4] + (312 : BitVec 64))
                                                        8 ∧
                                                      (memLoad mem₈
                                                            (Value.get 64 v[4] + (312 : BitVec 64))
                                                            64).toNat <
                                                        2 ^ 32 then
                                                  Transfer.returned
                                                    {
                                                      values :=
                                                        #v[{ width := 64,
                                                             bits :=
                                                               BitVec.setWidth 64
                                                                 (bswapSpec
                                                                   (memLoad mem
                                                                     (Value.get 64 v[4] +
                                                                       (64 : BitVec 64))
                                                                     32)) },
                                                          { width := 64,
                                                            bits :=
                                                              BitVec.setWidth 64
                                                                (bswapSpec
                                                                  (memLoad mem
                                                                    (Value.get 64 v[4] +
                                                                      (68 : BitVec 64))
                                                                    32)) },
                                                          { width := 64,
                                                            bits :=
                                                              BitVec.setWidth 64
                                                                (bswapSpec
                                                                  (memLoad mem
                                                                    (Value.get 64 v[4] +
                                                                      (72 : BitVec 64))
                                                                    32)) },
                                                          { width := 64,
                                                            bits :=
                                                              memLoad mem₈
                                                                (Value.get 64 v[4] +
                                                                  (272 : BitVec 64))
                                                                64 },
                                                          { width := 64,
                                                            bits :=
                                                              Value.get 64 v[4] +
                                                                (320 : BitVec 64) },
                                                          v[5],
                                                          { width := 64,
                                                            bits :=
                                                              BitVec.setWidth 64
                                                                (bswapSpec
                                                                  (memLoad mem
                                                                    (Value.get 64 v[4] +
                                                                      (76 : BitVec 64))
                                                                    32)) },
                                                          { width := 64,
                                                            bits :=
                                                              BitVec.setWidth 64
                                                                (bswapSpec
                                                                  (memLoad mem
                                                                    (Value.get 64 v[4] +
                                                                      (80 : BitVec 64))
                                                                    32)) },
                                                          { width := 64,
                                                            bits :=
                                                              BitVec.setWidth 64
                                                                (bswapSpec
                                                                  (memLoad mem
                                                                    (Value.get 64 v[4] +
                                                                      (84 : BitVec 64))
                                                                    32)) },
                                                          { width := 64,
                                                            bits :=
                                                              BitVec.setWidth 64
                                                                (bswapSpec
                                                                  (memLoad mem
                                                                    (Value.get 64 v[4] +
                                                                      (88 : BitVec 64))
                                                                    32)) },
                                                          { width := 64,
                                                            bits :=
                                                              BitVec.setWidth 64
                                                                (bswapSpec
                                                                  (memLoad mem
                                                                    (Value.get 64 v[4] +
                                                                      (92 : BitVec 64))
                                                                    32)) },
                                                          v[11],
                                                          { width := 64,
                                                            bits :=
                                                              memLoad mem₈
                                                                (Value.get 64 v[4] +
                                                                  (280 : BitVec 64))
                                                                64 },
                                                          { width := 64,
                                                            bits :=
                                                              memLoad mem₈
                                                                (Value.get 64 v[4] +
                                                                  (288 : BitVec 64))
                                                                64 },
                                                          { width := 64,
                                                            bits :=
                                                              memLoad mem₈
                                                                (Value.get 64 v[4] +
                                                                  (296 : BitVec 64))
                                                                64 },
                                                          { width := 64,
                                                            bits :=
                                                              memLoad mem₈
                                                                (Value.get 64 v[4] +
                                                                  (304 : BitVec 64))
                                                                64 },
                                                          v[16], v[17], v[18], v[19],
                                                          v[20], v[21], v[22], v[23],
                                                          v[24], v[25], v[26], v[27],
                                                          v[28], v[29], v[30], v[31],
                                                          v[32], v[33], v[34], v[35],
                                                          v[36], v[37], v[38], v[39],
                                                          v[40], v[41], v[42], v[43],
                                                          v[44], v[45], v[46], v[47],
                                                          v[48], v[49], v[50], v[51],
                                                          v[52], v[53], v[54]],
                                                      tag :=
                                                        some
                                                          { width := 64,
                                                            bits :=
                                                              memLoad mem₈
                                                                (Value.get 64 v[4] +
                                                                  (312 : BitVec 64))
                                                                64 },
                                                      store := mem₈ }
                                                else Transfer.stuck
                                              else Transfer.stuck
                                            else Transfer.stuck
                                          else Transfer.stuck
                                        else Transfer.stuck
                                      else Transfer.stuck
                                    else Transfer.stuck
                                  else Transfer.stuck
                                else Transfer.stuck
                              else Transfer.stuck
                            else Transfer.stuck
                          else Transfer.stuck
                        else Transfer.stuck
                      else Transfer.stuck
                    else Transfer.stuck
                  else Transfer.stuck
                else Transfer.stuck
              else Transfer.stuck
            else Transfer.stuck
          else Transfer.stuck
        else Transfer.stuck
      else Transfer.stuck := by
  cfg_eval
  cfg_name_stores
  rfl

end Steps

end Fn.sha256Digest

end X86Proofs.UserProofs.Sha256Digest.Lifted
