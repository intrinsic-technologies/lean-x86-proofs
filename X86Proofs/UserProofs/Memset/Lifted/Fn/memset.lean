/- Frozen by tools/userproofs/userproofs.py from tools/lift/lift.py's lift (lean-x86-proofs ecb9714ca128); not regenerated. -/

import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Stos
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace X86Proofs.UserProofs.Memset.Lifted.Fn.memset

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM

def code : FuncCode where
  bytes := [0x49, 0x89, 0xD0, 0x48, 0x89, 0xFA, 0x40, 0x0F, 0xB6, 0xCE, 0x48, 0xB8, 0x01, 0x01, 0x01, 0x01,
    0x01, 0x01, 0x01, 0x01, 0x48, 0x0F, 0xAF, 0xC1, 0x89, 0xD1, 0xF7, 0xD9, 0x83, 0xE1, 0x07, 0x49,
    0x39, 0xC8, 0x49, 0x0F, 0x42, 0xC8, 0x49, 0x29, 0xC8, 0x4C, 0x89, 0xC6, 0x48, 0xC1, 0xEE, 0x03,
    0x41, 0x83, 0xE0, 0x07, 0xF3, 0xAA, 0x48, 0x89, 0xF1, 0xF3, 0x48, 0xAB, 0x4C, 0x89, 0xC1, 0xF3,
    0xAA, 0x48, 0x89, 0xD0, 0xC3]
  instrs := [(0x0, 3), (0x3, 3), (0x6, 4), (0xa, 10), (0x14, 4), (0x18, 2), (0x1a, 2), (0x1c, 3),
    (0x1f, 3), (0x22, 4), (0x26, 3), (0x29, 3), (0x2c, 4), (0x30, 4), (0x34, 2), (0x36, 3),
    (0x39, 3), (0x3c, 3), (0x3f, 2), (0x41, 3), (0x44, 1)]
  relocs := []
  links := []
  offsets := (.node 0x0 (.node 0x3 (.node 0xa (.node 0x1c (.node 0x36 .nil .nil) .nil) (.node 0x29
    (.node 0x41 .nil .nil) .nil)) (.node 0x18 (.node 0x22 (.node 0x3c .nil .nil) .nil)
    (.node 0x30 .nil .nil))) (.node 0x6 (.node 0x14 (.node 0x1f (.node 0x39 .nil .nil) .nil)
    (.node 0x2c (.node 0x44 .nil .nil) .nil)) (.node 0x1a (.node 0x26 (.node 0x3f .nil .nil) .nil)
    (.node 0x34 .nil .nil))))
  firsts := (.node 0x0 .nil .nil)

def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩

def counts_b0_1 : List Nat := [3]

def counts_b0 : List Nat := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2] ++ counts_b0_1

def countsTable : Table (List Nat) :=
  (.node counts_b0 .nil .nil)

def counts (b : Nat) : List Nat := countsTable.getD b []

def liveTable : NatTable :=
  (.node 0x6c00807fc0f2fc .nil .nil)

def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] def b0_1 (π : Placement) : Body Ram 96 :=
  .letOp (n := 96) (.out (π.pc code 20) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 97) (.out (π.pc code 20) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 98) (.exec (π.pc code 20) (RetPre (π.pc code 20)) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 94), (1, 92), (2, 57), (3, 3), (4, 97), (5, 5), (6, 79), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 99) (some ⟨96, by decide⟩)))))

@[cfg_block] def b0 (π : Placement) : Body Ram :=
  .letOp (n := 55) (.out (π.pc code 0) (movR64R64Effect (π.pc code 0) 8 2) (EffectPart.reads (.reg (.gpr 8)) [.gpr 2] []) (.reg (.gpr 8))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (movR64R64Effect (π.pc code 0) 8 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 2 7) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7] []) (.reg (.gpr 2))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 2 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 2) (movzxR32R8Effect (π.pc code 2) 4 1 6) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[6]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movzxR32R8Effect (π.pc code 2) 4 1 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 61) (.out (π.pc code 3) (movR64Imm64Effect (π.pc code 3) 0 0x101010101010101) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movR64Imm64Effect (π.pc code 3) 0 0x101010101010101) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 4) (imulR64R64Effect (π.pc code 4) 4 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1] []) (.reg (.gpr 0))) #v[61, 59]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (imulR64R64Effect (π.pc code 4) 4 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[61, 59]
    (.letOp (n := 65) (.out (π.pc code 5) (movR32R32Effect (π.pc code 5) 2 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[57]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movR32R32Effect (π.pc code 5) 2 1 2) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 67) (.out (π.pc code 6) (negR32Effect (π.pc code 6) 2 1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (negR32Effect (π.pc code 6) 2 1) (Reg.operands [.gpr 1] [])) #v[65]
    (.letOp (n := 69) (.out (π.pc code 7) (andR32Imm8Effect (π.pc code 7) 3 1 0x7) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[67]
    (.letOp (n := 70) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (andR32Imm8Effect (π.pc code 7) 3 1 0x7) (Reg.operands [.gpr 1] [])) #v[67]
    (.letOp (n := 71) (.out (π.pc code 8) (cmpR64R64Effect (π.pc code 8) 8 1) (EffectPart.reads (.flag .CF) [.gpr 8, .gpr 1] []) (.flag .CF)) #v[55, 69]
    (.letOp (n := 72) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (cmpR64R64Effect (π.pc code 8) 8 1) (Reg.operands [.gpr 8, .gpr 1] [])) #v[55, 69]
    (.letOp (n := 73) (.out (π.pc code 9) (atFlags (condHolds 2) (cmovR64R64Effect (π.pc code 9) 4 1 8)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF]) (.reg (.gpr 1))) #v[69, 55, 71]
    (.letOp (n := 74) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (atFlags (condHolds 2) (cmovR64R64Effect (π.pc code 9) 4 1 8)) (Reg.operands [.gpr 1, .gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF])) #v[69, 55, 71]
    (.letOp (n := 75) (.out (π.pc code 10) (subR64R64Effect (π.pc code 10) 8 1) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .gpr 1] []) (.reg (.gpr 8))) #v[55, 73]
    (.letOp (n := 76) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (subR64R64Effect (π.pc code 10) 8 1) (Reg.operands [.gpr 8, .gpr 1] [])) #v[55, 73]
    (.letOp (n := 77) (.out (π.pc code 11) (movR64R64Effect (π.pc code 11) 6 8) (EffectPart.reads (.reg (.gpr 6)) [.gpr 8] []) (.reg (.gpr 6))) #v[75]
    (.letOp (n := 78) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (movR64R64Effect (π.pc code 11) 6 8) (Reg.operands [.gpr 8] [])) #v[75]
    (.letOp (n := 79) (.out (π.pc code 12) (shrR64Effect (π.pc code 12) 4 6 3) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 6))) #v[77]
    (.letOp (n := 80) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (shrR64Effect (π.pc code 12) 4 6 3) (Reg.operands [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[77]
    (.letOp (n := 81) (.out (π.pc code 13) (andR32Imm8Effect (π.pc code 13) 4 8 0x7) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[75]
    (.letOp (n := 82) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (andR32Imm8Effect (π.pc code 13) 4 8 0x7) (Reg.operands [.gpr 8] [])) #v[75]
    (.letOp (n := 83) (.out (π.pc code 14) (repStosbEffect (π.pc code 14)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 7))) #v[63, 7, 73, 22]
    (.letOp (n := 84) (.exec (π.pc code 14) (RepPre (π.pc code 14) (RepStosbPre (π.pc code 14))) (repStosbEffect (π.pc code 14)) (Reg.operands [.gpr 0, .gpr 7, .gpr 1, .df] [])) #v[63, 7, 73, 22]
    (.letOp (n := 85) (.out (π.pc code 15) (movR64R64Effect (π.pc code 15) 1 6) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[79]
    (.letOp (n := 86) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR64R64Effect (π.pc code 15) 1 6) (Reg.operands [.gpr 6] [])) #v[79]
    (.letOp (n := 87) (.out (π.pc code 16) (repStosqEffect (π.pc code 16)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 7))) #v[63, 83, 85, 22]
    (.letOp (n := 88) (.exec (π.pc code 16) (RepPre (π.pc code 16) (RepStosqPre (π.pc code 16))) (repStosqEffect (π.pc code 16)) (Reg.operands [.gpr 0, .gpr 7, .gpr 1, .df] [])) #v[63, 83, 85, 22]
    (.letOp (n := 89) (.out (π.pc code 17) (movR64R64Effect (π.pc code 17) 1 8) (EffectPart.reads (.reg (.gpr 1)) [.gpr 8] []) (.reg (.gpr 1))) #v[81]
    (.letOp (n := 90) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (movR64R64Effect (π.pc code 17) 1 8) (Reg.operands [.gpr 8] [])) #v[81]
    (.letOp (n := 91) (.out (π.pc code 18) (repStosbEffect (π.pc code 18)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 7))) #v[63, 87, 89, 22]
    (.letOp (n := 92) (.out (π.pc code 18) (repStosbEffect (π.pc code 18)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 1))) #v[63, 87, 89, 22]
    (.letOp (n := 93) (.exec (π.pc code 18) (RepPre (π.pc code 18) (RepStosbPre (π.pc code 18))) (repStosbEffect (π.pc code 18)) (Reg.operands [.gpr 0, .gpr 7, .gpr 1, .df] [])) #v[63, 87, 89, 22]
    (.letOp (n := 94) (.out (π.pc code 19) (movR64R64Effect (π.pc code 19) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 95) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (movR64R64Effect (π.pc code 19) 0 2) (Reg.operands [.gpr 2] [])) #v[57]
    (b0_1 π)))))))))))))))))))))))))))))))))))))))))

def blockTable (π : Placement) : Table (Body Ram) :=
  (.node (b0 π) .nil .nil)

def ir (π : Placement) : Func Ram where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

def fn : LiftedFn Ram := ⟨"memset", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

abbrev block_0x10dd10 : Nat := 0

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 1 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 1 (by kernel_decide)

end X86Proofs.UserProofs.Memset.Lifted.Fn.memset
