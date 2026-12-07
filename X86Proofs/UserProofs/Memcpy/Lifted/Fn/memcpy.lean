/- Frozen by tools/userproofs/userproofs.py from tools/lift/lift.py's lift (lean-x86-proofs ecb9714ca128); not regenerated. -/

import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Movs
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Rep
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace X86Proofs.UserProofs.Memcpy.Lifted.Fn.memcpy

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM

def code : FuncCode where
  bytes := [0x48, 0x89, 0xF8, 0x41, 0x89, 0xC0, 0x41, 0xF7, 0xD8, 0x41, 0x83, 0xE0, 0x07, 0x4C, 0x39, 0xC2,
    0x4C, 0x0F, 0x42, 0xC2, 0x4C, 0x89, 0xC1, 0xF3, 0xA4, 0x4C, 0x29, 0xC2, 0x48, 0x89, 0xD1, 0x48,
    0xC1, 0xE9, 0x03, 0xF3, 0x48, 0xA5, 0x83, 0xE2, 0x07, 0x48, 0x89, 0xD1, 0xF3, 0xA4, 0xC3]
  instrs := [(0x0, 3), (0x3, 3), (0x6, 3), (0x9, 4), (0xd, 3), (0x10, 4), (0x14, 3), (0x17, 2),
    (0x19, 3), (0x1c, 3), (0x1f, 4), (0x23, 3), (0x26, 3), (0x29, 3), (0x2c, 2), (0x2e, 1)]
  relocs := []
  links := []
  offsets := (.node 0x0 (.node 0x3 (.node 0x9 (.node 0x17 (.node 0x2e .nil .nil) .nil)
    (.node 0x23 .nil .nil)) (.node 0x10 (.node 0x1c .nil .nil) (.node 0x29 .nil .nil))) (.node 0x6
    (.node 0xd (.node 0x19 .nil .nil) (.node 0x26 .nil .nil)) (.node 0x14 (.node 0x1f .nil .nil)
    (.node 0x2c .nil .nil))))
  firsts := (.node 0x0 .nil .nil)

def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩

def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 3, 2, 2, 4, 3] .nil .nil)

def counts (b : Nat) : List Nat := countsTable.getD b []

def liveTable : NatTable :=
  (.node 0x6c00807fc0f2fc .nil .nil)

def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] def b0 (π : Placement) : Body Ram :=
  .letOp (n := 55) (.out (π.pc code 0) (movR64R64Effect (π.pc code 0) 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (movR64R64Effect (π.pc code 0) 0 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 1) (movR32R32Effect (π.pc code 1) 3 8 0) (EffectPart.reads (.reg (.gpr 8)) [.gpr 0] []) (.reg (.gpr 8))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR32R32Effect (π.pc code 1) 3 8 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 2) (negR32Effect (π.pc code 2) 3 8) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (negR32Effect (π.pc code 2) 3 8) (Reg.operands [.gpr 8] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 3) (andR32Imm8Effect (π.pc code 3) 4 8 0x7) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (andR32Imm8Effect (π.pc code 3) 4 8 0x7) (Reg.operands [.gpr 8] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 4) (cmpR64R64Effect (π.pc code 4) 2 8) (EffectPart.reads (.flag .CF) [.gpr 2, .gpr 8] []) (.flag .CF)) #v[2, 61]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (cmpR64R64Effect (π.pc code 4) 2 8) (Reg.operands [.gpr 2, .gpr 8] [])) #v[2, 61]
    (.letOp (n := 65) (.out (π.pc code 5) (atFlags (condHolds 2) (cmovR64R64Effect (π.pc code 5) 4 8 2)) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF]) (.reg (.gpr 8))) #v[61, 2, 63]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (atFlags (condHolds 2) (cmovR64R64Effect (π.pc code 5) 4 8 2)) (Reg.operands [.gpr 8, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF])) #v[61, 2, 63]
    (.letOp (n := 67) (.out (π.pc code 6) (movR64R64Effect (π.pc code 6) 1 8) (EffectPart.reads (.reg (.gpr 1)) [.gpr 8] []) (.reg (.gpr 1))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR64R64Effect (π.pc code 6) 1 8) (Reg.operands [.gpr 8] [])) #v[65]
    (.letOp (n := 69) (.out (π.pc code 7) (repMovsbEffect (π.pc code 7)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 6))) #v[6, 7, 67, 22]
    (.letOp (n := 70) (.out (π.pc code 7) (repMovsbEffect (π.pc code 7)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 6, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 7))) #v[6, 7, 67, 22]
    (.letOp (n := 71) (.exec (π.pc code 7) (RepPre (π.pc code 7) (RepMovsbPre (π.pc code 7))) (repMovsbEffect (π.pc code 7)) (Reg.operands [.gpr 6, .gpr 7, .gpr 1, .df] [])) #v[6, 7, 67, 22]
    (.letOp (n := 72) (.out (π.pc code 8) (subR64R64Effect (π.pc code 8) 2 8) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 8] []) (.reg (.gpr 2))) #v[2, 65]
    (.letOp (n := 73) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (subR64R64Effect (π.pc code 8) 2 8) (Reg.operands [.gpr 2, .gpr 8] [])) #v[2, 65]
    (.letOp (n := 74) (.out (π.pc code 9) (movR64R64Effect (π.pc code 9) 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[72]
    (.letOp (n := 75) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (movR64R64Effect (π.pc code 9) 1 2) (Reg.operands [.gpr 2] [])) #v[72]
    (.letOp (n := 76) (.out (π.pc code 10) (shrR64Effect (π.pc code 10) 4 1 3) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 1))) #v[74]
    (.letOp (n := 77) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (shrR64Effect (π.pc code 10) 4 1 3) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[74]
    (.letOp (n := 78) (.out (π.pc code 11) (repMovsqEffect (π.pc code 11)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 6))) #v[69, 70, 76, 22]
    (.letOp (n := 79) (.out (π.pc code 11) (repMovsqEffect (π.pc code 11)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 6, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 7))) #v[69, 70, 76, 22]
    (.letOp (n := 80) (.exec (π.pc code 11) (RepPre (π.pc code 11) (RepMovsqPre (π.pc code 11))) (repMovsqEffect (π.pc code 11)) (Reg.operands [.gpr 6, .gpr 7, .gpr 1, .df] [])) #v[69, 70, 76, 22]
    (.letOp (n := 81) (.out (π.pc code 12) (andR32Imm8Effect (π.pc code 12) 3 2 0x7) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[72]
    (.letOp (n := 82) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (andR32Imm8Effect (π.pc code 12) 3 2 0x7) (Reg.operands [.gpr 2] [])) #v[72]
    (.letOp (n := 83) (.out (π.pc code 13) (movR64R64Effect (π.pc code 13) 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[81]
    (.letOp (n := 84) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (movR64R64Effect (π.pc code 13) 1 2) (Reg.operands [.gpr 2] [])) #v[81]
    (.letOp (n := 85) (.out (π.pc code 14) (repMovsbEffect (π.pc code 14)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 6))) #v[78, 79, 83, 22]
    (.letOp (n := 86) (.out (π.pc code 14) (repMovsbEffect (π.pc code 14)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 6, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 7))) #v[78, 79, 83, 22]
    (.letOp (n := 87) (.out (π.pc code 14) (repMovsbEffect (π.pc code 14)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 1))) #v[78, 79, 83, 22]
    (.letOp (n := 88) (.exec (π.pc code 14) (RepPre (π.pc code 14) (RepMovsbPre (π.pc code 14))) (repMovsbEffect (π.pc code 14)) (Reg.operands [.gpr 6, .gpr 7, .gpr 1, .df] [])) #v[78, 79, 83, 22]
    (.letOp (n := 89) (.out (π.pc code 15) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 90) (.out (π.pc code 15) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 91) (.exec (π.pc code 15) (RetPre (π.pc code 15)) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 87), (2, 81), (3, 3), (4, 90), (5, 5), (6, 85), (7, 86), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 92) (some ⟨89, by decide⟩)))))))))))))))))))))))))))))))))))))))

def blockTable (π : Placement) : Table (Body Ram) :=
  (.node (b0 π) .nil .nil)

def ir (π : Placement) : Func Ram where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

def fn : LiftedFn Ram := ⟨"memcpy", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

abbrev block_0x10dd60 : Nat := 0

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 1 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 1 (by kernel_decide)

end X86Proofs.UserProofs.Memcpy.Lifted.Fn.memcpy
