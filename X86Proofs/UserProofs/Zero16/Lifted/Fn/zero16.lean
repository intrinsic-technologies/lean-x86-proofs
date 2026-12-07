/- Frozen by tools/userproofs/userproofs.py from tools/lift/lift.py's lift (lean-x86-proofs 9f826d776ba8); not regenerated. -/

import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace X86Proofs.UserProofs.Zero16.Lifted.Fn.zero16

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM

def code : FuncCode where
  bytes := [0x31, 0xF6, 0xBA, 0x10, 0x00, 0x00, 0x00, 0xE9, 0x00, 0x00, 0x00, 0x00]
  instrs := [(0x0, 2), (0x2, 5), (0x7, 5)]
  relocs := [⟨0x8, .plt32, "memset", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 .nil .nil) (.node 0x7 .nil .nil))
  firsts := (.node 0x0 .nil .nil)

def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩

def countsTable : Table (List Nat) :=
  (.node [2, 2, 0] .nil .nil)

def counts (b : Nat) : List Nat := countsTable.getD b []

def liveTable : NatTable :=
  (.node 0x6c00807fc0f3bb .nil .nil)

def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] def b0 (π : Placement) : Body Ram :=
  .letOp (n := 55) (.out (π.pc code 0) (xorR32R32Effect (π.pc code 0) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (xorR32R32Effect (π.pc code 0) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 1) (movR32Imm32Effect (π.pc code 1) 5 2 0x10) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR32Imm32Effect (π.pc code 1) 5 2 0x10) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.fn "memset", RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

def blockTable (π : Placement) : Table (Body Ram) :=
  (.node (b0 π) .nil .nil)

def ir (π : Placement) : Func Ram where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

def fn : LiftedFn Ram := ⟨"zero16", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

abbrev block_0x401010 : Nat := 0

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 1 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 1 (by kernel_decide)

end X86Proofs.UserProofs.Zero16.Lifted.Fn.zero16
