/- Frozen by tools/userproofs/userproofs.py from tools/lift/lift.py's lift (lean-x86-proofs 9f826d776ba8); not regenerated. -/

import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Jmp
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace X86Proofs.UserProofs.PutRecord.Lifted.Fn.put_record

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM

def code : FuncCode where
  bytes := [0x48, 0x89, 0x17, 0x48, 0x83, 0xC7, 0x08, 0xFF, 0x25, 0x00, 0x00, 0x00, 0x00]
  instrs := [(0x0, 3), (0x3, 4), (0x7, 6)]
  relocs := [⟨0x9, .pc32, "slot:memcpy", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x3 .nil .nil) (.node 0x7 .nil .nil))
  firsts := (.node 0x0 .nil .nil)

def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩

def countsTable : Table (List Nat) :=
  (.node [1, 2, 1] .nil .nil)

def counts (b : Nat) : List Nat := countsTable.getD b []

def liveTable : NatTable :=
  (.node 0x6c00807fc0f3ff .nil .nil)

def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] def b0 (π : Placement) : Body Ram :=
  .letOp (n := 55) (.exec (π.pc code 0) (StorePre (π.pc code 0) 3 (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 0) + BitVec.ofNat 64 3)) 8) (movM64R64Effect (π.pc code 0) 2 (.base 7 .none)) (Reg.operands [.gpr 2, .gpr 7] [])) #v[2, 7]
    (.letOp (n := 56) (.out (π.pc code 1) (addR64Imm8Effect (π.pc code 1) 7 0x8) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 57) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (addR64Imm8Effect (π.pc code 1) 7 0x8) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 2) (GoesTo (JmpMemPre (π.pc code 2) 6 (.rip (π.rel32 code 0))) (jmpM64Effect (π.pc code 2) 6 (.rip (π.rel32 code 0))) (π.sym "memcpy")) (jmpM64Effect (π.pc code 2) 6 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.fn "memcpy", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 56), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

def blockTable (π : Placement) : Table (Body Ram) :=
  (.node (b0 π) .nil .nil)

def ir (π : Placement) : Func Ram where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

def fn : LiftedFn Ram := ⟨"put_record", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

abbrev block_0x100000 : Nat := 0

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 1 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 1 (by kernel_decide)

end X86Proofs.UserProofs.PutRecord.Lifted.Fn.put_record
