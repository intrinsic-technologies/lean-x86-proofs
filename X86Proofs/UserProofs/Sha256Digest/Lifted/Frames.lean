/- Frozen by tools/userproofs/userproofs.py from tools/lift/lift.py's lift (lean-x86-proofs 9f826d776ba8); not regenerated. -/

import X86Proofs.VM.Frame
import X86Proofs.VM.Table

namespace X86Proofs.UserProofs.Sha256Digest.Lifted

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM

namespace Fn.sha256Digest

def frameInfo : VM.FrameInfo where
  frameBytes := 0x138
  stackBytes := some 0x290
  slots := [(3, 0x28), (12, 0x20), (13, 0x18), (14, 0x10), (15, 0x8)]
  preserved := [3, 5, 12, 13, 14, 15]
  fpPreserved := [39, 50, 51]
  clobbers := [0, 1, 2, 6, 7, 8, 9, 10, 11]

def blockFrames : Table (Option VM.BlockFrame) :=
  (.node (some ⟨0x0, [(1, 1), (2, 2), (3, 3), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12),
    (13, 13), (14, 14), (15, 15), (39, 39), (50, 50), (51, 51)], []⟩) (.node (some ⟨0x138, [(1, 1),
    (2, 2), (3, 2), (5, 5), (6, 7), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 6), (15, 15),
    (39, 39), (50, 50), (51, 51)], [(0x28, 3), (0x20, 12), (0x18, 13), (0x10, 14), (0x8, 15)]⟩)
    (.node (some ⟨0x138, [(1, 1), (2, 2), (3, 2), (5, 5), (6, 7), (7, 7), (8, 8), (9, 9), (12, 12),
    (13, 13), (14, 6), (15, 15), (39, 39), (50, 50), (51, 51)], [(0x28, 3), (0x20, 12), (0x18, 13),
    (0x10, 14), (0x8, 15)]⟩) (.node (some ⟨0x138, [(3, 2), (5, 5), (39, 39), (50, 50),
    (51, 51)], [(0x28, 3), (0x20, 12), (0x18, 13), (0x10, 14), (0x8, 15)]⟩) .nil .nil) .nil) (.node
    (some ⟨0x138, [(3, 2), (5, 5), (12, 12), (13, 13), (39, 39), (50, 50), (51, 51)], [(0x28, 3),
    (0x20, 12), (0x18, 13), (0x10, 14), (0x8, 15)]⟩) (.node (some ⟨0x138, [(3, 2), (5, 5), (39, 39),
    (50, 50), (51, 51)], [(0x28, 3), (0x20, 12), (0x18, 13), (0x10, 14),
    (0x8, 15)]⟩) .nil .nil) .nil)) (.node (some ⟨0x138, [(3, 2), (5, 5), (12, 12), (13, 13),
    (14, 6), (15, 15), (39, 39), (50, 50), (51, 51)], [(0x28, 3), (0x20, 12), (0x18, 13),
    (0x10, 14), (0x8, 15)]⟩) (.node (some ⟨0x138, [(3, 2), (5, 5), (12, 12), (13, 13), (39, 39),
    (50, 50), (51, 51)], [(0x28, 3), (0x20, 12), (0x18, 13), (0x10, 14), (0x8, 15)]⟩) (.node
    (some ⟨0x138, [(3, 2), (5, 5), (39, 39), (50, 50), (51, 51)], [(0x28, 3), (0x20, 12),
    (0x18, 13), (0x10, 14), (0x8, 15)]⟩) .nil .nil) .nil) (.node (some ⟨0x138, [(3, 2), (5, 5),
    (39, 39), (50, 50), (51, 51)], [(0x28, 3), (0x20, 12), (0x18, 13), (0x10, 14), (0x8, 15)]⟩)
    (.node (some ⟨0x138, [(3, 2), (5, 5), (39, 39), (50, 50), (51, 51)], [(0x28, 3), (0x20, 12),
    (0x18, 13), (0x10, 14), (0x8, 15)]⟩) .nil .nil) .nil)))

def blockFrame (b : Nat) : Option VM.BlockFrame := blockFrames.getD b none

def frameTable (fr : VM.Activation) : Table (List Refine.Atom) :=
  (.node [.gpr 4 fr.rsp, .reg 22 ⟨1, 0⟩, .gpr 1 fr.rcx, .gpr 2 fr.rdx, .gpr 3 fr.rbx, .gpr 5 fr.rbp,
    .gpr 6 fr.rsi, .gpr 7 fr.rdi, .gpr 8 fr.r8, .gpr 9 fr.r9, .gpr 12 fr.r12, .gpr 13 fr.r13,
    .gpr 14 fr.r14, .gpr 15 fr.r15, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
    .reg 51 ⟨16, fr.fcw⟩, .readable fr.rsp 8, .mem fr.rsp 64 fr.ret,
    .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x290) 0x290,
    .fact (fr.low.toNat + 0x290 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8)]
    (.node [.gpr 4 (fr.rsp - 0x138), .reg 22 ⟨1, 0⟩, .gpr 1 fr.rcx, .gpr 2 fr.rdx, .gpr 3 fr.rdx,
    .gpr 5 fr.rbp, .gpr 6 fr.rdi, .gpr 7 fr.rdi, .gpr 8 fr.r8, .gpr 9 fr.r9, .gpr 12 fr.r12,
    .gpr 13 fr.r13, .gpr 14 fr.rsi, .gpr 15 fr.r15, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
    .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x28) 64 fr.rbx, .mem (fr.rsp - 0x20) 64 fr.r12,
    .mem (fr.rsp - 0x18) 64 fr.r13, .mem (fr.rsp - 0x10) 64 fr.r14, .mem (fr.rsp - 0x8) 64 fr.r15,
    .readable fr.rsp 8, .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
    .writable (fr.rsp - 0x290) 0x290, .fact (fr.low.toNat + 0x290 ≤ fr.rsp.toNat),
    .fact (fr.rsp.toNat % 16 = 8)] (.node [.gpr 4 (fr.rsp - 0x138), .reg 22 ⟨1, 0⟩, .gpr 1 fr.rcx,
    .gpr 2 fr.rdx, .gpr 3 fr.rdx, .gpr 5 fr.rbp, .gpr 6 fr.rdi, .gpr 7 fr.rdi, .gpr 8 fr.r8,
    .gpr 9 fr.r9, .gpr 12 fr.r12, .gpr 13 fr.r13, .gpr 14 fr.rsi, .gpr 15 fr.r15,
    .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩, .reg 51 ⟨16, fr.fcw⟩,
    .mem (fr.rsp - 0x28) 64 fr.rbx, .mem (fr.rsp - 0x20) 64 fr.r12, .mem (fr.rsp - 0x18) 64 fr.r13,
    .mem (fr.rsp - 0x10) 64 fr.r14, .mem (fr.rsp - 0x8) 64 fr.r15, .readable fr.rsp 8,
    .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x290) 0x290,
    .fact (fr.low.toNat + 0x290 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8)]
    (.node [.gpr 4 (fr.rsp - 0x138), .reg 22 ⟨1, 0⟩, .gpr 3 fr.rdx, .gpr 5 fr.rbp,
    .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩, .reg 51 ⟨16, fr.fcw⟩,
    .mem (fr.rsp - 0x28) 64 fr.rbx, .mem (fr.rsp - 0x20) 64 fr.r12, .mem (fr.rsp - 0x18) 64 fr.r13,
    .mem (fr.rsp - 0x10) 64 fr.r14, .mem (fr.rsp - 0x8) 64 fr.r15, .readable fr.rsp 8,
    .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x290) 0x290,
    .fact (fr.low.toNat + 0x290 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8)] .nil .nil) .nil)
    (.node [.gpr 4 (fr.rsp - 0x138), .reg 22 ⟨1, 0⟩, .gpr 3 fr.rdx, .gpr 5 fr.rbp, .gpr 12 fr.r12,
    .gpr 13 fr.r13, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩, .reg 51 ⟨16, fr.fcw⟩,
    .mem (fr.rsp - 0x28) 64 fr.rbx, .mem (fr.rsp - 0x20) 64 fr.r12, .mem (fr.rsp - 0x18) 64 fr.r13,
    .mem (fr.rsp - 0x10) 64 fr.r14, .mem (fr.rsp - 0x8) 64 fr.r15, .readable fr.rsp 8,
    .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x290) 0x290,
    .fact (fr.low.toNat + 0x290 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8)]
    (.node [.gpr 4 (fr.rsp - 0x138), .reg 22 ⟨1, 0⟩, .gpr 3 fr.rdx, .gpr 5 fr.rbp,
    .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩, .reg 51 ⟨16, fr.fcw⟩,
    .mem (fr.rsp - 0x28) 64 fr.rbx, .mem (fr.rsp - 0x20) 64 fr.r12, .mem (fr.rsp - 0x18) 64 fr.r13,
    .mem (fr.rsp - 0x10) 64 fr.r14, .mem (fr.rsp - 0x8) 64 fr.r15, .readable fr.rsp 8,
    .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x290) 0x290,
    .fact (fr.low.toNat + 0x290 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8)] .nil .nil) .nil))
    (.node [.gpr 4 (fr.rsp - 0x138), .reg 22 ⟨1, 0⟩, .gpr 3 fr.rdx, .gpr 5 fr.rbp, .gpr 12 fr.r12,
    .gpr 13 fr.r13, .gpr 14 fr.rsi, .gpr 15 fr.r15, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
    .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x28) 64 fr.rbx, .mem (fr.rsp - 0x20) 64 fr.r12,
    .mem (fr.rsp - 0x18) 64 fr.r13, .mem (fr.rsp - 0x10) 64 fr.r14, .mem (fr.rsp - 0x8) 64 fr.r15,
    .readable fr.rsp 8, .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
    .writable (fr.rsp - 0x290) 0x290, .fact (fr.low.toNat + 0x290 ≤ fr.rsp.toNat),
    .fact (fr.rsp.toNat % 16 = 8)] (.node [.gpr 4 (fr.rsp - 0x138), .reg 22 ⟨1, 0⟩, .gpr 3 fr.rdx,
    .gpr 5 fr.rbp, .gpr 12 fr.r12, .gpr 13 fr.r13, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
    .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x28) 64 fr.rbx, .mem (fr.rsp - 0x20) 64 fr.r12,
    .mem (fr.rsp - 0x18) 64 fr.r13, .mem (fr.rsp - 0x10) 64 fr.r14, .mem (fr.rsp - 0x8) 64 fr.r15,
    .readable fr.rsp 8, .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
    .writable (fr.rsp - 0x290) 0x290, .fact (fr.low.toNat + 0x290 ≤ fr.rsp.toNat),
    .fact (fr.rsp.toNat % 16 = 8)] (.node [.gpr 4 (fr.rsp - 0x138), .reg 22 ⟨1, 0⟩, .gpr 3 fr.rdx,
    .gpr 5 fr.rbp, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩, .reg 51 ⟨16, fr.fcw⟩,
    .mem (fr.rsp - 0x28) 64 fr.rbx, .mem (fr.rsp - 0x20) 64 fr.r12, .mem (fr.rsp - 0x18) 64 fr.r13,
    .mem (fr.rsp - 0x10) 64 fr.r14, .mem (fr.rsp - 0x8) 64 fr.r15, .readable fr.rsp 8,
    .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x290) 0x290,
    .fact (fr.low.toNat + 0x290 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8)] .nil .nil) .nil)
    (.node [.gpr 4 (fr.rsp - 0x138), .reg 22 ⟨1, 0⟩, .gpr 3 fr.rdx, .gpr 5 fr.rbp,
    .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩, .reg 51 ⟨16, fr.fcw⟩,
    .mem (fr.rsp - 0x28) 64 fr.rbx, .mem (fr.rsp - 0x20) 64 fr.r12, .mem (fr.rsp - 0x18) 64 fr.r13,
    .mem (fr.rsp - 0x10) 64 fr.r14, .mem (fr.rsp - 0x8) 64 fr.r15, .readable fr.rsp 8,
    .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x290) 0x290,
    .fact (fr.low.toNat + 0x290 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8)]
    (.node [.gpr 4 (fr.rsp - 0x138), .reg 22 ⟨1, 0⟩, .gpr 3 fr.rdx, .gpr 5 fr.rbp,
    .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩, .reg 51 ⟨16, fr.fcw⟩,
    .mem (fr.rsp - 0x28) 64 fr.rbx, .mem (fr.rsp - 0x20) 64 fr.r12, .mem (fr.rsp - 0x18) 64 fr.r13,
    .mem (fr.rsp - 0x10) 64 fr.r14, .mem (fr.rsp - 0x8) 64 fr.r15, .readable fr.rsp 8,
    .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x290) 0x290,
    .fact (fr.low.toNat + 0x290 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8)] .nil .nil) .nil)))

@[refine_layout] def frameAt (b : Nat) (fr : VM.Activation) : List Refine.Atom :=
  (frameTable fr).getD b []

@[refine_layout] def doneAt (fr : VM.Activation) : List Refine.Atom :=
  [.gpr 4 (fr.rsp + 8), .reg 22 ⟨1, 0⟩, .gpr 3 fr.rbx, .gpr 5 fr.rbp, .gpr 12 fr.r12,
   .gpr 13 fr.r13, .gpr 14 fr.r14, .gpr 15 fr.r15, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
   .reg 51 ⟨16, fr.fcw⟩]

theorem frameAt_canonical (b : Nat) (fr : VM.Activation) :
    frameAt b fr = frameInfo.atomsAt (blockFrame b) fr :=
  (congrArg (fun t => t.getD b [])
    (show frameTable fr = blockFrames.map (frameInfo.atomsAt · fr) by kernel_rfl)).trans
    (Table.getD_map _ blockFrames b none)

theorem doneAt_canonical (fr : VM.Activation) : doneAt fr = frameInfo.doneAtoms fr :=
  rfl

theorem frameAt_entry (fr : VM.Activation) : frameAt 0 fr = frameInfo.entryAtoms fr :=
  rfl

end Fn.sha256Digest

end X86Proofs.UserProofs.Sha256Digest.Lifted
