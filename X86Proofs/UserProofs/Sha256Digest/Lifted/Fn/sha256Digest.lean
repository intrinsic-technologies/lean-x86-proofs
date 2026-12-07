/- Frozen by tools/userproofs/userproofs.py from tools/lift/lift.py's lift (lean-x86-proofs 9f826d776ba8); not regenerated. -/

import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Bswap
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Inc
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Rep
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace X86Proofs.UserProofs.Sha256Digest.Lifted.Fn.sha256Digest

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM

def code : FuncCode where
  bytes := [0x41, 0x57, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x53, 0x48, 0x81, 0xEC, 0x10, 0x01, 0x00, 0x00,
    0x48, 0x89, 0xD3, 0x49, 0x89, 0xF6, 0x48, 0x89, 0xFE, 0x48, 0xB8, 0xAB, 0xD9, 0x83, 0x1F, 0x19,
    0xCD, 0xE0, 0x5B, 0x48, 0x89, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0xB8, 0x7F, 0x52, 0x0E,
    0x51, 0x8C, 0x68, 0x05, 0x9B, 0x48, 0x89, 0x84, 0x24, 0xF8, 0x00, 0x00, 0x00, 0x48, 0xB8, 0x72,
    0xF3, 0x6E, 0x3C, 0x3A, 0xF5, 0x4F, 0xA5, 0x48, 0x89, 0x84, 0x24, 0xF0, 0x00, 0x00, 0x00, 0x48,
    0xB8, 0x67, 0xE6, 0x09, 0x6A, 0x85, 0xAE, 0x67, 0xBB, 0x48, 0x89, 0x84, 0x24, 0xE8, 0x00, 0x00,
    0x00, 0x48, 0xC7, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x84, 0x24,
    0xE7, 0x00, 0x00, 0x00, 0x00, 0x49, 0x83, 0xFE, 0x3F, 0x77, 0x1B, 0x48, 0x8D, 0xBC, 0x24, 0xA8,
    0x00, 0x00, 0x00, 0x4C, 0x89, 0xF2, 0xFF, 0x15, 0x00, 0x00, 0x00, 0x00, 0x44, 0x88, 0xB4, 0x24,
    0xE7, 0x00, 0x00, 0x00, 0xEB, 0x4C, 0x48, 0x8D, 0xBC, 0x24, 0xE8, 0x00, 0x00, 0x00, 0x4C, 0x89,
    0xF2, 0x48, 0xC1, 0xEA, 0x06, 0x49, 0xBF, 0xC0, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x7F, 0x4D,
    0x21, 0xF7, 0x41, 0x83, 0xE6, 0x3F, 0x49, 0x01, 0xF7, 0x48, 0x89, 0x94, 0x24, 0x08, 0x01, 0x00,
    0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x44, 0x88, 0xB4, 0x24, 0xE7, 0x00, 0x00, 0x00, 0x48, 0x8D,
    0xBC, 0x24, 0xA8, 0x00, 0x00, 0x00, 0x4C, 0x89, 0xFE, 0x4C, 0x89, 0xF2, 0xFF, 0x15, 0x00, 0x00,
    0x00, 0x00, 0x48, 0x89, 0xE7, 0x48, 0x8D, 0xB4, 0x24, 0xA8, 0x00, 0x00, 0x00, 0xB9, 0x0D, 0x00,
    0x00, 0x00, 0xF3, 0x48, 0xA5, 0x4C, 0x8D, 0x74, 0x24, 0x40, 0x44, 0x0F, 0xB6, 0x64, 0x24, 0x3F,
    0x4C, 0x8B, 0x6C, 0x24, 0x60, 0x4D, 0x89, 0xE7, 0x49, 0x83, 0xF7, 0x3F, 0x42, 0xC6, 0x04, 0x24,
    0x80, 0x4A, 0x8D, 0x3C, 0x24, 0x48, 0xFF, 0xC7, 0x31, 0xF6, 0x4C, 0x89, 0xFA, 0xFF, 0x15, 0x00,
    0x00, 0x00, 0x00, 0x49, 0x83, 0xFF, 0x07, 0x0F, 0x87, 0xAE, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x44,
    0x24, 0x38, 0x48, 0x89, 0x84, 0x24, 0xA0, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x44, 0x24, 0x30, 0x48,
    0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x44, 0x24, 0x28, 0x48, 0x89, 0x84, 0x24,
    0x90, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x44, 0x24, 0x20, 0x48, 0x89, 0x84, 0x24, 0x88, 0x00, 0x00,
    0x00, 0x48, 0x8B, 0x44, 0x24, 0x18, 0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x8B,
    0x44, 0x24, 0x10, 0x48, 0x89, 0x44, 0x24, 0x78, 0x48, 0x8B, 0x04, 0x24, 0x48, 0x8B, 0x4C, 0x24,
    0x08, 0x48, 0x89, 0x4C, 0x24, 0x70, 0x48, 0x89, 0x44, 0x24, 0x68, 0x48, 0x8D, 0x74, 0x24, 0x68,
    0xBA, 0x01, 0x00, 0x00, 0x00, 0x4C, 0x89, 0xF7, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0xC7, 0x04,
    0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0xC7, 0x44, 0x24, 0x08, 0x00, 0x00, 0x00, 0x00, 0x48, 0xC7,
    0x44, 0x24, 0x10, 0x00, 0x00, 0x00, 0x00, 0x48, 0xC7, 0x44, 0x24, 0x18, 0x00, 0x00, 0x00, 0x00,
    0x48, 0xC7, 0x44, 0x24, 0x20, 0x00, 0x00, 0x00, 0x00, 0x48, 0xC7, 0x44, 0x24, 0x28, 0x00, 0x00,
    0x00, 0x00, 0x48, 0xC7, 0x44, 0x24, 0x30, 0x00, 0x00, 0x00, 0x00, 0x49, 0xC1, 0xE5, 0x09, 0x41,
    0xC1, 0xE4, 0x03, 0x4D, 0x09, 0xEC, 0x49, 0x0F, 0xCC, 0x4C, 0x89, 0x64, 0x24, 0x38, 0x4C, 0x89,
    0xA4, 0x24, 0xA0, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x44, 0x24, 0x30, 0x48, 0x89, 0x84, 0x24, 0x98,
    0x00, 0x00, 0x00, 0x48, 0x8B, 0x44, 0x24, 0x28, 0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00,
    0x48, 0x8B, 0x44, 0x24, 0x20, 0x48, 0x89, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x44,
    0x24, 0x18, 0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x44, 0x24, 0x10, 0x48,
    0x89, 0x44, 0x24, 0x78, 0x48, 0x8B, 0x04, 0x24, 0x48, 0x8B, 0x4C, 0x24, 0x08, 0x48, 0x89, 0x4C,
    0x24, 0x70, 0x48, 0x89, 0x44, 0x24, 0x68, 0x48, 0x8D, 0x74, 0x24, 0x68, 0xBA, 0x01, 0x00, 0x00,
    0x00, 0x4C, 0x89, 0xF7, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x8B, 0x44, 0x24, 0x40, 0x8B, 0x4C, 0x24,
    0x44, 0x0F, 0xC8, 0x0F, 0xC9, 0x8B, 0x54, 0x24, 0x48, 0x0F, 0xCA, 0x8B, 0x74, 0x24, 0x4C, 0x0F,
    0xCE, 0x8B, 0x7C, 0x24, 0x50, 0x0F, 0xCF, 0x44, 0x8B, 0x44, 0x24, 0x54, 0x41, 0x0F, 0xC8, 0x44,
    0x8B, 0x4C, 0x24, 0x58, 0x41, 0x0F, 0xC9, 0x44, 0x8B, 0x54, 0x24, 0x5C, 0x41, 0x0F, 0xCA, 0x89,
    0x03, 0x89, 0x4B, 0x04, 0x89, 0x53, 0x08, 0x89, 0x73, 0x0C, 0x89, 0x7B, 0x10, 0x44, 0x89, 0x43,
    0x14, 0x44, 0x89, 0x4B, 0x18, 0x44, 0x89, 0x53, 0x1C, 0x48, 0x81, 0xC4, 0x10, 0x01, 0x00, 0x00,
    0x5B, 0x41, 0x5C, 0x41, 0x5D, 0x41, 0x5E, 0x41, 0x5F, 0xC3]
  instrs := [(0x0, 2), (0x2, 2), (0x4, 2), (0x6, 2), (0x8, 1), (0x9, 7), (0x10, 3), (0x13, 3),
    (0x16, 3), (0x19, 10), (0x23, 8), (0x2b, 10), (0x35, 8), (0x3d, 10), (0x47, 8), (0x4f, 10),
    (0x59, 8), (0x61, 12), (0x6d, 8), (0x75, 4), (0x79, 2), (0x7b, 8), (0x83, 3), (0x86, 6),
    (0x8c, 8), (0x94, 2), (0x96, 8), (0x9e, 3), (0xa1, 4), (0xa5, 10), (0xaf, 3), (0xb2, 4),
    (0xb6, 3), (0xb9, 8), (0xc1, 5), (0xc6, 8), (0xce, 8), (0xd6, 3), (0xd9, 3), (0xdc, 6),
    (0xe2, 3), (0xe5, 8), (0xed, 5), (0xf2, 3), (0xf5, 5), (0xfa, 6), (0x100, 5), (0x105, 3),
    (0x108, 4), (0x10c, 5), (0x111, 4), (0x115, 3), (0x118, 2), (0x11a, 3), (0x11d, 6), (0x123, 4),
    (0x127, 6), (0x12d, 5), (0x132, 8), (0x13a, 5), (0x13f, 8), (0x147, 5), (0x14c, 8), (0x154, 5),
    (0x159, 8), (0x161, 5), (0x166, 8), (0x16e, 5), (0x173, 5), (0x178, 4), (0x17c, 5), (0x181, 5),
    (0x186, 5), (0x18b, 5), (0x190, 5), (0x195, 3), (0x198, 5), (0x19d, 8), (0x1a5, 9), (0x1ae, 9),
    (0x1b7, 9), (0x1c0, 9), (0x1c9, 9), (0x1d2, 9), (0x1db, 4), (0x1df, 4), (0x1e3, 3), (0x1e6, 3),
    (0x1e9, 5), (0x1ee, 8), (0x1f6, 5), (0x1fb, 8), (0x203, 5), (0x208, 8), (0x210, 5), (0x215, 8),
    (0x21d, 5), (0x222, 8), (0x22a, 5), (0x22f, 5), (0x234, 4), (0x238, 5), (0x23d, 5), (0x242, 5),
    (0x247, 5), (0x24c, 5), (0x251, 3), (0x254, 5), (0x259, 4), (0x25d, 4), (0x261, 2), (0x263, 2),
    (0x265, 4), (0x269, 2), (0x26b, 4), (0x26f, 2), (0x271, 4), (0x275, 2), (0x277, 5), (0x27c, 3),
    (0x27f, 5), (0x284, 3), (0x287, 5), (0x28c, 3), (0x28f, 2), (0x291, 3), (0x294, 3), (0x297, 3),
    (0x29a, 3), (0x29d, 4), (0x2a1, 4), (0x2a5, 4), (0x2a9, 7), (0x2b0, 1), (0x2b1, 2), (0x2b3, 2),
    (0x2b5, 2), (0x2b7, 2), (0x2b9, 1)]
  relocs := [⟨0x88, .pc32, "slot:memcpy", (-4)⟩, ⟨0xc2, .plt32, "sha256Compress", (-4)⟩,
    ⟨0xde, .pc32, "slot:memcpy", (-4)⟩, ⟨0x11f, .pc32, "slot:memset", (-4)⟩,
    ⟨0x199, .plt32, "sha256Compress", (-4)⟩, ⟨0x255, .plt32, "sha256Compress", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x6 (.node 0x13 (.node 0x4f (.node 0xb2 (.node 0x154
    (.node 0x297 .nil .nil) .nil) (.node 0x215 .nil .nil)) (.node 0x105 (.node 0x1ae .nil .nil)
    (.node 0x263 .nil .nil))) (.node 0x86 (.node 0xdc (.node 0x181 (.node 0x2b3 .nil .nil) .nil)
    (.node 0x242 .nil .nil)) (.node 0x123 (.node 0x1e6 .nil .nil) (.node 0x27c .nil .nil))))
    (.node 0x2b (.node 0x75 (.node 0xc6 (.node 0x16e (.node 0x2a5 .nil .nil) .nil)
    (.node 0x22f .nil .nil)) (.node 0x115 (.node 0x1d2 .nil .nil) (.node 0x26f .nil .nil)))
    (.node 0x9e (.node 0xf2 (.node 0x195 .nil .nil) (.node 0x254 .nil .nil)) (.node 0x13a
    (.node 0x1fb .nil .nil) (.node 0x28c .nil .nil))))) (.node 0x9 (.node 0x19 (.node 0x61
    (.node 0xb9 (.node 0x161 (.node 0x29d .nil .nil) .nil) (.node 0x222 .nil .nil)) (.node 0x10c
    (.node 0x1c0 .nil .nil) (.node 0x269 .nil .nil))) (.node 0x94 (.node 0xe5 (.node 0x18b
    (.node 0x2b7 .nil .nil) .nil) (.node 0x24c .nil .nil)) (.node 0x12d (.node 0x1ee .nil .nil)
    (.node 0x284 .nil .nil)))) (.node 0x3d (.node 0x7b (.node 0xd6 (.node 0x178
    (.node 0x2b0 .nil .nil) .nil) (.node 0x238 .nil .nil)) (.node 0x11a (.node 0x1df .nil .nil)
    (.node 0x275 .nil .nil))) (.node 0xa5 (.node 0xfa (.node 0x19d .nil .nil)
    (.node 0x25d .nil .nil)) (.node 0x147 (.node 0x208 .nil .nil) (.node 0x291 .nil .nil))))))
    (.node 0x4 (.node 0x8 (.node 0x16 (.node 0x59 (.node 0xb6 (.node 0x159
    (.node 0x29a .nil .nil) .nil) (.node 0x21d .nil .nil)) (.node 0x108 (.node 0x1b7 .nil .nil)
    (.node 0x265 .nil .nil))) (.node 0x8c (.node 0xe2 (.node 0x186 (.node 0x2b5 .nil .nil) .nil)
    (.node 0x247 .nil .nil)) (.node 0x127 (.node 0x1e9 .nil .nil) (.node 0x27f .nil .nil))))
    (.node 0x35 (.node 0x79 (.node 0xce (.node 0x173 (.node 0x2a9 .nil .nil) .nil)
    (.node 0x234 .nil .nil)) (.node 0x118 (.node 0x1db .nil .nil) (.node 0x271 .nil .nil)))
    (.node 0xa1 (.node 0xf5 (.node 0x198 .nil .nil) (.node 0x259 .nil .nil)) (.node 0x13f
    (.node 0x203 .nil .nil) (.node 0x28f .nil .nil))))) (.node 0x10 (.node 0x23 (.node 0x6d
    (.node 0xc1 (.node 0x166 (.node 0x2a1 .nil .nil) .nil) (.node 0x22a .nil .nil)) (.node 0x111
    (.node 0x1c9 .nil .nil) (.node 0x26b .nil .nil))) (.node 0x96 (.node 0xed (.node 0x190
    (.node 0x2b9 .nil .nil) .nil) (.node 0x251 .nil .nil)) (.node 0x132 (.node 0x1f6 .nil .nil)
    (.node 0x287 .nil .nil)))) (.node 0x47 (.node 0x83 (.node 0xd9 (.node 0x17c
    (.node 0x2b1 .nil .nil) .nil) (.node 0x23d .nil .nil)) (.node 0x11d (.node 0x1e3 .nil .nil)
    (.node 0x277 .nil .nil))) (.node 0xaf (.node 0x100 (.node 0x1a5 .nil .nil)
    (.node 0x261 .nil .nil)) (.node 0x14c (.node 0x210 .nil .nil) (.node 0x294 .nil .nil)))))))
  firsts := (.node 0x0 (.node 0x15 (.node 0x1a (.node 0x39 .nil .nil) .nil) (.node 0x28
    (.node 0x54 .nil .nil) .nil)) (.node 0x18 (.node 0x23 (.node 0x4d .nil .nil) .nil) (.node 0x37
    (.node 0x6c .nil .nil) .nil)))

def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩

def counts_b0_1 : List Nat := [1]

def counts_b0 : List Nat := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 1, 2, 1, 2, 1, 1, 1, 3] ++ counts_b0_1

def counts_b9_1 : List Nat := [2, 2, 2, 3]

def counts_b9 : List Nat := [2, 2, 2, 2, 1, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 1] ++ counts_b9_1

def counts_b10_1 : List Nat := [1, 1, 1, 1, 2, 3, 3, 3, 3, 3, 3]

def counts_b10 : List Nat := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1] ++ counts_b10_1

def countsTable : Table (List Nat) :=
  (.node counts_b0 (.node [2, 2, 3] (.node [2, 2, 2, 2, 2, 2, 2, 1, 3]
    (.node [2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 1, 2, 2, 2, 3] .nil .nil) .nil)
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 3] (.node counts_b9 .nil .nil) .nil))
    (.node [1, 0] (.node [1, 2, 2, 2, 3] (.node [1, 1, 1, 1, 1, 1, 1] .nil .nil) .nil)
    (.node [3, 1] (.node counts_b10 .nil .nil) .nil)))

def counts (b : Nat) : List Nat := countsTable.getD b []

def liveTable : NatTable :=
  (.node 0x6c00807fc0f3fe (.node 0x6c00807fc0f37b (.node 0x6c00807fc0737b
    (.node 0x6c00807fc0f338 .nil .nil) .nil) (.node 0x6c00807fc00339
    (.node 0x6c00807fc0f338 .nil .nil) .nil)) (.node 0x6c00807fc04339 (.node 0x6c00807fc0f33b
    (.node 0x6c00807fc0f338 .nil .nil) .nil) (.node 0x6c00807fc0f338
    (.node 0x6c00807fc00038 .nil .nil) .nil)))

def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] def b10_1 (π : Placement) : Body Ram 91 :=
  .letOp (n := 91) (.exec (π.pc code 128) (StorePre (π.pc code 128) 3 (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s ((π.pc code 128) + BitVec.ofNat 64 3)) 4) (movM32R32LowEffect (π.pc code 128) 7 (.base 3 (.d8 0x10))) (Reg.operands [.gpr 7, .gpr 3] [])) #v[73, 3]
    (.letOp (n := 92) (.exec (π.pc code 129) (StorePre (π.pc code 129) 4 (fun s => AddrMode.addr (.base 3 (.d8 0x14)) s ((π.pc code 129) + BitVec.ofNat 64 4)) 4) (movM32R32Effect (π.pc code 129) 8 (.base 3 (.d8 0x14))) (Reg.operands [.gpr 8, .gpr 3] [])) #v[77, 3]
    (.letOp (n := 93) (.exec (π.pc code 130) (StorePre (π.pc code 130) 4 (fun s => AddrMode.addr (.base 3 (.d8 0x18)) s ((π.pc code 130) + BitVec.ofNat 64 4)) 4) (movM32R32Effect (π.pc code 130) 9 (.base 3 (.d8 0x18))) (Reg.operands [.gpr 9, .gpr 3] [])) #v[81, 3]
    (.letOp (n := 94) (.exec (π.pc code 131) (StorePre (π.pc code 131) 4 (fun s => AddrMode.addr (.base 3 (.d8 0x1c)) s ((π.pc code 131) + BitVec.ofNat 64 4)) 4) (movM32R32Effect (π.pc code 131) 10 (.base 3 (.d8 0x1c))) (Reg.operands [.gpr 10, .gpr 3] [])) #v[85, 3]
    (.letOp (n := 95) (.out (π.pc code 132) (addR64Imm32Effect (π.pc code 132) 4 0x110) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 96) (.exec (π.pc code 132) (fun s => s.RIP = (π.pc code 132)) (addR64Imm32Effect (π.pc code 132) 4 0x110) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 97) (.out (π.pc code 133) (popR64Effect (π.pc code 133) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[95]
    (.letOp (n := 98) (.out (π.pc code 133) (popR64Effect (π.pc code 133) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[95]
    (.letOp (n := 99) (.exec (π.pc code 133) (PopPre (π.pc code 133)) (popR64Effect (π.pc code 133) 1 3) (Reg.operands [.gpr 4] [])) #v[95]
    (.letOp (n := 100) (.out (π.pc code 134) (popR64Effect (π.pc code 134) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[98]
    (.letOp (n := 101) (.out (π.pc code 134) (popR64Effect (π.pc code 134) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[98]
    (.letOp (n := 102) (.exec (π.pc code 134) (PopPre (π.pc code 134)) (popR64Effect (π.pc code 134) 2 12) (Reg.operands [.gpr 4] [])) #v[98]
    (.letOp (n := 103) (.out (π.pc code 135) (popR64Effect (π.pc code 135) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[101]
    (.letOp (n := 104) (.out (π.pc code 135) (popR64Effect (π.pc code 135) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[101]
    (.letOp (n := 105) (.exec (π.pc code 135) (PopPre (π.pc code 135)) (popR64Effect (π.pc code 135) 2 13) (Reg.operands [.gpr 4] [])) #v[101]
    (.letOp (n := 106) (.out (π.pc code 136) (popR64Effect (π.pc code 136) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[104]
    (.letOp (n := 107) (.out (π.pc code 136) (popR64Effect (π.pc code 136) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[104]
    (.letOp (n := 108) (.exec (π.pc code 136) (PopPre (π.pc code 136)) (popR64Effect (π.pc code 136) 2 14) (Reg.operands [.gpr 4] [])) #v[104]
    (.letOp (n := 109) (.out (π.pc code 137) (popR64Effect (π.pc code 137) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[107]
    (.letOp (n := 110) (.out (π.pc code 137) (popR64Effect (π.pc code 137) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[107]
    (.letOp (n := 111) (.exec (π.pc code 137) (PopPre (π.pc code 137)) (popR64Effect (π.pc code 137) 2 15) (Reg.operands [.gpr 4] [])) #v[107]
    (.letOp (n := 112) (.out (π.pc code 138) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[110]
    (.letOp (n := 113) (.out (π.pc code 138) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[110]
    (.letOp (n := 114) (.exec (π.pc code 138) (RetPre (π.pc code 138)) (retEffect) (Reg.operands [.gpr 4] [])) #v[110]
    (.terminate (.ret (RegMap.args [(0, 59), (1, 61), (2, 65), (3, 97), (4, 113), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (12, 100), (13, 103), (14, 106), (15, 109), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 115) (some ⟨112, by decide⟩))))))))))))))))))))))))))

@[cfg_block] def b10 (π : Placement) : Body Ram :=
  .letOp (n := 55) (.out (π.pc code 108) (movR32M32LowEffect (π.pc code 108) 0 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 108) (LoadPre (π.pc code 108) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 108) + BitVec.ofNat 64 4)) 4) (movR32M32LowEffect (π.pc code 108) 0 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 109) (movR32M32LowEffect (π.pc code 109) 1 (.sib 4 none 0 (.d8 0x44))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 109) (LoadPre (π.pc code 109) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x44)) s ((π.pc code 109) + BitVec.ofNat 64 4)) 4) (movR32M32LowEffect (π.pc code 109) 1 (.sib 4 none 0 (.d8 0x44))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 110) (bswapR32Effect (π.pc code 110) 2 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 110) (fun s => s.RIP = (π.pc code 110)) (bswapR32Effect (π.pc code 110) 2 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 111) (bswapR32Effect (π.pc code 111) 2 1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 111) (fun s => s.RIP = (π.pc code 111)) (bswapR32Effect (π.pc code 111) 2 1) (Reg.operands [.gpr 1] [])) #v[57]
    (.letOp (n := 63) (.out (π.pc code 112) (movR32M32LowEffect (π.pc code 112) 2 (.sib 4 none 0 (.d8 0x48))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 112) (LoadPre (π.pc code 112) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s ((π.pc code 112) + BitVec.ofNat 64 4)) 4) (movR32M32LowEffect (π.pc code 112) 2 (.sib 4 none 0 (.d8 0x48))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.out (π.pc code 113) (bswapR32Effect (π.pc code 113) 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 113) (fun s => s.RIP = (π.pc code 113)) (bswapR32Effect (π.pc code 113) 2 2) (Reg.operands [.gpr 2] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 114) (movR32M32LowEffect (π.pc code 114) 6 (.sib 4 none 0 (.d8 0x4c))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 114) (LoadPre (π.pc code 114) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4c)) s ((π.pc code 114) + BitVec.ofNat 64 4)) 4) (movR32M32LowEffect (π.pc code 114) 6 (.sib 4 none 0 (.d8 0x4c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 69) (.out (π.pc code 115) (bswapR32Effect (π.pc code 115) 2 6) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[67]
    (.letOp (n := 70) (.exec (π.pc code 115) (fun s => s.RIP = (π.pc code 115)) (bswapR32Effect (π.pc code 115) 2 6) (Reg.operands [.gpr 6] [])) #v[67]
    (.letOp (n := 71) (.out (π.pc code 116) (movR32M32LowEffect (π.pc code 116) 7 (.sib 4 none 0 (.d8 0x50))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 72) (.exec (π.pc code 116) (LoadPre (π.pc code 116) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x50)) s ((π.pc code 116) + BitVec.ofNat 64 4)) 4) (movR32M32LowEffect (π.pc code 116) 7 (.sib 4 none 0 (.d8 0x50))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 73) (.out (π.pc code 117) (bswapR32Effect (π.pc code 117) 2 7) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[71]
    (.letOp (n := 74) (.exec (π.pc code 117) (fun s => s.RIP = (π.pc code 117)) (bswapR32Effect (π.pc code 117) 2 7) (Reg.operands [.gpr 7] [])) #v[71]
    (.letOp (n := 75) (.out (π.pc code 118) (movR32M32Effect (π.pc code 118) 8 (.sib 4 none 0 (.d8 0x54))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[4]
    (.letOp (n := 76) (.exec (π.pc code 118) (LoadPre (π.pc code 118) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x54)) s ((π.pc code 118) + BitVec.ofNat 64 5)) 4) (movR32M32Effect (π.pc code 118) 8 (.sib 4 none 0 (.d8 0x54))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 77) (.out (π.pc code 119) (bswapR32Effect (π.pc code 119) 3 8) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[75]
    (.letOp (n := 78) (.exec (π.pc code 119) (fun s => s.RIP = (π.pc code 119)) (bswapR32Effect (π.pc code 119) 3 8) (Reg.operands [.gpr 8] [])) #v[75]
    (.letOp (n := 79) (.out (π.pc code 120) (movR32M32Effect (π.pc code 120) 9 (.sib 4 none 0 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 80) (.exec (π.pc code 120) (LoadPre (π.pc code 120) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x58)) s ((π.pc code 120) + BitVec.ofNat 64 5)) 4) (movR32M32Effect (π.pc code 120) 9 (.sib 4 none 0 (.d8 0x58))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 81) (.out (π.pc code 121) (bswapR32Effect (π.pc code 121) 3 9) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9] []) (.reg (.gpr 9))) #v[79]
    (.letOp (n := 82) (.exec (π.pc code 121) (fun s => s.RIP = (π.pc code 121)) (bswapR32Effect (π.pc code 121) 3 9) (Reg.operands [.gpr 9] [])) #v[79]
    (.letOp (n := 83) (.out (π.pc code 122) (movR32M32Effect (π.pc code 122) 10 (.sib 4 none 0 (.d8 0x5c))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 4] []) (.reg (.gpr 10))) #v[4]
    (.letOp (n := 84) (.exec (π.pc code 122) (LoadPre (π.pc code 122) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((π.pc code 122) + BitVec.ofNat 64 5)) 4) (movR32M32Effect (π.pc code 122) 10 (.sib 4 none 0 (.d8 0x5c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 85) (.out (π.pc code 123) (bswapR32Effect (π.pc code 123) 3 10) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10] []) (.reg (.gpr 10))) #v[83]
    (.letOp (n := 86) (.exec (π.pc code 123) (fun s => s.RIP = (π.pc code 123)) (bswapR32Effect (π.pc code 123) 3 10) (Reg.operands [.gpr 10] [])) #v[83]
    (.letOp (n := 87) (.exec (π.pc code 124) (StorePre (π.pc code 124) 2 (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 124) + BitVec.ofNat 64 2)) 4) (movM32R32LowEffect (π.pc code 124) 0 (.base 3 .none)) (Reg.operands [.gpr 0, .gpr 3] [])) #v[59, 3]
    (.letOp (n := 88) (.exec (π.pc code 125) (StorePre (π.pc code 125) 3 (fun s => AddrMode.addr (.base 3 (.d8 0x4)) s ((π.pc code 125) + BitVec.ofNat 64 3)) 4) (movM32R32LowEffect (π.pc code 125) 1 (.base 3 (.d8 0x4))) (Reg.operands [.gpr 1, .gpr 3] [])) #v[61, 3]
    (.letOp (n := 89) (.exec (π.pc code 126) (StorePre (π.pc code 126) 3 (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 126) + BitVec.ofNat 64 3)) 4) (movM32R32LowEffect (π.pc code 126) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[65, 3]
    (.letOp (n := 90) (.exec (π.pc code 127) (StorePre (π.pc code 127) 3 (fun s => AddrMode.addr (.base 3 (.d8 0xc)) s ((π.pc code 127) + BitVec.ofNat 64 3)) 4) (movM32R32LowEffect (π.pc code 127) 6 (.base 3 (.d8 0xc))) (Reg.operands [.gpr 6, .gpr 3] [])) #v[69, 3]
    (b10_1 π))))))))))))))))))))))))))))))))))))

@[cfg_block] def b9_1 (π : Placement) : Body Ram 86 :=
  .letOp (n := 86) (.out (π.pc code 104) (leaR64Effect (π.pc code 104) 6 (.sib 4 none 0 (.d8 0x68))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 87) (.exec (π.pc code 104) (fun s => s.RIP = (π.pc code 104)) (leaR64Effect (π.pc code 104) 6 (.sib 4 none 0 (.d8 0x68))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 88) (.out (π.pc code 105) (movR32Imm32Effect (π.pc code 105) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 89) (.exec (π.pc code 105) (fun s => s.RIP = (π.pc code 105)) (movR32Imm32Effect (π.pc code 105) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 90) (.out (π.pc code 106) (movR64R64Effect (π.pc code 106) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 14] []) (.reg (.gpr 7))) #v[14]
    (.letOp (n := 91) (.exec (π.pc code 106) (fun s => s.RIP = (π.pc code 106)) (movR64R64Effect (π.pc code 106) 7 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 92) (.out (π.pc code 107) (callEffect (fun _ => (π.sym "sha256Compress")) (π.pc code 108)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 93) (.exec (π.pc code 107) (PushPre (π.pc code 107) 5) (callEffect (fun _ => (π.sym "sha256Compress")) (π.pc code 108)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 94) (.const ⟨64, π.pc code 108⟩) #v[]
    (.terminate (.call ⟨.fn "sha256Compress", RegMap.args [(0, 80), (1, 82), (2, 88), (3, 3), (4, 92), (5, 5), (6, 86), (7, 90), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 95⟩ { target := .local 10, kept := #v[], arity := rfl, guard := some (Fin.last 94) }))))))))))

@[cfg_block] def b9 (π : Placement) : Body Ram :=
  .letOp (n := 55) (.out (π.pc code 84) (shlR64Effect (π.pc code 84) 4 13 9) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 13))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 84) (fun s => s.RIP = (π.pc code 84)) (shlR64Effect (π.pc code 84) 4 13 9) (Reg.operands [.gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 85) (shlR32Effect (π.pc code 85) 4 12 3) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 12))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 85) (fun s => s.RIP = (π.pc code 85)) (shlR32Effect (π.pc code 85) 4 12 3) (Reg.operands [.gpr 12, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 86) (orR64R64Effect (π.pc code 86) 12 13) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 13] []) (.reg (.gpr 12))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 86) (fun s => s.RIP = (π.pc code 86)) (orR64R64Effect (π.pc code 86) 12 13) (Reg.operands [.gpr 12, .gpr 13] [])) #v[57, 55]
    (.letOp (n := 61) (.out (π.pc code 87) (bswapR64Effect (π.pc code 87) 3 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12] []) (.reg (.gpr 12))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 87) (fun s => s.RIP = (π.pc code 87)) (bswapR64Effect (π.pc code 87) 3 12) (Reg.operands [.gpr 12] [])) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 88) (StorePre (π.pc code 88) 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 88) + BitVec.ofNat 64 5)) 8) (movM64R64Effect (π.pc code 88) 12 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 12, .gpr 4] [])) #v[61, 4]
    (.letOp (n := 64) (.exec (π.pc code 89) (StorePre (π.pc code 89) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa0)) s ((π.pc code 89) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 89) 12 (.sib 4 none 0 (.d32 0xa0))) (Reg.operands [.gpr 12, .gpr 4] [])) #v[61, 4]
    (.letOp (n := 65) (.out (π.pc code 90) (movR64M64Effect (π.pc code 90) 0 (.sib 4 none 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 90) (LoadPre (π.pc code 90) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 90) + BitVec.ofNat 64 5)) 8) (movR64M64Effect (π.pc code 90) 0 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.exec (π.pc code 91) (StorePre (π.pc code 91) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x98)) s ((π.pc code 91) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 91) 0 (.sib 4 none 0 (.d32 0x98))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[65, 4]
    (.letOp (n := 68) (.out (π.pc code 92) (movR64M64Effect (π.pc code 92) 0 (.sib 4 none 0 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 69) (.exec (π.pc code 92) (LoadPre (π.pc code 92) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 92) + BitVec.ofNat 64 5)) 8) (movR64M64Effect (π.pc code 92) 0 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 70) (.exec (π.pc code 93) (StorePre (π.pc code 93) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x90)) s ((π.pc code 93) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 93) 0 (.sib 4 none 0 (.d32 0x90))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[68, 4]
    (.letOp (n := 71) (.out (π.pc code 94) (movR64M64Effect (π.pc code 94) 0 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 72) (.exec (π.pc code 94) (LoadPre (π.pc code 94) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 94) + BitVec.ofNat 64 5)) 8) (movR64M64Effect (π.pc code 94) 0 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 73) (.exec (π.pc code 95) (StorePre (π.pc code 95) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s ((π.pc code 95) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 95) 0 (.sib 4 none 0 (.d32 0x88))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[71, 4]
    (.letOp (n := 74) (.out (π.pc code 96) (movR64M64Effect (π.pc code 96) 0 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 75) (.exec (π.pc code 96) (LoadPre (π.pc code 96) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 96) + BitVec.ofNat 64 5)) 8) (movR64M64Effect (π.pc code 96) 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 76) (.exec (π.pc code 97) (StorePre (π.pc code 97) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s ((π.pc code 97) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 97) 0 (.sib 4 none 0 (.d32 0x80))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[74, 4]
    (.letOp (n := 77) (.out (π.pc code 98) (movR64M64Effect (π.pc code 98) 0 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 78) (.exec (π.pc code 98) (LoadPre (π.pc code 98) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 98) + BitVec.ofNat 64 5)) 8) (movR64M64Effect (π.pc code 98) 0 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 79) (.exec (π.pc code 99) (StorePre (π.pc code 99) 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s ((π.pc code 99) + BitVec.ofNat 64 5)) 8) (movM64R64Effect (π.pc code 99) 0 (.sib 4 none 0 (.d8 0x78))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[77, 4]
    (.letOp (n := 80) (.out (π.pc code 100) (movR64M64Effect (π.pc code 100) 0 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 81) (.exec (π.pc code 100) (LoadPre (π.pc code 100) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 100) + BitVec.ofNat 64 4)) 8) (movR64M64Effect (π.pc code 100) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 82) (.out (π.pc code 101) (movR64M64Effect (π.pc code 101) 1 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 83) (.exec (π.pc code 101) (LoadPre (π.pc code 101) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 101) + BitVec.ofNat 64 5)) 8) (movR64M64Effect (π.pc code 101) 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 84) (.exec (π.pc code 102) (StorePre (π.pc code 102) 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s ((π.pc code 102) + BitVec.ofNat 64 5)) 8) (movM64R64Effect (π.pc code 102) 1 (.sib 4 none 0 (.d8 0x70))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[82, 4]
    (.letOp (n := 85) (.exec (π.pc code 103) (StorePre (π.pc code 103) 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x68)) s ((π.pc code 103) + BitVec.ofNat 64 5)) 8) (movM64R64Effect (π.pc code 103) 0 (.sib 4 none 0 (.d8 0x68))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[80, 4]
    (b9_1 π)))))))))))))))))))))))))))))))

@[cfg_block] def b8 (π : Placement) : Body Ram :=
  .letOp (n := 55) (.exec (π.pc code 77) (StorePre (π.pc code 77) 8 (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 77) + BitVec.ofNat 64 8)) 8) (movM64Imm32Effect (π.pc code 77) (.sib 4 none 0 .none) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 78) (StorePre (π.pc code 78) 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 78) + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect (π.pc code 78) (.sib 4 none 0 (.d8 0x8)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 79) (StorePre (π.pc code 79) 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 79) + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect (π.pc code 79) (.sib 4 none 0 (.d8 0x10)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 80) (StorePre (π.pc code 80) 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 80) + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect (π.pc code 80) (.sib 4 none 0 (.d8 0x18)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 81) (StorePre (π.pc code 81) 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 81) + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect (π.pc code 81) (.sib 4 none 0 (.d8 0x20)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 82) (StorePre (π.pc code 82) 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 82) + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect (π.pc code 82) (.sib 4 none 0 (.d8 0x28)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 83) (StorePre (π.pc code 83) 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 83) + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect (π.pc code 83) (.sib 4 none 0 (.d8 0x30)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 9, RegMap.args [(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] def b7 (π : Placement) : Body Ram :=
  .letOp (n := 55) (.out (π.pc code 57) (movR64M64Effect (π.pc code 57) 0 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 57) (LoadPre (π.pc code 57) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 57) + BitVec.ofNat 64 5)) 8) (movR64M64Effect (π.pc code 57) 0 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 58) (StorePre (π.pc code 58) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa0)) s ((π.pc code 58) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 58) 0 (.sib 4 none 0 (.d32 0xa0))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 58) (.out (π.pc code 59) (movR64M64Effect (π.pc code 59) 0 (.sib 4 none 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 59) (LoadPre (π.pc code 59) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 59) + BitVec.ofNat 64 5)) 8) (movR64M64Effect (π.pc code 59) 0 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 60) (StorePre (π.pc code 60) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x98)) s ((π.pc code 60) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 60) 0 (.sib 4 none 0 (.d32 0x98))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[58, 4]
    (.letOp (n := 61) (.out (π.pc code 61) (movR64M64Effect (π.pc code 61) 0 (.sib 4 none 0 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 61) (LoadPre (π.pc code 61) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 61) + BitVec.ofNat 64 5)) 8) (movR64M64Effect (π.pc code 61) 0 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.exec (π.pc code 62) (StorePre (π.pc code 62) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x90)) s ((π.pc code 62) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 62) 0 (.sib 4 none 0 (.d32 0x90))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[61, 4]
    (.letOp (n := 64) (.out (π.pc code 63) (movR64M64Effect (π.pc code 63) 0 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 63) (LoadPre (π.pc code 63) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 63) + BitVec.ofNat 64 5)) 8) (movR64M64Effect (π.pc code 63) 0 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 64) (StorePre (π.pc code 64) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s ((π.pc code 64) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 64) 0 (.sib 4 none 0 (.d32 0x88))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[64, 4]
    (.letOp (n := 67) (.out (π.pc code 65) (movR64M64Effect (π.pc code 65) 0 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 65) (LoadPre (π.pc code 65) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 65) + BitVec.ofNat 64 5)) 8) (movR64M64Effect (π.pc code 65) 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 69) (.exec (π.pc code 66) (StorePre (π.pc code 66) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s ((π.pc code 66) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 66) 0 (.sib 4 none 0 (.d32 0x80))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[67, 4]
    (.letOp (n := 70) (.out (π.pc code 67) (movR64M64Effect (π.pc code 67) 0 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 71) (.exec (π.pc code 67) (LoadPre (π.pc code 67) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 67) + BitVec.ofNat 64 5)) 8) (movR64M64Effect (π.pc code 67) 0 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 72) (.exec (π.pc code 68) (StorePre (π.pc code 68) 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s ((π.pc code 68) + BitVec.ofNat 64 5)) 8) (movM64R64Effect (π.pc code 68) 0 (.sib 4 none 0 (.d8 0x78))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[70, 4]
    (.letOp (n := 73) (.out (π.pc code 69) (movR64M64Effect (π.pc code 69) 0 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 74) (.exec (π.pc code 69) (LoadPre (π.pc code 69) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 69) + BitVec.ofNat 64 4)) 8) (movR64M64Effect (π.pc code 69) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 75) (.out (π.pc code 70) (movR64M64Effect (π.pc code 70) 1 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 76) (.exec (π.pc code 70) (LoadPre (π.pc code 70) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 70) + BitVec.ofNat 64 5)) 8) (movR64M64Effect (π.pc code 70) 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 77) (.exec (π.pc code 71) (StorePre (π.pc code 71) 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s ((π.pc code 71) + BitVec.ofNat 64 5)) 8) (movM64R64Effect (π.pc code 71) 1 (.sib 4 none 0 (.d8 0x70))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[75, 4]
    (.letOp (n := 78) (.exec (π.pc code 72) (StorePre (π.pc code 72) 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x68)) s ((π.pc code 72) + BitVec.ofNat 64 5)) 8) (movM64R64Effect (π.pc code 72) 0 (.sib 4 none 0 (.d8 0x68))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[73, 4]
    (.letOp (n := 79) (.out (π.pc code 73) (leaR64Effect (π.pc code 73) 6 (.sib 4 none 0 (.d8 0x68))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 80) (.exec (π.pc code 73) (fun s => s.RIP = (π.pc code 73)) (leaR64Effect (π.pc code 73) 6 (.sib 4 none 0 (.d8 0x68))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 81) (.out (π.pc code 74) (movR32Imm32Effect (π.pc code 74) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 82) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (movR32Imm32Effect (π.pc code 74) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 83) (.out (π.pc code 75) (movR64R64Effect (π.pc code 75) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 14] []) (.reg (.gpr 7))) #v[14]
    (.letOp (n := 84) (.exec (π.pc code 75) (fun s => s.RIP = (π.pc code 75)) (movR64R64Effect (π.pc code 75) 7 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 85) (.out (π.pc code 76) (callEffect (fun _ => (π.sym "sha256Compress")) (π.pc code 77)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 86) (.exec (π.pc code 76) (PushPre (π.pc code 76) 5) (callEffect (fun _ => (π.sym "sha256Compress")) (π.pc code 77)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 87) (.const ⟨64, π.pc code 77⟩) #v[]
    (.terminate (.call ⟨.fn "sha256Compress", RegMap.args [(0, 73), (1, 75), (2, 81), (3, 3), (4, 85), (5, 5), (6, 79), (7, 83), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 88⟩ { target := .local 8, kept := #v[], arity := rfl, guard := some (Fin.last 87) }))))))))))))))))))))))))))))))))))

@[cfg_block] def b6 (π : Placement) : Body Ram :=
  .letOp (n := 55) (.out (π.pc code 55) (cmpR64Imm8Effect (π.pc code 55) 15 0x7) (EffectPart.reads (.flag .CF) [.gpr 15] []) (.flag .CF)) #v[15]
    (.letOp (n := 56) (.out (π.pc code 55) (cmpR64Imm8Effect (π.pc code 55) 15 0x7) (EffectPart.reads (.flag .ZF) [.gpr 15] []) (.flag .ZF)) #v[15]
    (.letOp (n := 57) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (cmpR64Imm8Effect (π.pc code 55) 15 0x7) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 9, RegMap.args [(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 7, RegMap.args [(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] def b5 (π : Placement) : Body Ram :=
  .letOp (n := 55) (.out (π.pc code 40) (movR64R64Effect (π.pc code 40) 7 4) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (movR64R64Effect (π.pc code 40) 7 4) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 41) (leaR64Effect (π.pc code 41) 6 (.sib 4 none 0 (.d32 0xa8))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (leaR64Effect (π.pc code 41) 6 (.sib 4 none 0 (.d32 0xa8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 42) (movR32Imm32Effect (π.pc code 42) 5 1 0xd) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (movR32Imm32Effect (π.pc code 42) 5 1 0xd) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 43) (repMovsqEffect (π.pc code 43)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 1))) #v[57, 55, 59, 22]
    (.letOp (n := 62) (.exec (π.pc code 43) (RepPre (π.pc code 43) (RepMovsqPre (π.pc code 43))) (repMovsqEffect (π.pc code 43)) (Reg.operands [.gpr 6, .gpr 7, .gpr 1, .df] [])) #v[57, 55, 59, 22]
    (.letOp (n := 63) (.out (π.pc code 44) (leaR64Effect (π.pc code 44) 14 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (leaR64Effect (π.pc code 44) 14 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.out (π.pc code 45) (movzxR32M8Effect (π.pc code 45) 6 12 (.sib 4 none 0 (.d8 0x3f))) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 45) (LoadPre (π.pc code 45) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x3f)) s ((π.pc code 45) + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect (π.pc code 45) 6 12 (.sib 4 none 0 (.d8 0x3f))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.out (π.pc code 46) (movR64M64Effect (π.pc code 46) 13 (.sib 4 none 0 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 46) (LoadPre (π.pc code 46) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x60)) s ((π.pc code 46) + BitVec.ofNat 64 5)) 8) (movR64M64Effect (π.pc code 46) 13 (.sib 4 none 0 (.d8 0x60))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 69) (.out (π.pc code 47) (movR64R64Effect (π.pc code 47) 15 12) (EffectPart.reads (.reg (.gpr 15)) [.gpr 12] []) (.reg (.gpr 15))) #v[65]
    (.letOp (n := 70) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (movR64R64Effect (π.pc code 47) 15 12) (Reg.operands [.gpr 12] [])) #v[65]
    (.letOp (n := 71) (.out (π.pc code 48) (xorR64Imm8Effect (π.pc code 48) 15 0x3f) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[69]
    (.letOp (n := 72) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (xorR64Imm8Effect (π.pc code 48) 15 0x3f) (Reg.operands [.gpr 15] [])) #v[69]
    (.letOp (n := 73) (.exec (π.pc code 49) (StorePre (π.pc code 49) 5 (fun s => AddrMode.addr (.sib 4 (some 12) 0 .none) s ((π.pc code 49) + BitVec.ofNat 64 5)) 1) (movM8Imm8RexEffect (π.pc code 49) (.sib 4 (some 12) 0 .none) 0x80) (Reg.operands [.gpr 4, .gpr 12] [])) #v[4, 65]
    (.letOp (n := 74) (.out (π.pc code 50) (leaR64Effect (π.pc code 50) 7 (.sib 4 (some 12) 0 .none)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4, .gpr 12] []) (.reg (.gpr 7))) #v[4, 65]
    (.letOp (n := 75) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (leaR64Effect (π.pc code 50) 7 (.sib 4 (some 12) 0 .none)) (Reg.operands [.gpr 4, .gpr 12] [])) #v[4, 65]
    (.letOp (n := 76) (.out (π.pc code 51) (incR64Effect (π.pc code 51) 7) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 7))) #v[74]
    (.letOp (n := 77) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (incR64Effect (π.pc code 51) 7) (Reg.operands [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[74]
    (.letOp (n := 78) (.out (π.pc code 52) (xorR32R32Effect (π.pc code 52) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 79) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (xorR32R32Effect (π.pc code 52) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 80) (.out (π.pc code 53) (movR64R64Effect (π.pc code 53) 2 15) (EffectPart.reads (.reg (.gpr 2)) [.gpr 15] []) (.reg (.gpr 2))) #v[71]
    (.letOp (n := 81) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (movR64R64Effect (π.pc code 53) 2 15) (Reg.operands [.gpr 15] [])) #v[71]
    (.letOp (n := 82) (.out (π.pc code 54) (callEffect (callMemPtr (π.pc code 54) (.rip (π.rel32 code 3))) ((π.pc code 54) + BitVec.ofNat 64 (callMemLen (.rip (π.rel32 code 3))))) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 83) (.exec (π.pc code 54) (GoesTo (CallMemPre (π.pc code 54) (.rip (π.rel32 code 3))) (callEffect (callMemPtr (π.pc code 54) (.rip (π.rel32 code 3))) ((π.pc code 54) + BitVec.ofNat 64 (callMemLen (.rip (π.rel32 code 3))))) (π.sym "memset")) (callEffect (callMemPtr (π.pc code 54) (.rip (π.rel32 code 3))) ((π.pc code 54) + BitVec.ofNat 64 (callMemLen (.rip (π.rel32 code 3))))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 84) (.const ⟨64, π.pc code 55⟩) #v[]
    (.terminate (.call ⟨.fn "memset", RegMap.args [(0, 0), (1, 61), (2, 80), (3, 3), (4, 82), (5, 5), (6, 78), (7, 76), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (15, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 85⟩ { target := .local 6, kept := #v[], arity := rfl, guard := some (Fin.last 84) })))))))))))))))))))))))))))))))

@[cfg_block] def b4 (π : Placement) : Body Ram :=
  .letOp (n := 55) (.exec (π.pc code 35) (StorePre (π.pc code 35) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe7)) s ((π.pc code 35) + BitVec.ofNat 64 8)) 1) (movM8R8Effect (π.pc code 35) 8 14 (.sib 4 none 0 (.d32 0xe7))) (Reg.operands [.gpr 14, .gpr 4] [])) #v[14, 4]
    (.letOp (n := 56) (.out (π.pc code 36) (leaR64Effect (π.pc code 36) 7 (.sib 4 none 0 (.d32 0xa8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (leaR64Effect (π.pc code 36) 7 (.sib 4 none 0 (.d32 0xa8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 37) (movR64R64Effect (π.pc code 37) 6 15) (EffectPart.reads (.reg (.gpr 6)) [.gpr 15] []) (.reg (.gpr 6))) #v[15]
    (.letOp (n := 59) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (movR64R64Effect (π.pc code 37) 6 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 60) (.out (π.pc code 38) (movR64R64Effect (π.pc code 38) 2 14) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14] []) (.reg (.gpr 2))) #v[14]
    (.letOp (n := 61) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (movR64R64Effect (π.pc code 38) 2 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 62) (.out (π.pc code 39) (callEffect (callMemPtr (π.pc code 39) (.rip (π.rel32 code 2))) ((π.pc code 39) + BitVec.ofNat 64 (callMemLen (.rip (π.rel32 code 2))))) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 63) (.exec (π.pc code 39) (GoesTo (CallMemPre (π.pc code 39) (.rip (π.rel32 code 2))) (callEffect (callMemPtr (π.pc code 39) (.rip (π.rel32 code 2))) ((π.pc code 39) + BitVec.ofNat 64 (callMemLen (.rip (π.rel32 code 2))))) (π.sym "memcpy")) (callEffect (callMemPtr (π.pc code 39) (.rip (π.rel32 code 2))) ((π.pc code 39) + BitVec.ofNat 64 (callMemLen (.rip (π.rel32 code 2))))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 64) (.const ⟨64, π.pc code 40⟩) #v[]
    (.terminate (.call ⟨.fn "memcpy", RegMap.args [(0, 0), (1, 1), (2, 60), (3, 3), (4, 62), (5, 5), (6, 58), (7, 56), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ { target := .local 5, kept := #v[], arity := rfl, guard := some (Fin.last 64) })))))))))))

@[cfg_block] def b3 (π : Placement) : Body Ram :=
  .letOp (n := 55) (.out (π.pc code 26) (leaR64Effect (π.pc code 26) 7 (.sib 4 none 0 (.d32 0xe8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (leaR64Effect (π.pc code 26) 7 (.sib 4 none 0 (.d32 0xe8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 27) (movR64R64Effect (π.pc code 27) 2 14) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14] []) (.reg (.gpr 2))) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (movR64R64Effect (π.pc code 27) 2 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 59) (.out (π.pc code 28) (shrR64Effect (π.pc code 28) 4 2 6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (shrR64Effect (π.pc code 28) 4 2 6) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 29) (movR64Imm64Effect (π.pc code 29) 15 0x7fffffffffffffc0) (EffectPart.reads (.reg (.gpr 15)) [] []) (.reg (.gpr 15))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (movR64Imm64Effect (π.pc code 29) 15 0x7fffffffffffffc0) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 30) (andR64R64Effect (π.pc code 30) 15 14) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .gpr 14] []) (.reg (.gpr 15))) #v[61, 14]
    (.letOp (n := 64) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (andR64R64Effect (π.pc code 30) 15 14) (Reg.operands [.gpr 15, .gpr 14] [])) #v[61, 14]
    (.letOp (n := 65) (.out (π.pc code 31) (andR32Imm8Effect (π.pc code 31) 4 14 0x3f) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14] []) (.reg (.gpr 14))) #v[14]
    (.letOp (n := 66) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (andR32Imm8Effect (π.pc code 31) 4 14 0x3f) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 67) (.out (π.pc code 32) (addR64R64Effect (π.pc code 32) 15 6) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .gpr 6] []) (.reg (.gpr 15))) #v[63, 6]
    (.letOp (n := 68) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (addR64R64Effect (π.pc code 32) 15 6) (Reg.operands [.gpr 15, .gpr 6] [])) #v[63, 6]
    (.letOp (n := 69) (.exec (π.pc code 33) (StorePre (π.pc code 33) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x108)) s ((π.pc code 33) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 33) 2 (.sib 4 none 0 (.d32 0x108))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[59, 4]
    (.letOp (n := 70) (.out (π.pc code 34) (callEffect (fun _ => (π.sym "sha256Compress")) (π.pc code 35)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 71) (.exec (π.pc code 34) (PushPre (π.pc code 34) 5) (callEffect (fun _ => (π.sym "sha256Compress")) (π.pc code 35)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 72) (.const ⟨64, π.pc code 35⟩) #v[]
    (.terminate (.call ⟨.fn "sha256Compress", RegMap.args [(0, 0), (1, 1), (2, 59), (3, 3), (4, 70), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 65), (15, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩ { target := .local 4, kept := #v[], arity := rfl, guard := some (Fin.last 72) })))))))))))))))))))

@[cfg_block] def b2 (π : Placement) : Body Ram :=
  .letOp (n := 55) (.exec (π.pc code 24) (StorePre (π.pc code 24) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe7)) s ((π.pc code 24) + BitVec.ofNat 64 8)) 1) (movM8R8Effect (π.pc code 24) 8 14 (.sib 4 none 0 (.d32 0xe7))) (Reg.operands [.gpr 14, .gpr 4] [])) #v[14, 4]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] def b1 (π : Placement) : Body Ram :=
  .letOp (n := 55) (.out (π.pc code 21) (leaR64Effect (π.pc code 21) 7 (.sib 4 none 0 (.d32 0xa8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (leaR64Effect (π.pc code 21) 7 (.sib 4 none 0 (.d32 0xa8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 22) (movR64R64Effect (π.pc code 22) 2 14) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14] []) (.reg (.gpr 2))) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (movR64R64Effect (π.pc code 22) 2 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 59) (.out (π.pc code 23) (callEffect (callMemPtr (π.pc code 23) (.rip (π.rel32 code 0))) ((π.pc code 23) + BitVec.ofNat 64 (callMemLen (.rip (π.rel32 code 0))))) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 23) (GoesTo (CallMemPre (π.pc code 23) (.rip (π.rel32 code 0))) (callEffect (callMemPtr (π.pc code 23) (.rip (π.rel32 code 0))) ((π.pc code 23) + BitVec.ofNat 64 (callMemLen (.rip (π.rel32 code 0))))) (π.sym "memcpy")) (callEffect (callMemPtr (π.pc code 23) (.rip (π.rel32 code 0))) ((π.pc code 23) + BitVec.ofNat 64 (callMemLen (.rip (π.rel32 code 0))))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 24⟩) #v[]
    (.terminate (.call ⟨.fn "memcpy", RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 59), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 2, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] def b0_1 (_π : Placement) : Body Ram 90 :=
  .letOp (n := 90) (.pure (condOp 7)) #v[87, 88]
    (.terminate (.condBr (Fin.last 90) ⟨.local 3, RegMap.args [(0, 82), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (16, 87), (19, 88), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 91⟩ ⟨.local 1, RegMap.args [(0, 82), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (16, 87), (19, 88), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 91⟩))

@[cfg_block] def b0 (π : Placement) : Body Ram :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (PushPre (π.pc code 0) 2) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 58) (.exec (π.pc code 1) (PushPre (π.pc code 1) 2) (pushR64Effect (π.pc code 1) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[57, 13]
    (.letOp (n := 60) (.exec (π.pc code 2) (PushPre (π.pc code 2) 2) (pushR64Effect (π.pc code 2) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[57, 13]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[59, 12]
    (.letOp (n := 62) (.exec (π.pc code 3) (PushPre (π.pc code 3) 2) (pushR64Effect (π.pc code 3) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[59, 12]
    (.letOp (n := 63) (.out (π.pc code 4) (pushR64Effect (π.pc code 4) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[61, 3]
    (.letOp (n := 64) (.exec (π.pc code 4) (PushPre (π.pc code 4) 1) (pushR64Effect (π.pc code 4) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[61, 3]
    (.letOp (n := 65) (.out (π.pc code 5) (subR64Imm32Effect (π.pc code 5) 4 0x110) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (subR64Imm32Effect (π.pc code 5) 4 0x110) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 6) (movR64R64Effect (π.pc code 6) 3 2) (EffectPart.reads (.reg (.gpr 3)) [.gpr 2] []) (.reg (.gpr 3))) #v[2]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR64R64Effect (π.pc code 6) 3 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 69) (.out (π.pc code 7) (movR64R64Effect (π.pc code 7) 14 6) (EffectPart.reads (.reg (.gpr 14)) [.gpr 6] []) (.reg (.gpr 14))) #v[6]
    (.letOp (n := 70) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (movR64R64Effect (π.pc code 7) 14 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 71) (.out (π.pc code 8) (movR64R64Effect (π.pc code 8) 6 7) (EffectPart.reads (.reg (.gpr 6)) [.gpr 7] []) (.reg (.gpr 6))) #v[7]
    (.letOp (n := 72) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movR64R64Effect (π.pc code 8) 6 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 73) (.out (π.pc code 9) (movR64Imm64Effect (π.pc code 9) 0 0x5be0cd191f83d9ab) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 74) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (movR64Imm64Effect (π.pc code 9) 0 0x5be0cd191f83d9ab) (Reg.operands [] [])) #v[]
    (.letOp (n := 75) (.exec (π.pc code 10) (StorePre (π.pc code 10) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x100)) s ((π.pc code 10) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 10) 0 (.sib 4 none 0 (.d32 0x100))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[73, 65]
    (.letOp (n := 76) (.out (π.pc code 11) (movR64Imm64Effect (π.pc code 11) 0 0x9b05688c510e527f) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 77) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (movR64Imm64Effect (π.pc code 11) 0 0x9b05688c510e527f) (Reg.operands [] [])) #v[]
    (.letOp (n := 78) (.exec (π.pc code 12) (StorePre (π.pc code 12) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xf8)) s ((π.pc code 12) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 12) 0 (.sib 4 none 0 (.d32 0xf8))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[76, 65]
    (.letOp (n := 79) (.out (π.pc code 13) (movR64Imm64Effect (π.pc code 13) 0 0xa54ff53a3c6ef372) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 80) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (movR64Imm64Effect (π.pc code 13) 0 0xa54ff53a3c6ef372) (Reg.operands [] [])) #v[]
    (.letOp (n := 81) (.exec (π.pc code 14) (StorePre (π.pc code 14) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xf0)) s ((π.pc code 14) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 14) 0 (.sib 4 none 0 (.d32 0xf0))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[79, 65]
    (.letOp (n := 82) (.out (π.pc code 15) (movR64Imm64Effect (π.pc code 15) 0 0xbb67ae856a09e667) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 83) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR64Imm64Effect (π.pc code 15) 0 0xbb67ae856a09e667) (Reg.operands [] [])) #v[]
    (.letOp (n := 84) (.exec (π.pc code 16) (StorePre (π.pc code 16) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe8)) s ((π.pc code 16) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 16) 0 (.sib 4 none 0 (.d32 0xe8))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[82, 65]
    (.letOp (n := 85) (.exec (π.pc code 17) (StorePre (π.pc code 17) 12 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x108)) s ((π.pc code 17) + BitVec.ofNat 64 12)) 8) (movM64Imm32Effect (π.pc code 17) (.sib 4 none 0 (.d32 0x108)) 0x0) (Reg.operands [.gpr 4] [])) #v[65]
    (.letOp (n := 86) (.exec (π.pc code 18) (StorePre (π.pc code 18) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe7)) s ((π.pc code 18) + BitVec.ofNat 64 8)) 1) (movM8Imm8Effect (π.pc code 18) (.sib 4 none 0 (.d32 0xe7)) 0x0) (Reg.operands [.gpr 4] [])) #v[65]
    (.letOp (n := 87) (.out (π.pc code 19) (cmpR64Imm8Effect (π.pc code 19) 14 0x3f) (EffectPart.reads (.flag .CF) [.gpr 14] []) (.flag .CF)) #v[69]
    (.letOp (n := 88) (.out (π.pc code 19) (cmpR64Imm8Effect (π.pc code 19) 14 0x3f) (EffectPart.reads (.flag .ZF) [.gpr 14] []) (.flag .ZF)) #v[69]
    (.letOp (n := 89) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (cmpR64Imm8Effect (π.pc code 19) 14 0x3f) (Reg.operands [.gpr 14] [])) #v[69]
    (b0_1 π)))))))))))))))))))))))))))))))))))

def blockTable (π : Placement) : Table (Body Ram) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) .nil) (.node (b5 π) (.node
    (b9 π) .nil .nil) .nil)) (.node (b2 π) (.node (b4 π) (.node (b8 π) .nil .nil) .nil) (.node
    (b6 π) (.node (b10 π) .nil .nil) .nil)))

def ir (π : Placement) : Func Ram where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

def fn : LiftedFn Ram := ⟨"sha256Digest", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

abbrev block_0x101bf0 : Nat := 0
abbrev block_0x101c6b : Nat := 1
abbrev block_0x101c7c : Nat := 2
abbrev block_0x101c86 : Nat := 3
abbrev block_0x101cb6 : Nat := 4
abbrev block_0x101cd2 : Nat := 5
abbrev block_0x101d13 : Nat := 6
abbrev block_0x101d1d : Nat := 7
abbrev block_0x101d8d : Nat := 8
abbrev block_0x101dcb : Nat := 9
abbrev block_0x101e49 : Nat := 10

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 11 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 11 (by kernel_decide)

end X86Proofs.UserProofs.Sha256Digest.Lifted.Fn.sha256Digest
