/- Frozen by tools/userproofs/userproofs.py from tools/lift/lift.py's lift (lean-x86-proofs 9f826d776ba8); not regenerated. -/

import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Lift.BareMachine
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
import X86Proofs.UserProofs.Sha256Digest.Lifted.Fn.sha256Digest
import X86Proofs.UserProofs.Sha256Digest.Lifted.Fn.sha256Digest.Env
import X86Proofs.VM.Blocks
import X86Proofs.VM.Instrs
import X86Proofs.VM.Pcrel
import X86Proofs.VM.Placed

namespace X86Proofs.UserProofs.Sha256Digest.Lifted.Fn.sha256Digest

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM

private theorem spec_488DBC24A8000000 [Bindings] (p : BitVec 64) :
    InstrSpec p [0x48, 0x8D, 0xBC, 0x24, 0xA8, 0x00, 0x00, 0x00] (fun s => s.RIP = p) (leaR64Effect p 7 (.sib 4 none 0 (.d32 0xa8)))
      [.gpr 4] [] [.reg 7, .rip] :=
  ((leaR64Effect_footprint p 7 (.sib 4 none 0 (.d32 0xa8))).toInstrSpec (lea_r64_effect_step p 0x48 (by kernel_decide) 7 (.sib 4 none 0 (.d32 0xa8)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) pre_rip)

private theorem spec_4C89F2 [Bindings] (p : BitVec 64) :
    InstrSpec p [0x4C, 0x89, 0xF2] (fun s => s.RIP = p) (movR64R64Effect p 2 14)
      [.gpr 14] [] [.reg 2, .rip] :=
  ((movR64R64Effect_footprint p 2 14).toInstrSpec (mov_r64_r64_effect_step p 0x4c 0xf2 (by kernel_decide) (by kernel_decide)) pre_rip)

private theorem spec_4488B424E7000000 [Bindings] (p : BitVec 64) :
    InstrSpec p [0x44, 0x88, 0xB4, 0x24, 0xE7, 0x00, 0x00, 0x00] (StorePre p 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe7)) s (p + BitVec.ofNat 64 8)) 1) (movM8R8Effect p 8 14 (.sib 4 none 0 (.d32 0xe7)))
      [.gpr 14, .gpr 4] [] [.rip] :=
  ((movM8R8Effect_footprint p 8 14 (.sib 4 none 0 (.d32 0xe7))).toInstrSpec (mov_m8_r8_rex_effect_step p 0x44 (by kernel_decide) 6 (.sib 4 none 0 (.d32 0xe7)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (StorePre.of_addr rfl))

private theorem spec_488B442430 [Bindings] (p : BitVec 64) :
    InstrSpec p [0x48, 0x8B, 0x44, 0x24, 0x30] (LoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s (p + BitVec.ofNat 64 5)) 8) (movR64M64Effect p 0 (.sib 4 none 0 (.d8 0x30)))
      [.gpr 4] [] [.reg 0, .rip] :=
  ((movR64M64Effect_footprint p 0 (.sib 4 none 0 (.d8 0x30))).toInstrSpec (mov_r64_m64_effect_step p 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x30)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (LoadPre.of_addr rfl))

private theorem spec_4889842498000000 [Bindings] (p : BitVec 64) :
    InstrSpec p [0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00] (StorePre p 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x98)) s (p + BitVec.ofNat 64 8)) 8) (movM64R64Effect p 0 (.sib 4 none 0 (.d32 0x98)))
      [.gpr 0, .gpr 4] [] [.rip] :=
  ((movM64R64Effect_footprint p 0 (.sib 4 none 0 (.d32 0x98))).toInstrSpec (mov_m64_r64_effect_step p 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d32 0x98)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (StorePre.of_addr rfl))

private theorem spec_488B442428 [Bindings] (p : BitVec 64) :
    InstrSpec p [0x48, 0x8B, 0x44, 0x24, 0x28] (LoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s (p + BitVec.ofNat 64 5)) 8) (movR64M64Effect p 0 (.sib 4 none 0 (.d8 0x28)))
      [.gpr 4] [] [.reg 0, .rip] :=
  ((movR64M64Effect_footprint p 0 (.sib 4 none 0 (.d8 0x28))).toInstrSpec (mov_r64_m64_effect_step p 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x28)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (LoadPre.of_addr rfl))

private theorem spec_4889842490000000 [Bindings] (p : BitVec 64) :
    InstrSpec p [0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00] (StorePre p 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x90)) s (p + BitVec.ofNat 64 8)) 8) (movM64R64Effect p 0 (.sib 4 none 0 (.d32 0x90)))
      [.gpr 0, .gpr 4] [] [.rip] :=
  ((movM64R64Effect_footprint p 0 (.sib 4 none 0 (.d32 0x90))).toInstrSpec (mov_m64_r64_effect_step p 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d32 0x90)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (StorePre.of_addr rfl))

private theorem spec_488B442420 [Bindings] (p : BitVec 64) :
    InstrSpec p [0x48, 0x8B, 0x44, 0x24, 0x20] (LoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s (p + BitVec.ofNat 64 5)) 8) (movR64M64Effect p 0 (.sib 4 none 0 (.d8 0x20)))
      [.gpr 4] [] [.reg 0, .rip] :=
  ((movR64M64Effect_footprint p 0 (.sib 4 none 0 (.d8 0x20))).toInstrSpec (mov_r64_m64_effect_step p 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (LoadPre.of_addr rfl))

private theorem spec_4889842488000000 [Bindings] (p : BitVec 64) :
    InstrSpec p [0x48, 0x89, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00] (StorePre p 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s (p + BitVec.ofNat 64 8)) 8) (movM64R64Effect p 0 (.sib 4 none 0 (.d32 0x88)))
      [.gpr 0, .gpr 4] [] [.rip] :=
  ((movM64R64Effect_footprint p 0 (.sib 4 none 0 (.d32 0x88))).toInstrSpec (mov_m64_r64_effect_step p 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d32 0x88)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (StorePre.of_addr rfl))

private theorem spec_488B442418 [Bindings] (p : BitVec 64) :
    InstrSpec p [0x48, 0x8B, 0x44, 0x24, 0x18] (LoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (p + BitVec.ofNat 64 5)) 8) (movR64M64Effect p 0 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 4] [] [.reg 0, .rip] :=
  ((movR64M64Effect_footprint p 0 (.sib 4 none 0 (.d8 0x18))).toInstrSpec (mov_r64_m64_effect_step p 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (LoadPre.of_addr rfl))

private theorem spec_4889842480000000 [Bindings] (p : BitVec 64) :
    InstrSpec p [0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00] (StorePre p 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s (p + BitVec.ofNat 64 8)) 8) (movM64R64Effect p 0 (.sib 4 none 0 (.d32 0x80)))
      [.gpr 0, .gpr 4] [] [.rip] :=
  ((movM64R64Effect_footprint p 0 (.sib 4 none 0 (.d32 0x80))).toInstrSpec (mov_m64_r64_effect_step p 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d32 0x80)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (StorePre.of_addr rfl))

private theorem spec_488B442410 [Bindings] (p : BitVec 64) :
    InstrSpec p [0x48, 0x8B, 0x44, 0x24, 0x10] (LoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s (p + BitVec.ofNat 64 5)) 8) (movR64M64Effect p 0 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 4] [] [.reg 0, .rip] :=
  ((movR64M64Effect_footprint p 0 (.sib 4 none 0 (.d8 0x10))).toInstrSpec (mov_r64_m64_effect_step p 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (LoadPre.of_addr rfl))

private theorem spec_4889442478 [Bindings] (p : BitVec 64) :
    InstrSpec p [0x48, 0x89, 0x44, 0x24, 0x78] (StorePre p 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s (p + BitVec.ofNat 64 5)) 8) (movM64R64Effect p 0 (.sib 4 none 0 (.d8 0x78)))
      [.gpr 0, .gpr 4] [] [.rip] :=
  ((movM64R64Effect_footprint p 0 (.sib 4 none 0 (.d8 0x78))).toInstrSpec (mov_m64_r64_effect_step p 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x78)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (StorePre.of_addr rfl))

private theorem spec_488B0424 [Bindings] (p : BitVec 64) :
    InstrSpec p [0x48, 0x8B, 0x04, 0x24] (LoadPre p (fun s => AddrMode.addr (.sib 4 none 0 .none) s (p + BitVec.ofNat 64 4)) 8) (movR64M64Effect p 0 (.sib 4 none 0 .none))
      [.gpr 4] [] [.reg 0, .rip] :=
  ((movR64M64Effect_footprint p 0 (.sib 4 none 0 .none)).toInstrSpec (mov_r64_m64_effect_step p 0x48 (by kernel_decide) 0 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (LoadPre.of_addr rfl))

private theorem spec_488B4C2408 [Bindings] (p : BitVec 64) :
    InstrSpec p [0x48, 0x8B, 0x4C, 0x24, 0x08] (LoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s (p + BitVec.ofNat 64 5)) 8) (movR64M64Effect p 1 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 4] [] [.reg 1, .rip] :=
  ((movR64M64Effect_footprint p 1 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (mov_r64_m64_effect_step p 0x48 (by kernel_decide) 1 (.sib 4 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (LoadPre.of_addr rfl))

private theorem spec_48894C2470 [Bindings] (p : BitVec 64) :
    InstrSpec p [0x48, 0x89, 0x4C, 0x24, 0x70] (StorePre p 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s (p + BitVec.ofNat 64 5)) 8) (movM64R64Effect p 1 (.sib 4 none 0 (.d8 0x70)))
      [.gpr 1, .gpr 4] [] [.rip] :=
  ((movM64R64Effect_footprint p 1 (.sib 4 none 0 (.d8 0x70))).toInstrSpec (mov_m64_r64_effect_step p 0x48 (by kernel_decide) 1 (.sib 4 none 0 (.d8 0x70)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (StorePre.of_addr rfl))

private theorem spec_4889442468 [Bindings] (p : BitVec 64) :
    InstrSpec p [0x48, 0x89, 0x44, 0x24, 0x68] (StorePre p 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x68)) s (p + BitVec.ofNat 64 5)) 8) (movM64R64Effect p 0 (.sib 4 none 0 (.d8 0x68)))
      [.gpr 0, .gpr 4] [] [.rip] :=
  ((movM64R64Effect_footprint p 0 (.sib 4 none 0 (.d8 0x68))).toInstrSpec (mov_m64_r64_effect_step p 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x68)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (StorePre.of_addr rfl))

private theorem spec_488D742468 [Bindings] (p : BitVec 64) :
    InstrSpec p [0x48, 0x8D, 0x74, 0x24, 0x68] (fun s => s.RIP = p) (leaR64Effect p 6 (.sib 4 none 0 (.d8 0x68)))
      [.gpr 4] [] [.reg 6, .rip] :=
  ((leaR64Effect_footprint p 6 (.sib 4 none 0 (.d8 0x68))).toInstrSpec (lea_r64_effect_step p 0x48 (by kernel_decide) 6 (.sib 4 none 0 (.d8 0x68)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) pre_rip)

private theorem spec_BA01000000 [Bindings] (p : BitVec 64) :
    InstrSpec p [0xBA, 0x01, 0x00, 0x00, 0x00] (fun s => s.RIP = p) (movR32Imm32Effect p 5 2 0x1)
      [] [] [.reg 2, .rip] :=
  ((movR32Imm32Effect_footprint p 5 2 0x1).toInstrSpec (mov_r32_imm32_effect_step p 0xba (by kernel_decide) 0x1) pre_rip)

private theorem spec_4C89F7 [Bindings] (p : BitVec 64) :
    InstrSpec p [0x4C, 0x89, 0xF7] (fun s => s.RIP = p) (movR64R64Effect p 7 14)
      [.gpr 14] [] [.reg 7, .rip] :=
  ((movR64R64Effect_footprint p 7 14).toInstrSpec (mov_r64_r64_effect_step p 0x4c 0xf7 (by kernel_decide) (by kernel_decide)) pre_rip)

noncomputable def o_b0_0 (π : Placement) : Ops (OpOn Ram) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (PushPre (π.pc code 0) 2) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.nil))

theorem instr_b0_0 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) bareMachine cm blockCode (entryMap (live 0)) (π.pc code 0)
      [0x41, 0x57] (o_b0_0 π)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1) := by
  have f0 : InstrSpec (π.pc code 0) [0x41, 0x57] (PushPre (π.pc code 0) 2) (pushR64Effect (π.pc code 0) 2 15)
      [.gpr 4, .gpr 15] [] [.reg 4, .rip] :=
    ((pushR64Effect_footprint (π.pc code 0) 2 15).toInstrSpec (push_r64_rex_effect_step (π.pc code 0) 0x41 0x57 (by kernel_decide) (by kernel_decide)) (StorePre.of_stateOf (by lift_reads)))
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0.facts (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 1) f0.facts (InstrSpec.runsEffect f0 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_1 (π : Placement) : Ops (OpOn Ram) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 58) (.exec (π.pc code 1) (PushPre (π.pc code 1) 2) (pushR64Effect (π.pc code 1) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.nil))

theorem instr_b0_1 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) bareMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1)
      [0x41, 0x56] (o_b0_1 π)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 2) := by
  have f1 : InstrSpec (π.pc code 1) [0x41, 0x56] (PushPre (π.pc code 1) 2) (pushR64Effect (π.pc code 1) 2 14)
      [.gpr 4, .gpr 14] [] [.reg 4, .rip] :=
    ((pushR64Effect_footprint (π.pc code 1) 2 14).toInstrSpec (push_r64_rex_effect_step (π.pc code 1) 0x41 0x56 (by kernel_decide) (by kernel_decide)) (StorePre.of_stateOf (by lift_reads)))
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1.facts (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 2) f1.facts (InstrSpec.runsEffect f1 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_2 (π : Placement) : Ops (OpOn Ram) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[57, 13]
    (.letOp (n := 60) (.exec (π.pc code 2) (PushPre (π.pc code 2) 2) (pushR64Effect (π.pc code 2) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[57, 13]
    (.nil))

theorem instr_b0_2 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) bareMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 2)
      [0x41, 0x55] (o_b0_2 π)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 3) := by
  have f2 : InstrSpec (π.pc code 2) [0x41, 0x55] (PushPre (π.pc code 2) 2) (pushR64Effect (π.pc code 2) 2 13)
      [.gpr 4, .gpr 13] [] [.reg 4, .rip] :=
    ((pushR64Effect_footprint (π.pc code 2) 2 13).toInstrSpec (push_r64_rex_effect_step (π.pc code 2) 0x41 0x55 (by kernel_decide) (by kernel_decide)) (StorePre.of_stateOf (by lift_reads)))
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2.facts (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 3) f2.facts (InstrSpec.runsEffect f2 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_3 (π : Placement) : Ops (OpOn Ram) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[59, 12]
    (.letOp (n := 62) (.exec (π.pc code 3) (PushPre (π.pc code 3) 2) (pushR64Effect (π.pc code 3) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[59, 12]
    (.nil))

theorem instr_b0_3 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) bareMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 3)
      [0x41, 0x54] (o_b0_3 π)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 4) := by
  have f3 : InstrSpec (π.pc code 3) [0x41, 0x54] (PushPre (π.pc code 3) 2) (pushR64Effect (π.pc code 3) 2 12)
      [.gpr 4, .gpr 12] [] [.reg 4, .rip] :=
    ((pushR64Effect_footprint (π.pc code 3) 2 12).toInstrSpec (push_r64_rex_effect_step (π.pc code 3) 0x41 0x54 (by kernel_decide) (by kernel_decide)) (StorePre.of_stateOf (by lift_reads)))
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3.facts (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 4) f3.facts (InstrSpec.runsEffect f3 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_4 (π : Placement) : Ops (OpOn Ram) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 4) (pushR64Effect (π.pc code 4) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[61, 3]
    (.letOp (n := 64) (.exec (π.pc code 4) (PushPre (π.pc code 4) 1) (pushR64Effect (π.pc code 4) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[61, 3]
    (.nil))

theorem instr_b0_4 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) bareMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 4)
      [0x53] (o_b0_4 π)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 5) := by
  have f4 : InstrSpec (π.pc code 4) [0x53] (PushPre (π.pc code 4) 1) (pushR64Effect (π.pc code 4) 1 3)
      [.gpr 4, .gpr 3] [] [.reg 4, .rip] :=
    ((pushR64Effect_footprint (π.pc code 4) 1 3).toInstrSpec (push_r64_effect_step (π.pc code 4) 0x53 (by kernel_decide)) (StorePre.of_stateOf (by lift_reads)))
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4.facts (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 5) f4.facts (InstrSpec.runsEffect f4 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_5 (π : Placement) : Ops (OpOn Ram) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 5) (subR64Imm32Effect (π.pc code 5) 4 0x110) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (subR64Imm32Effect (π.pc code 5) 4 0x110) (Reg.operands [.gpr 4] [])) #v[63]
    (.nil))

theorem instr_b0_5 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) bareMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 5)
      [0x48, 0x81, 0xEC, 0x10, 0x01, 0x00, 0x00] (o_b0_5 π)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 65), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 6) := by
  have f5 : InstrSpec (π.pc code 5) [0x48, 0x81, 0xEC, 0x10, 0x01, 0x00, 0x00] (fun s => s.RIP = (π.pc code 5)) (subR64Imm32Effect (π.pc code 5) 4 0x110)
      [.gpr 4] [] [.reg 4, .flags, .rip] :=
    ((subR64Imm32Effect_footprint (π.pc code 5) 4 0x110).toInstrSpec (sub_r64_imm32_effect_step (π.pc code 5) 0x48 0xec 0x110 (by kernel_decide) (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5.facts (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 65), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 6) f5.facts (InstrSpec.runsEffect f5 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_6 (π : Placement) : Ops (OpOn Ram) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 6) (movR64R64Effect (π.pc code 6) 3 2) (EffectPart.reads (.reg (.gpr 3)) [.gpr 2] []) (.reg (.gpr 3))) #v[2]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR64R64Effect (π.pc code 6) 3 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b0_6 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) bareMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 65), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 6)
      [0x48, 0x89, 0xD3] (o_b0_6 π)
      rmap%[(1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 7) := by
  have f6 : InstrSpec (π.pc code 6) [0x48, 0x89, 0xD3] (fun s => s.RIP = (π.pc code 6)) (movR64R64Effect (π.pc code 6) 3 2)
      [.gpr 2] [] [.reg 3, .rip] :=
    ((movR64R64Effect_footprint (π.pc code 6) 3 2).toInstrSpec (mov_r64_r64_effect_step (π.pc code 6) 0x48 0xd3 (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6.facts (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 7) f6.facts (InstrSpec.runsEffect f6 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_7 (π : Placement) : Ops (OpOn Ram) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 7) (movR64R64Effect (π.pc code 7) 14 6) (EffectPart.reads (.reg (.gpr 14)) [.gpr 6] []) (.reg (.gpr 14))) #v[6]
    (.letOp (n := 70) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (movR64R64Effect (π.pc code 7) 14 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b0_7 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) bareMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 7)
      [0x49, 0x89, 0xF6] (o_b0_7 π)
      rmap%[(1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 8) := by
  have f7 : InstrSpec (π.pc code 7) [0x49, 0x89, 0xF6] (fun s => s.RIP = (π.pc code 7)) (movR64R64Effect (π.pc code 7) 14 6)
      [.gpr 6] [] [.reg 14, .rip] :=
    ((movR64R64Effect_footprint (π.pc code 7) 14 6).toInstrSpec (mov_r64_r64_effect_step (π.pc code 7) 0x49 0xf6 (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7.facts (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 8) f7.facts (InstrSpec.runsEffect f7 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_8 (π : Placement) : Ops (OpOn Ram) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 8) (movR64R64Effect (π.pc code 8) 6 7) (EffectPart.reads (.reg (.gpr 6)) [.gpr 7] []) (.reg (.gpr 6))) #v[7]
    (.letOp (n := 72) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movR64R64Effect (π.pc code 8) 6 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b0_8 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) bareMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 8)
      [0x48, 0x89, 0xFE] (o_b0_8 π)
      rmap%[(1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 9) := by
  have f8 : InstrSpec (π.pc code 8) [0x48, 0x89, 0xFE] (fun s => s.RIP = (π.pc code 8)) (movR64R64Effect (π.pc code 8) 6 7)
      [.gpr 7] [] [.reg 6, .rip] :=
    ((movR64R64Effect_footprint (π.pc code 8) 6 7).toInstrSpec (mov_r64_r64_effect_step (π.pc code 8) 0x48 0xfe (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f8.facts (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 9) f8.facts (InstrSpec.runsEffect f8 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_9 (π : Placement) : Ops (OpOn Ram) 73 75 :=
  .letOp (n := 73) (.out (π.pc code 9) (movR64Imm64Effect (π.pc code 9) 0 0x5be0cd191f83d9ab) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 74) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (movR64Imm64Effect (π.pc code 9) 0 0x5be0cd191f83d9ab) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b0_9 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) bareMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 9)
      [0x48, 0xB8, 0xAB, 0xD9, 0x83, 0x1F, 0x19, 0xCD, 0xE0, 0x5B] (o_b0_9 π)
      rmap%[(0, 73), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 10) := by
  have f9 : InstrSpec (π.pc code 9) [0x48, 0xB8, 0xAB, 0xD9, 0x83, 0x1F, 0x19, 0xCD, 0xE0, 0x5B] (fun s => s.RIP = (π.pc code 9)) (movR64Imm64Effect (π.pc code 9) 0 0x5be0cd191f83d9ab)
      [] [] [.reg 0, .rip] :=
    ((movR64Imm64Effect_footprint (π.pc code 9) 0 0x5be0cd191f83d9ab).toInstrSpec (mov_r64_imm64_effect_step (π.pc code 9) 0x48 0xb8 (by kernel_decide) (by kernel_decide) 0x5be0cd191f83d9ab) pre_rip)
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f9.facts (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(0, 73), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 10) f9.facts (InstrSpec.runsEffect f9 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_10 (π : Placement) : Ops (OpOn Ram) 75 76 :=
  .letOp (n := 75) (.exec (π.pc code 10) (StorePre (π.pc code 10) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x100)) s ((π.pc code 10) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 10) 0 (.sib 4 none 0 (.d32 0x100))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[73, 65]
    (.nil)

theorem instr_b0_10 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 75) bareMachine cm blockCode rmap%[(0, 73), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 10)
      [0x48, 0x89, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00] (o_b0_10 π)
      rmap%[(0, 73), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 11) := by
  have f10 : InstrSpec (π.pc code 10) [0x48, 0x89, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00] (StorePre (π.pc code 10) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x100)) s ((π.pc code 10) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 10) 0 (.sib 4 none 0 (.d32 0x100)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (π.pc code 10) 0 (.sib 4 none 0 (.d32 0x100))).toInstrSpec (mov_m64_r64_effect_step (π.pc code 10) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d32 0x100)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (StorePre.of_addr rfl))
  exact InstrStepOn.ofInside (n := 75) (InstrInsideOn.exec (n := 75) (ρ' := rmap%[(0, 73), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 11) f10.facts (InstrSpec.runsEffect f10 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b0_11 (π : Placement) : Ops (OpOn Ram) 76 78 :=
  .letOp (n := 76) (.out (π.pc code 11) (movR64Imm64Effect (π.pc code 11) 0 0x9b05688c510e527f) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 77) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (movR64Imm64Effect (π.pc code 11) 0 0x9b05688c510e527f) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b0_11 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 76) bareMachine cm blockCode rmap%[(0, 73), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 11)
      [0x48, 0xB8, 0x7F, 0x52, 0x0E, 0x51, 0x8C, 0x68, 0x05, 0x9B] (o_b0_11 π)
      rmap%[(0, 76), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 12) := by
  have f11 : InstrSpec (π.pc code 11) [0x48, 0xB8, 0x7F, 0x52, 0x0E, 0x51, 0x8C, 0x68, 0x05, 0x9B] (fun s => s.RIP = (π.pc code 11)) (movR64Imm64Effect (π.pc code 11) 0 0x9b05688c510e527f)
      [] [] [.reg 0, .rip] :=
    ((movR64Imm64Effect_footprint (π.pc code 11) 0 0x9b05688c510e527f).toInstrSpec (mov_r64_imm64_effect_step (π.pc code 11) 0x48 0xb8 (by kernel_decide) (by kernel_decide) 0x9b05688c510e527f) pre_rip)
  refine InstrStepOn.ofInside (n := 76) (InstrInsideOn.out (n := 76) f11.facts (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 77) (ρ' := rmap%[(0, 76), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 12) f11.facts (InstrSpec.runsEffect f11 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_12 (π : Placement) : Ops (OpOn Ram) 78 79 :=
  .letOp (n := 78) (.exec (π.pc code 12) (StorePre (π.pc code 12) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xf8)) s ((π.pc code 12) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 12) 0 (.sib 4 none 0 (.d32 0xf8))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[76, 65]
    (.nil)

theorem instr_b0_12 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 78) bareMachine cm blockCode rmap%[(0, 76), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 12)
      [0x48, 0x89, 0x84, 0x24, 0xF8, 0x00, 0x00, 0x00] (o_b0_12 π)
      rmap%[(0, 76), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 13) := by
  have f12 : InstrSpec (π.pc code 12) [0x48, 0x89, 0x84, 0x24, 0xF8, 0x00, 0x00, 0x00] (StorePre (π.pc code 12) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xf8)) s ((π.pc code 12) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 12) 0 (.sib 4 none 0 (.d32 0xf8)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (π.pc code 12) 0 (.sib 4 none 0 (.d32 0xf8))).toInstrSpec (mov_m64_r64_effect_step (π.pc code 12) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d32 0xf8)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (StorePre.of_addr rfl))
  exact InstrStepOn.ofInside (n := 78) (InstrInsideOn.exec (n := 78) (ρ' := rmap%[(0, 76), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 13) f12.facts (InstrSpec.runsEffect f12 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b0_13 (π : Placement) : Ops (OpOn Ram) 79 81 :=
  .letOp (n := 79) (.out (π.pc code 13) (movR64Imm64Effect (π.pc code 13) 0 0xa54ff53a3c6ef372) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 80) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (movR64Imm64Effect (π.pc code 13) 0 0xa54ff53a3c6ef372) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b0_13 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 79) bareMachine cm blockCode rmap%[(0, 76), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 13)
      [0x48, 0xB8, 0x72, 0xF3, 0x6E, 0x3C, 0x3A, 0xF5, 0x4F, 0xA5] (o_b0_13 π)
      rmap%[(0, 79), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 14) := by
  have f13 : InstrSpec (π.pc code 13) [0x48, 0xB8, 0x72, 0xF3, 0x6E, 0x3C, 0x3A, 0xF5, 0x4F, 0xA5] (fun s => s.RIP = (π.pc code 13)) (movR64Imm64Effect (π.pc code 13) 0 0xa54ff53a3c6ef372)
      [] [] [.reg 0, .rip] :=
    ((movR64Imm64Effect_footprint (π.pc code 13) 0 0xa54ff53a3c6ef372).toInstrSpec (mov_r64_imm64_effect_step (π.pc code 13) 0x48 0xb8 (by kernel_decide) (by kernel_decide) 0xa54ff53a3c6ef372) pre_rip)
  refine InstrStepOn.ofInside (n := 79) (InstrInsideOn.out (n := 79) f13.facts (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 80) (ρ' := rmap%[(0, 79), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 14) f13.facts (InstrSpec.runsEffect f13 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_14 (π : Placement) : Ops (OpOn Ram) 81 82 :=
  .letOp (n := 81) (.exec (π.pc code 14) (StorePre (π.pc code 14) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xf0)) s ((π.pc code 14) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 14) 0 (.sib 4 none 0 (.d32 0xf0))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[79, 65]
    (.nil)

theorem instr_b0_14 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 81) bareMachine cm blockCode rmap%[(0, 79), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 14)
      [0x48, 0x89, 0x84, 0x24, 0xF0, 0x00, 0x00, 0x00] (o_b0_14 π)
      rmap%[(0, 79), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 15) := by
  have f14 : InstrSpec (π.pc code 14) [0x48, 0x89, 0x84, 0x24, 0xF0, 0x00, 0x00, 0x00] (StorePre (π.pc code 14) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xf0)) s ((π.pc code 14) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 14) 0 (.sib 4 none 0 (.d32 0xf0)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (π.pc code 14) 0 (.sib 4 none 0 (.d32 0xf0))).toInstrSpec (mov_m64_r64_effect_step (π.pc code 14) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d32 0xf0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (StorePre.of_addr rfl))
  exact InstrStepOn.ofInside (n := 81) (InstrInsideOn.exec (n := 81) (ρ' := rmap%[(0, 79), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 15) f14.facts (InstrSpec.runsEffect f14 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b0_15 (π : Placement) : Ops (OpOn Ram) 82 84 :=
  .letOp (n := 82) (.out (π.pc code 15) (movR64Imm64Effect (π.pc code 15) 0 0xbb67ae856a09e667) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 83) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR64Imm64Effect (π.pc code 15) 0 0xbb67ae856a09e667) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b0_15 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 82) bareMachine cm blockCode rmap%[(0, 79), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 15)
      [0x48, 0xB8, 0x67, 0xE6, 0x09, 0x6A, 0x85, 0xAE, 0x67, 0xBB] (o_b0_15 π)
      rmap%[(0, 82), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 16) := by
  have f15 : InstrSpec (π.pc code 15) [0x48, 0xB8, 0x67, 0xE6, 0x09, 0x6A, 0x85, 0xAE, 0x67, 0xBB] (fun s => s.RIP = (π.pc code 15)) (movR64Imm64Effect (π.pc code 15) 0 0xbb67ae856a09e667)
      [] [] [.reg 0, .rip] :=
    ((movR64Imm64Effect_footprint (π.pc code 15) 0 0xbb67ae856a09e667).toInstrSpec (mov_r64_imm64_effect_step (π.pc code 15) 0x48 0xb8 (by kernel_decide) (by kernel_decide) 0xbb67ae856a09e667) pre_rip)
  refine InstrStepOn.ofInside (n := 82) (InstrInsideOn.out (n := 82) f15.facts (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 83) (ρ' := rmap%[(0, 82), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 16) f15.facts (InstrSpec.runsEffect f15 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_16 (π : Placement) : Ops (OpOn Ram) 84 85 :=
  .letOp (n := 84) (.exec (π.pc code 16) (StorePre (π.pc code 16) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe8)) s ((π.pc code 16) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 16) 0 (.sib 4 none 0 (.d32 0xe8))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[82, 65]
    (.nil)

theorem instr_b0_16 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 84) bareMachine cm blockCode rmap%[(0, 82), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 16)
      [0x48, 0x89, 0x84, 0x24, 0xE8, 0x00, 0x00, 0x00] (o_b0_16 π)
      rmap%[(0, 82), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 17) := by
  have f16 : InstrSpec (π.pc code 16) [0x48, 0x89, 0x84, 0x24, 0xE8, 0x00, 0x00, 0x00] (StorePre (π.pc code 16) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe8)) s ((π.pc code 16) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 16) 0 (.sib 4 none 0 (.d32 0xe8)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (π.pc code 16) 0 (.sib 4 none 0 (.d32 0xe8))).toInstrSpec (mov_m64_r64_effect_step (π.pc code 16) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d32 0xe8)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (StorePre.of_addr rfl))
  exact InstrStepOn.ofInside (n := 84) (InstrInsideOn.exec (n := 84) (ρ' := rmap%[(0, 82), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 17) f16.facts (InstrSpec.runsEffect f16 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b0_17 (π : Placement) : Ops (OpOn Ram) 85 86 :=
  .letOp (n := 85) (.exec (π.pc code 17) (StorePre (π.pc code 17) 12 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x108)) s ((π.pc code 17) + BitVec.ofNat 64 12)) 8) (movM64Imm32Effect (π.pc code 17) (.sib 4 none 0 (.d32 0x108)) 0x0) (Reg.operands [.gpr 4] [])) #v[65]
    (.nil)

theorem instr_b0_17 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 85) bareMachine cm blockCode rmap%[(0, 82), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 17)
      [0x48, 0xC7, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (o_b0_17 π)
      rmap%[(0, 82), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 18) := by
  have f17 : InstrSpec (π.pc code 17) [0x48, 0xC7, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (StorePre (π.pc code 17) 12 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x108)) s ((π.pc code 17) + BitVec.ofNat 64 12)) 8) (movM64Imm32Effect (π.pc code 17) (.sib 4 none 0 (.d32 0x108)) 0x0)
      [.gpr 4] [] [.rip] :=
    ((movM64Imm32Effect_footprint (π.pc code 17) (.sib 4 none 0 (.d32 0x108)) 0x0).toInstrSpec (mov_m64_imm32_effect_step (π.pc code 17) 0x48 (by kernel_decide) (.sib 4 none 0 (.d32 0x108)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0) (StorePre.of_addr rfl))
  exact InstrStepOn.ofInside (n := 85) (InstrInsideOn.exec (n := 85) (ρ' := rmap%[(0, 82), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 18) f17.facts (InstrSpec.runsEffect f17 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b0_18 (π : Placement) : Ops (OpOn Ram) 86 87 :=
  .letOp (n := 86) (.exec (π.pc code 18) (StorePre (π.pc code 18) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe7)) s ((π.pc code 18) + BitVec.ofNat 64 8)) 1) (movM8Imm8Effect (π.pc code 18) (.sib 4 none 0 (.d32 0xe7)) 0x0) (Reg.operands [.gpr 4] [])) #v[65]
    (.nil)

theorem instr_b0_18 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 86) bareMachine cm blockCode rmap%[(0, 82), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 18)
      [0xC6, 0x84, 0x24, 0xE7, 0x00, 0x00, 0x00, 0x00] (o_b0_18 π)
      rmap%[(0, 82), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 19) := by
  have f18 : InstrSpec (π.pc code 18) [0xC6, 0x84, 0x24, 0xE7, 0x00, 0x00, 0x00, 0x00] (StorePre (π.pc code 18) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe7)) s ((π.pc code 18) + BitVec.ofNat 64 8)) 1) (movM8Imm8Effect (π.pc code 18) (.sib 4 none 0 (.d32 0xe7)) 0x0)
      [.gpr 4] [] [.rip] :=
    ((movM8Imm8Effect_footprint (π.pc code 18) (.sib 4 none 0 (.d32 0xe7)) 0x0).toInstrSpec (mov_m8_imm8_effect_step (π.pc code 18) (.sib 4 none 0 (.d32 0xe7)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0) (StorePre.of_addr rfl))
  exact InstrStepOn.ofInside (n := 86) (InstrInsideOn.exec (n := 86) (ρ' := rmap%[(0, 82), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 19) f18.facts (InstrSpec.runsEffect f18 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b0_19 (π : Placement) : Ops (OpOn Ram) 87 90 :=
  .letOp (n := 87) (.out (π.pc code 19) (cmpR64Imm8Effect (π.pc code 19) 14 0x3f) (EffectPart.reads (.flag .CF) [.gpr 14] []) (.flag .CF)) #v[69]
    (.letOp (n := 88) (.out (π.pc code 19) (cmpR64Imm8Effect (π.pc code 19) 14 0x3f) (EffectPart.reads (.flag .ZF) [.gpr 14] []) (.flag .ZF)) #v[69]
    (.letOp (n := 89) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (cmpR64Imm8Effect (π.pc code 19) 14 0x3f) (Reg.operands [.gpr 14] [])) #v[69]
    (.nil)))

theorem instr_b0_19 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 87) bareMachine cm blockCode rmap%[(0, 82), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 19)
      [0x49, 0x83, 0xFE, 0x3F] (o_b0_19 π)
      rmap%[(0, 82), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (16, 87), (19, 88), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 20) := by
  have f19 : InstrSpec (π.pc code 19) [0x49, 0x83, 0xFE, 0x3F] (fun s => s.RIP = (π.pc code 19)) (cmpR64Imm8Effect (π.pc code 19) 14 0x3f)
      [.gpr 14] [] [.flags, .rip] :=
    ((cmpR64Imm8Effect_footprint (π.pc code 19) 14 0x3f).toInstrSpec (cmp_r64_imm8_effect_step (π.pc code 19) 0x49 0xfe 0x3f (by kernel_decide) (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 87) (InstrInsideOn.out (n := 87) f19.facts (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 88) f19.facts (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 89) (ρ' := rmap%[(0, 82), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (16, 87), (19, 88), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 20) f19.facts (InstrSpec.runsEffect f19 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b0 (_π : Placement) : Body Ram 90 :=
  .letOp (n := 90) (.pure (condOp 7)) #v[87, 88]
    (.terminate (.condBr (Fin.last 90) ⟨.local 3, RegMap.args [(0, 82), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (16, 87), (19, 88), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 91⟩ ⟨.local 1, RegMap.args [(0, 82), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (16, 87), (19, 88), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 91⟩))

theorem last_b0 [Bindings] (π : Placement) (ctx : FnCtx) (hbelow : π.Below code) (cm blockCode : CodeMap) :
    InstrLast (n := 90) bareMachine cm blockCode (ReachedV bareMachine cm code π ctx (ir π)) rmap%[(0, 82), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (16, 87), (19, 88), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 20)
      [0x77, 0x1B] (t_b0 π) := by
  exact VM.InstrLast.jcc (n := 90) (RunsEffect.machine (StepEffect.runs (jcc_rel8_effect_step (π.pc code 20) 7 0x1b)) (fun _ _ h => nomatch h) []) (fun _ h => ⟨h, fun _ => by rw [memoryLimit_ram]; exact VM.Placement.branch_lt hbelow (by kernel_decide)⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (fun s => VM.jccEffect_rip_eq (VM.Placement.branch_eq_blockAddr _ _ (by kernel_decide))
      (VM.Placement.add_eq_blockAddr _ _ (by kernel_decide)) s)
    (taken := π.blockAddr code 3) (fall := π.blockAddr code 1) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b1_0 (π : Placement) : Ops (OpOn Ram) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 21) (leaR64Effect (π.pc code 21) 7 (.sib 4 none 0 (.d32 0xa8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (leaR64Effect (π.pc code 21) 7 (.sib 4 none 0 (.d32 0xa8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b1_0 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) bareMachine cm blockCode (entryMap (live 1)) (π.pc code 21)
      [0x48, 0x8D, 0xBC, 0x24, 0xA8, 0x00, 0x00, 0x00] (o_b1_0 π)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 22) := by
  have f0 := spec_488DBC24A8000000 (π.pc code 21)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0.facts (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 22) f0.facts (InstrSpec.runsEffect f0 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_1 (π : Placement) : Ops (OpOn Ram) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 22) (movR64R64Effect (π.pc code 22) 2 14) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14] []) (.reg (.gpr 2))) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (movR64R64Effect (π.pc code 22) 2 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.nil))

theorem instr_b1_1 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) bareMachine cm blockCode rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 22)
      [0x4C, 0x89, 0xF2] (o_b1_1 π)
      rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 23) := by
  have f1 := spec_4C89F2 (π.pc code 22)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1.facts (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 23) f1.facts (InstrSpec.runsEffect f1 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b1 (π : Placement) : Body Ram 59 :=
  .letOp (n := 59) (.out (π.pc code 23) (callEffect (callMemPtr (π.pc code 23) (.rip (π.rel32 code 0))) ((π.pc code 23) + BitVec.ofNat 64 (callMemLen (.rip (π.rel32 code 0))))) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 23) (GoesTo (CallMemPre (π.pc code 23) (.rip (π.rel32 code 0))) (callEffect (callMemPtr (π.pc code 23) (.rip (π.rel32 code 0))) ((π.pc code 23) + BitVec.ofNat 64 (callMemLen (.rip (π.rel32 code 0))))) (π.sym "memcpy")) (callEffect (callMemPtr (π.pc code 23) (.rip (π.rel32 code 0))) ((π.pc code 23) + BitVec.ofNat 64 (callMemLen (.rip (π.rel32 code 0))))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 24⟩) #v[]
    (.terminate (.call ⟨.fn "memcpy", RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 59), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 2, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))

theorem last_b1 [Bindings] (π : Placement) (ctx : FnCtx) (hsigs : env.Sigs ctx) (cm blockCode : CodeMap) :
    InstrLast (n := 59) bareMachine cm blockCode (ReachedV bareMachine cm code π ctx (ir π)) rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 23)
      (0xFF :: 0x15 :: immBytes 32 (π.rel32 code 0)) (t_b1 π) := by
  have hsig : ctx.sigOf "memcpy" = ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩ := hsigs.1
  have f2 : InstrSpec (π.pc code 23) (0xFF :: 0x15 :: immBytes 32 (π.rel32 code 0)) (GoesTo (CallMemPre (π.pc code 23) (.rip (π.rel32 code 0))) (callEffect (callMemPtr (π.pc code 23) (.rip (π.rel32 code 0))) ((π.pc code 23) + BitVec.ofNat 64 (callMemLen (.rip (π.rel32 code 0))))) (π.sym "memcpy")) (callEffect (callMemPtr (π.pc code 23) (.rip (π.rel32 code 0))) ((π.pc code 23) + BitVec.ofNat 64 (callMemLen (.rip (π.rel32 code 0)))))
      [.gpr 4] [] [.reg 4, .rip] :=
    (VM.InstrSpec.ofBytes (InstrSpec.goesTo ((callMemEffect_footprint (π.pc code 23) (.rip (π.rel32 code 0))).toInstrSpec (call_m64_effect_step (π.pc code 23) (.rip (π.rel32 code 0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (CallMemPre.of_addr rfl (by lift_reads))) (π.sym "memcpy")) (by kernel_rfl))
  refine InstrLast.ofInside (n := 59) (InstrLastInside.out (n := 59) f2.facts (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact VM.InstrLastInside.callVia (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 59), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) f2.facts (InstrSpec.runsEffect f2 _) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by rw [hsig]; kernel_decide) (by rw [hsig]; kernel_decide)

noncomputable def o_b2_0 (π : Placement) : Ops (OpOn Ram) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 24) (StorePre (π.pc code 24) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe7)) s ((π.pc code 24) + BitVec.ofNat 64 8)) 1) (movM8R8Effect (π.pc code 24) 8 14 (.sib 4 none 0 (.d32 0xe7))) (Reg.operands [.gpr 14, .gpr 4] [])) #v[14, 4]
    (.nil)

theorem instr_b2_0 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) bareMachine cm blockCode (entryMap (live 2)) (π.pc code 24)
      [0x44, 0x88, 0xB4, 0x24, 0xE7, 0x00, 0x00, 0x00] (o_b2_0 π)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 25) := by
  have f0 := spec_4488B424E7000000 (π.pc code 24)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 25) f0.facts (InstrSpec.runsEffect f0 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b2 (_π : Placement) : Body Ram 56 :=
  .terminate (.br ⟨.local 5, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩)

theorem last_b2 [Bindings] (π : Placement) (ctx : FnCtx) (hbelow : π.Below code) (cm blockCode : CodeMap) :
    InstrLast (n := 56) bareMachine cm blockCode (ReachedV bareMachine cm code π ctx (ir π)) rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 25)
      [0xEB, 0x4C] (t_b2 π) := by
  exact VM.InstrLast.jmp (n := 56) (RunsEffect.machine (StepEffect.runs (jmp_rel8_effect_step (π.pc code 25) 0x4c (VM.Placement.branch_lt hbelow (by kernel_decide)))) (fun _ _ h => nomatch h) []) (fun _ h => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (fun _ => VM.Placement.branch_eq_blockAddr _ _ (by kernel_decide))
    (target := π.blockAddr code 5) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b3_0 (π : Placement) : Ops (OpOn Ram) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 26) (leaR64Effect (π.pc code 26) 7 (.sib 4 none 0 (.d32 0xe8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (leaR64Effect (π.pc code 26) 7 (.sib 4 none 0 (.d32 0xe8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b3_0 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) bareMachine cm blockCode (entryMap (live 3)) (π.pc code 26)
      [0x48, 0x8D, 0xBC, 0x24, 0xE8, 0x00, 0x00, 0x00] (o_b3_0 π)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 27) := by
  have f0 : InstrSpec (π.pc code 26) [0x48, 0x8D, 0xBC, 0x24, 0xE8, 0x00, 0x00, 0x00] (fun s => s.RIP = (π.pc code 26)) (leaR64Effect (π.pc code 26) 7 (.sib 4 none 0 (.d32 0xe8)))
      [.gpr 4] [] [.reg 7, .rip] :=
    ((leaR64Effect_footprint (π.pc code 26) 7 (.sib 4 none 0 (.d32 0xe8))).toInstrSpec (lea_r64_effect_step (π.pc code 26) 0x48 (by kernel_decide) 7 (.sib 4 none 0 (.d32 0xe8)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0.facts (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 27) f0.facts (InstrSpec.runsEffect f0 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_1 (π : Placement) : Ops (OpOn Ram) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 27) (movR64R64Effect (π.pc code 27) 2 14) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14] []) (.reg (.gpr 2))) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (movR64R64Effect (π.pc code 27) 2 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.nil))

theorem instr_b3_1 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) bareMachine cm blockCode rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 27)
      [0x4C, 0x89, 0xF2] (o_b3_1 π)
      rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 28) := by
  have f1 := spec_4C89F2 (π.pc code 27)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1.facts (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 28) f1.facts (InstrSpec.runsEffect f1 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_2 (π : Placement) : Ops (OpOn Ram) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 28) (shrR64Effect (π.pc code 28) 4 2 6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (shrR64Effect (π.pc code 28) 4 2 6) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57]
    (.nil))

theorem instr_b3_2 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) bareMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 28)
      [0x48, 0xC1, 0xEA, 0x06] (o_b3_2 π)
      rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 29) := by
  have f2 : InstrSpec (π.pc code 28) [0x48, 0xC1, 0xEA, 0x06] (fun s => s.RIP = (π.pc code 28)) (shrR64Effect (π.pc code 28) 4 2 6)
      [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 2, .flags, .rip] :=
    ((shrR64Effect_footprint (π.pc code 28) 4 2 6).toInstrSpec (shr_r64_imm8_effect_step (π.pc code 28) 0x48 0xea 0x6 (by kernel_decide) (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2.facts (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 29) f2.facts (InstrSpec.runsEffect f2 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_3 (π : Placement) : Ops (OpOn Ram) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 29) (movR64Imm64Effect (π.pc code 29) 15 0x7fffffffffffffc0) (EffectPart.reads (.reg (.gpr 15)) [] []) (.reg (.gpr 15))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (movR64Imm64Effect (π.pc code 29) 15 0x7fffffffffffffc0) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b3_3 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) bareMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 29)
      [0x49, 0xBF, 0xC0, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x7F] (o_b3_3 π)
      rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 30) := by
  have f3 : InstrSpec (π.pc code 29) [0x49, 0xBF, 0xC0, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x7F] (fun s => s.RIP = (π.pc code 29)) (movR64Imm64Effect (π.pc code 29) 15 0x7fffffffffffffc0)
      [] [] [.reg 15, .rip] :=
    ((movR64Imm64Effect_footprint (π.pc code 29) 15 0x7fffffffffffffc0).toInstrSpec (mov_r64_imm64_effect_step (π.pc code 29) 0x49 0xbf (by kernel_decide) (by kernel_decide) 0x7fffffffffffffc0) pre_rip)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3.facts (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 30) f3.facts (InstrSpec.runsEffect f3 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_4 (π : Placement) : Ops (OpOn Ram) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 30) (andR64R64Effect (π.pc code 30) 15 14) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .gpr 14] []) (.reg (.gpr 15))) #v[61, 14]
    (.letOp (n := 64) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (andR64R64Effect (π.pc code 30) 15 14) (Reg.operands [.gpr 15, .gpr 14] [])) #v[61, 14]
    (.nil))

theorem instr_b3_4 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) bareMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 30)
      [0x4D, 0x21, 0xF7] (o_b3_4 π)
      rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 31) := by
  have f4 : InstrSpec (π.pc code 30) [0x4D, 0x21, 0xF7] (fun s => s.RIP = (π.pc code 30)) (andR64R64Effect (π.pc code 30) 15 14)
      [.gpr 15, .gpr 14] [] [.reg 15, .flags, .rip] :=
    ((andR64R64Effect_footprint (π.pc code 30) 15 14).toInstrSpec (and_r64_r64_effect_step (π.pc code 30) 0x4d 0xf7 (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4.facts (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 31) f4.facts (InstrSpec.runsEffect f4 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_5 (π : Placement) : Ops (OpOn Ram) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 31) (andR32Imm8Effect (π.pc code 31) 4 14 0x3f) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14] []) (.reg (.gpr 14))) #v[14]
    (.letOp (n := 66) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (andR32Imm8Effect (π.pc code 31) 4 14 0x3f) (Reg.operands [.gpr 14] [])) #v[14]
    (.nil))

theorem instr_b3_5 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) bareMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 31)
      [0x41, 0x83, 0xE6, 0x3F] (o_b3_5 π)
      rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 65), (15, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 32) := by
  have f5 : InstrSpec (π.pc code 31) [0x41, 0x83, 0xE6, 0x3F] (fun s => s.RIP = (π.pc code 31)) (andR32Imm8Effect (π.pc code 31) 4 14 0x3f)
      [.gpr 14] [] [.reg 14, .flags, .rip] :=
    ((andR32Imm8Effect_footprint (π.pc code 31) 4 14 0x3f).toInstrSpec (and_r32_imm8_rex_effect_step (π.pc code 31) 0x41 0xe6 0x3f (by kernel_decide) (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5.facts (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 65), (15, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 32) f5.facts (InstrSpec.runsEffect f5 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_6 (π : Placement) : Ops (OpOn Ram) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 32) (addR64R64Effect (π.pc code 32) 15 6) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .gpr 6] []) (.reg (.gpr 15))) #v[63, 6]
    (.letOp (n := 68) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (addR64R64Effect (π.pc code 32) 15 6) (Reg.operands [.gpr 15, .gpr 6] [])) #v[63, 6]
    (.nil))

theorem instr_b3_6 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) bareMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 65), (15, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 32)
      [0x49, 0x01, 0xF7] (o_b3_6 π)
      rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 65), (15, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 33) := by
  have f6 : InstrSpec (π.pc code 32) [0x49, 0x01, 0xF7] (fun s => s.RIP = (π.pc code 32)) (addR64R64Effect (π.pc code 32) 15 6)
      [.gpr 15, .gpr 6] [] [.reg 15, .flags, .rip] :=
    ((addR64R64Effect_footprint (π.pc code 32) 15 6).toInstrSpec (add_r64_r64_effect_step (π.pc code 32) 0x49 0xf7 (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6.facts (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 65), (15, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 33) f6.facts (InstrSpec.runsEffect f6 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_7 (π : Placement) : Ops (OpOn Ram) 69 70 :=
  .letOp (n := 69) (.exec (π.pc code 33) (StorePre (π.pc code 33) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x108)) s ((π.pc code 33) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 33) 2 (.sib 4 none 0 (.d32 0x108))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[59, 4]
    (.nil)

theorem instr_b3_7 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) bareMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 65), (15, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 33)
      [0x48, 0x89, 0x94, 0x24, 0x08, 0x01, 0x00, 0x00] (o_b3_7 π)
      rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 65), (15, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 34) := by
  have f7 : InstrSpec (π.pc code 33) [0x48, 0x89, 0x94, 0x24, 0x08, 0x01, 0x00, 0x00] (StorePre (π.pc code 33) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x108)) s ((π.pc code 33) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 33) 2 (.sib 4 none 0 (.d32 0x108)))
      [.gpr 2, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (π.pc code 33) 2 (.sib 4 none 0 (.d32 0x108))).toInstrSpec (mov_m64_r64_effect_step (π.pc code 33) 0x48 (by kernel_decide) 2 (.sib 4 none 0 (.d32 0x108)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (StorePre.of_addr rfl))
  exact InstrStepOn.ofInside (n := 69) (InstrInsideOn.exec (n := 69) (ρ' := rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 65), (15, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 34) f7.facts (InstrSpec.runsEffect f7 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b3 (π : Placement) : Body Ram 70 :=
  .letOp (n := 70) (.out (π.pc code 34) (callEffect (fun _ => (π.sym "sha256Compress")) (π.pc code 35)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 71) (.exec (π.pc code 34) (PushPre (π.pc code 34) 5) (callEffect (fun _ => (π.sym "sha256Compress")) (π.pc code 35)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 72) (.const ⟨64, π.pc code 35⟩) #v[]
    (.terminate (.call ⟨.fn "sha256Compress", RegMap.args [(0, 0), (1, 1), (2, 59), (3, 3), (4, 70), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 65), (15, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩ { target := .local 4, kept := #v[], arity := rfl, guard := some (Fin.last 72) }))))

theorem last_b3 [Bindings] (π : Placement) (ctx : FnCtx) (hsigs : env.Sigs ctx) (hcallees : env.CalleesBelow π) (cm blockCode : CodeMap) (hplaced : code.Placed π cm) :
    InstrLast (n := 70) bareMachine cm blockCode (ReachedV bareMachine cm code π ctx (ir π)) rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 65), (15, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 34)
      (0xE8 :: immBytes 32 (π.rel32 code 1)) (t_b3 π) := by
  have hsig : ctx.sigOf "sha256Compress" = ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩ := hsigs.2.1
  have htgt : branchTarget (π.pc code 34) 5 ((π.rel32 code 1).signExtend 64) = π.sym "sha256Compress" :=
    hplaced.branchTarget_eq_sym (r := 1) rfl (.inr rfl) (by kernel_decide)
  have hlow : (π.sym "sha256Compress").toNat < 2 ^ 32 := hcallees.2.1
  have f8 : InstrSpec (π.pc code 34) (0xE8 :: immBytes 32 (π.rel32 code 1)) (PushPre (π.pc code 34) 5) (callEffect (fun _ => (π.sym "sha256Compress")) (π.pc code 35))
      [.gpr 4] [] [.reg 4, .rip] :=
    (VM.InstrSpec.ofBytes ((callEffect_footprint (π.pc code 34) (π.sym "sha256Compress") (π.pc code 35)).toInstrSpec (VM.call_step_fn (call_rel32_effect_step (π.pc code 34) (π.rel32 code 1) (htgt ▸ hlow)) htgt (VM.Placement.add_eq_pc _ _ (by kernel_decide))) (StorePre.of_stateOf (by lift_reads))) (by kernel_rfl))
  refine InstrLast.ofInside (n := 70) (InstrLastInside.out (n := 70) f8.facts (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 71) (ρ' := rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 70), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 65), (15, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.sym "sha256Compress") f8.facts (InstrSpec.runsEffect f8 _) (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 72) (by kernel_rfl) (by kernel_rfl) (by rw [hsig]; kernel_decide) (by rw [hsig]; kernel_decide))

noncomputable def o_b4_0 (π : Placement) : Ops (OpOn Ram) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 35) (StorePre (π.pc code 35) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe7)) s ((π.pc code 35) + BitVec.ofNat 64 8)) 1) (movM8R8Effect (π.pc code 35) 8 14 (.sib 4 none 0 (.d32 0xe7))) (Reg.operands [.gpr 14, .gpr 4] [])) #v[14, 4]
    (.nil)

theorem instr_b4_0 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) bareMachine cm blockCode (entryMap (live 4)) (π.pc code 35)
      [0x44, 0x88, 0xB4, 0x24, 0xE7, 0x00, 0x00, 0x00] (o_b4_0 π)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 36) := by
  have f0 := spec_4488B424E7000000 (π.pc code 35)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 36) f0.facts (InstrSpec.runsEffect f0 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b4_1 (π : Placement) : Ops (OpOn Ram) 56 58 :=
  .letOp (n := 56) (.out (π.pc code 36) (leaR64Effect (π.pc code 36) 7 (.sib 4 none 0 (.d32 0xa8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (leaR64Effect (π.pc code 36) 7 (.sib 4 none 0 (.d32 0xa8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b4_1 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) bareMachine cm blockCode rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 36)
      [0x48, 0x8D, 0xBC, 0x24, 0xA8, 0x00, 0x00, 0x00] (o_b4_1 π)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (7, 56), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 37) := by
  have f1 := spec_488DBC24A8000000 (π.pc code 36)
  refine InstrStepOn.ofInside (n := 56) (InstrInsideOn.out (n := 56) f1.facts (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (7, 56), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 37) f1.facts (InstrSpec.runsEffect f1 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_2 (π : Placement) : Ops (OpOn Ram) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 37) (movR64R64Effect (π.pc code 37) 6 15) (EffectPart.reads (.reg (.gpr 6)) [.gpr 15] []) (.reg (.gpr 6))) #v[15]
    (.letOp (n := 59) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (movR64R64Effect (π.pc code 37) 6 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil))

theorem instr_b4_2 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) bareMachine cm blockCode rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (7, 56), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 37)
      [0x4C, 0x89, 0xFE] (o_b4_2 π)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 58), (7, 56), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 38) := by
  have f2 : InstrSpec (π.pc code 37) [0x4C, 0x89, 0xFE] (fun s => s.RIP = (π.pc code 37)) (movR64R64Effect (π.pc code 37) 6 15)
      [.gpr 15] [] [.reg 6, .rip] :=
    ((movR64R64Effect_footprint (π.pc code 37) 6 15).toInstrSpec (mov_r64_r64_effect_step (π.pc code 37) 0x4c 0xfe (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2.facts (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 58), (7, 56), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 38) f2.facts (InstrSpec.runsEffect f2 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_3 (π : Placement) : Ops (OpOn Ram) 60 62 :=
  .letOp (n := 60) (.out (π.pc code 38) (movR64R64Effect (π.pc code 38) 2 14) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14] []) (.reg (.gpr 2))) #v[14]
    (.letOp (n := 61) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (movR64R64Effect (π.pc code 38) 2 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.nil))

theorem instr_b4_3 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) bareMachine cm blockCode rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 58), (7, 56), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 38)
      [0x4C, 0x89, 0xF2] (o_b4_3 π)
      rmap%[(0, 0), (1, 1), (2, 60), (3, 3), (4, 4), (5, 5), (6, 58), (7, 56), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 39) := by
  have f3 := spec_4C89F2 (π.pc code 38)
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f3.facts (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 0), (1, 1), (2, 60), (3, 3), (4, 4), (5, 5), (6, 58), (7, 56), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 39) f3.facts (InstrSpec.runsEffect f3 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b4 (π : Placement) : Body Ram 62 :=
  .letOp (n := 62) (.out (π.pc code 39) (callEffect (callMemPtr (π.pc code 39) (.rip (π.rel32 code 2))) ((π.pc code 39) + BitVec.ofNat 64 (callMemLen (.rip (π.rel32 code 2))))) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 63) (.exec (π.pc code 39) (GoesTo (CallMemPre (π.pc code 39) (.rip (π.rel32 code 2))) (callEffect (callMemPtr (π.pc code 39) (.rip (π.rel32 code 2))) ((π.pc code 39) + BitVec.ofNat 64 (callMemLen (.rip (π.rel32 code 2))))) (π.sym "memcpy")) (callEffect (callMemPtr (π.pc code 39) (.rip (π.rel32 code 2))) ((π.pc code 39) + BitVec.ofNat 64 (callMemLen (.rip (π.rel32 code 2))))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 64) (.const ⟨64, π.pc code 40⟩) #v[]
    (.terminate (.call ⟨.fn "memcpy", RegMap.args [(0, 0), (1, 1), (2, 60), (3, 3), (4, 62), (5, 5), (6, 58), (7, 56), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ { target := .local 5, kept := #v[], arity := rfl, guard := some (Fin.last 64) }))))

theorem last_b4 [Bindings] (π : Placement) (ctx : FnCtx) (hsigs : env.Sigs ctx) (cm blockCode : CodeMap) :
    InstrLast (n := 62) bareMachine cm blockCode (ReachedV bareMachine cm code π ctx (ir π)) rmap%[(0, 0), (1, 1), (2, 60), (3, 3), (4, 4), (5, 5), (6, 58), (7, 56), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 39)
      (0xFF :: 0x15 :: immBytes 32 (π.rel32 code 2)) (t_b4 π) := by
  have hsig : ctx.sigOf "memcpy" = ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩ := hsigs.1
  have f4 : InstrSpec (π.pc code 39) (0xFF :: 0x15 :: immBytes 32 (π.rel32 code 2)) (GoesTo (CallMemPre (π.pc code 39) (.rip (π.rel32 code 2))) (callEffect (callMemPtr (π.pc code 39) (.rip (π.rel32 code 2))) ((π.pc code 39) + BitVec.ofNat 64 (callMemLen (.rip (π.rel32 code 2))))) (π.sym "memcpy")) (callEffect (callMemPtr (π.pc code 39) (.rip (π.rel32 code 2))) ((π.pc code 39) + BitVec.ofNat 64 (callMemLen (.rip (π.rel32 code 2)))))
      [.gpr 4] [] [.reg 4, .rip] :=
    (VM.InstrSpec.ofBytes (InstrSpec.goesTo ((callMemEffect_footprint (π.pc code 39) (.rip (π.rel32 code 2))).toInstrSpec (call_m64_effect_step (π.pc code 39) (.rip (π.rel32 code 2)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (CallMemPre.of_addr rfl (by lift_reads))) (π.sym "memcpy")) (by kernel_rfl))
  refine InstrLast.ofInside (n := 62) (InstrLastInside.out (n := 62) f4.facts (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact VM.InstrLastInside.callVia (n := 63) (ρ' := rmap%[(0, 0), (1, 1), (2, 60), (3, 3), (4, 62), (5, 5), (6, 58), (7, 56), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) f4.facts (InstrSpec.runsEffect f4 _) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by rw [hsig]; kernel_decide) (by rw [hsig]; kernel_decide)

noncomputable def o_b5_0 (π : Placement) : Ops (OpOn Ram) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 40) (movR64R64Effect (π.pc code 40) 7 4) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (movR64R64Effect (π.pc code 40) 7 4) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b5_0 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) bareMachine cm blockCode (entryMap (live 5)) (π.pc code 40)
      [0x48, 0x89, 0xE7] (o_b5_0 π)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 41) := by
  have f0 : InstrSpec (π.pc code 40) [0x48, 0x89, 0xE7] (fun s => s.RIP = (π.pc code 40)) (movR64R64Effect (π.pc code 40) 7 4)
      [.gpr 4] [] [.reg 7, .rip] :=
    ((movR64R64Effect_footprint (π.pc code 40) 7 4).toInstrSpec (mov_r64_r64_effect_step (π.pc code 40) 0x48 0xe7 (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0.facts (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 41) f0.facts (InstrSpec.runsEffect f0 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_1 (π : Placement) : Ops (OpOn Ram) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 41) (leaR64Effect (π.pc code 41) 6 (.sib 4 none 0 (.d32 0xa8))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (leaR64Effect (π.pc code 41) 6 (.sib 4 none 0 (.d32 0xa8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b5_1 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) bareMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 41)
      [0x48, 0x8D, 0xB4, 0x24, 0xA8, 0x00, 0x00, 0x00] (o_b5_1 π)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 42) := by
  have f1 : InstrSpec (π.pc code 41) [0x48, 0x8D, 0xB4, 0x24, 0xA8, 0x00, 0x00, 0x00] (fun s => s.RIP = (π.pc code 41)) (leaR64Effect (π.pc code 41) 6 (.sib 4 none 0 (.d32 0xa8)))
      [.gpr 4] [] [.reg 6, .rip] :=
    ((leaR64Effect_footprint (π.pc code 41) 6 (.sib 4 none 0 (.d32 0xa8))).toInstrSpec (lea_r64_effect_step (π.pc code 41) 0x48 (by kernel_decide) 6 (.sib 4 none 0 (.d32 0xa8)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1.facts (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 42) f1.facts (InstrSpec.runsEffect f1 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_2 (π : Placement) : Ops (OpOn Ram) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 42) (movR32Imm32Effect (π.pc code 42) 5 1 0xd) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (movR32Imm32Effect (π.pc code 42) 5 1 0xd) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b5_2 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) bareMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 42)
      [0xB9, 0x0D, 0x00, 0x00, 0x00] (o_b5_2 π)
      rmap%[(0, 0), (1, 59), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 43) := by
  have f2 : InstrSpec (π.pc code 42) [0xB9, 0x0D, 0x00, 0x00, 0x00] (fun s => s.RIP = (π.pc code 42)) (movR32Imm32Effect (π.pc code 42) 5 1 0xd)
      [] [] [.reg 1, .rip] :=
    ((movR32Imm32Effect_footprint (π.pc code 42) 5 1 0xd).toInstrSpec (mov_r32_imm32_effect_step (π.pc code 42) 0xb9 (by kernel_decide) 0xd) pre_rip)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2.facts (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 59), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 43) f2.facts (InstrSpec.runsEffect f2 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_3 (π : Placement) : Ops (OpOn Ram) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 43) (repMovsqEffect (π.pc code 43)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 1))) #v[57, 55, 59, 22]
    (.letOp (n := 62) (.exec (π.pc code 43) (RepPre (π.pc code 43) (RepMovsqPre (π.pc code 43))) (repMovsqEffect (π.pc code 43)) (Reg.operands [.gpr 6, .gpr 7, .gpr 1, .df] [])) #v[57, 55, 59, 22]
    (.nil))

theorem instr_b5_3 [inst : Bindings] (hstride : Prelude.UnitStringStride inst) (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) bareMachine cm blockCode rmap%[(0, 0), (1, 59), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 43)
      [0xF3, 0x48, 0xA5] (o_b5_3 π)
      rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 44) := by
  have f3 : InstrSpec (π.pc code 43) [0xF3, 0x48, 0xA5] (RepPre (π.pc code 43) (RepMovsqPre (π.pc code 43))) (repMovsqEffect (π.pc code 43))
      [.gpr 6, .gpr 7, .gpr 1, .df] [] [.reg 6, .reg 7, .reg 1, .rip] :=
    ((repMovsqEffect_footprint (π.pc code 43)).toInstrSpecOfRuns (rep_movsq_runs hstride (π.pc code 43) 0x48 (by kernel_decide)) (RepMovsOk.of_stateOf RepMovsqPre.iff (by lift_reads) (by lift_reads) (by lift_reads) (by lift_reads)))
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3.facts (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 44) f3.facts (InstrSpec.runsEffect f3 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_4 (π : Placement) : Ops (OpOn Ram) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 44) (leaR64Effect (π.pc code 44) 14 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (leaR64Effect (π.pc code 44) 14 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b5_4 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) bareMachine cm blockCode rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 44)
      [0x4C, 0x8D, 0x74, 0x24, 0x40] (o_b5_4 π)
      rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (14, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 45) := by
  have f4 : InstrSpec (π.pc code 44) [0x4C, 0x8D, 0x74, 0x24, 0x40] (fun s => s.RIP = (π.pc code 44)) (leaR64Effect (π.pc code 44) 14 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 4] [] [.reg 14, .rip] :=
    ((leaR64Effect_footprint (π.pc code 44) 14 (.sib 4 none 0 (.d8 0x40))).toInstrSpec (lea_r64_effect_step (π.pc code 44) 0x4c (by kernel_decide) 6 (.sib 4 none 0 (.d8 0x40)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4.facts (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (14, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 45) f4.facts (InstrSpec.runsEffect f4 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_5 (π : Placement) : Ops (OpOn Ram) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 45) (movzxR32M8Effect (π.pc code 45) 6 12 (.sib 4 none 0 (.d8 0x3f))) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 45) (LoadPre (π.pc code 45) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x3f)) s ((π.pc code 45) + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect (π.pc code 45) 6 12 (.sib 4 none 0 (.d8 0x3f))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b5_5 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) bareMachine cm blockCode rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (14, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 45)
      [0x44, 0x0F, 0xB6, 0x64, 0x24, 0x3F] (o_b5_5 π)
      rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 65), (14, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 46) := by
  have f5 : InstrSpec (π.pc code 45) [0x44, 0x0F, 0xB6, 0x64, 0x24, 0x3F] (LoadPre (π.pc code 45) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x3f)) s ((π.pc code 45) + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect (π.pc code 45) 6 12 (.sib 4 none 0 (.d8 0x3f)))
      [.gpr 4] [] [.reg 12, .rip] :=
    ((movzxR32M8Effect_footprint (π.pc code 45) 6 12 (.sib 4 none 0 (.d8 0x3f))).toInstrSpec (movzx_r32_m8_rex_effect_step (π.pc code 45) 0x44 (by kernel_decide) 4 (.sib 4 none 0 (.d8 0x3f)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (LoadPre.of_addr rfl))
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5.facts (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 65), (14, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 46) f5.facts (InstrSpec.runsEffect f5 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_6 (π : Placement) : Ops (OpOn Ram) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 46) (movR64M64Effect (π.pc code 46) 13 (.sib 4 none 0 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 46) (LoadPre (π.pc code 46) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x60)) s ((π.pc code 46) + BitVec.ofNat 64 5)) 8) (movR64M64Effect (π.pc code 46) 13 (.sib 4 none 0 (.d8 0x60))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b5_6 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) bareMachine cm blockCode rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 65), (14, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 46)
      [0x4C, 0x8B, 0x6C, 0x24, 0x60] (o_b5_6 π)
      rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 47) := by
  have f6 : InstrSpec (π.pc code 46) [0x4C, 0x8B, 0x6C, 0x24, 0x60] (LoadPre (π.pc code 46) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x60)) s ((π.pc code 46) + BitVec.ofNat 64 5)) 8) (movR64M64Effect (π.pc code 46) 13 (.sib 4 none 0 (.d8 0x60)))
      [.gpr 4] [] [.reg 13, .rip] :=
    ((movR64M64Effect_footprint (π.pc code 46) 13 (.sib 4 none 0 (.d8 0x60))).toInstrSpec (mov_r64_m64_effect_step (π.pc code 46) 0x4c (by kernel_decide) 5 (.sib 4 none 0 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (LoadPre.of_addr rfl))
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6.facts (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 47) f6.facts (InstrSpec.runsEffect f6 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_7 (π : Placement) : Ops (OpOn Ram) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 47) (movR64R64Effect (π.pc code 47) 15 12) (EffectPart.reads (.reg (.gpr 15)) [.gpr 12] []) (.reg (.gpr 15))) #v[65]
    (.letOp (n := 70) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (movR64R64Effect (π.pc code 47) 15 12) (Reg.operands [.gpr 12] [])) #v[65]
    (.nil))

theorem instr_b5_7 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) bareMachine cm blockCode rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 47)
      [0x4D, 0x89, 0xE7] (o_b5_7 π)
      rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (15, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 48) := by
  have f7 : InstrSpec (π.pc code 47) [0x4D, 0x89, 0xE7] (fun s => s.RIP = (π.pc code 47)) (movR64R64Effect (π.pc code 47) 15 12)
      [.gpr 12] [] [.reg 15, .rip] :=
    ((movR64R64Effect_footprint (π.pc code 47) 15 12).toInstrSpec (mov_r64_r64_effect_step (π.pc code 47) 0x4d 0xe7 (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7.facts (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (15, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 48) f7.facts (InstrSpec.runsEffect f7 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_8 (π : Placement) : Ops (OpOn Ram) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 48) (xorR64Imm8Effect (π.pc code 48) 15 0x3f) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[69]
    (.letOp (n := 72) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (xorR64Imm8Effect (π.pc code 48) 15 0x3f) (Reg.operands [.gpr 15] [])) #v[69]
    (.nil))

theorem instr_b5_8 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) bareMachine cm blockCode rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (15, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 48)
      [0x49, 0x83, 0xF7, 0x3F] (o_b5_8 π)
      rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (15, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 49) := by
  have f8 : InstrSpec (π.pc code 48) [0x49, 0x83, 0xF7, 0x3F] (fun s => s.RIP = (π.pc code 48)) (xorR64Imm8Effect (π.pc code 48) 15 0x3f)
      [.gpr 15] [] [.reg 15, .flags, .rip] :=
    ((xorR64Imm8Effect_footprint (π.pc code 48) 15 0x3f).toInstrSpec (xor_r64_imm8_effect_step (π.pc code 48) 0x49 0xf7 0x3f (by kernel_decide) (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f8.facts (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (15, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 49) f8.facts (InstrSpec.runsEffect f8 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_9 (π : Placement) : Ops (OpOn Ram) 73 74 :=
  .letOp (n := 73) (.exec (π.pc code 49) (StorePre (π.pc code 49) 5 (fun s => AddrMode.addr (.sib 4 (some 12) 0 .none) s ((π.pc code 49) + BitVec.ofNat 64 5)) 1) (movM8Imm8RexEffect (π.pc code 49) (.sib 4 (some 12) 0 .none) 0x80) (Reg.operands [.gpr 4, .gpr 12] [])) #v[4, 65]
    (.nil)

theorem instr_b5_9 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) bareMachine cm blockCode rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (15, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 49)
      [0x42, 0xC6, 0x04, 0x24, 0x80] (o_b5_9 π)
      rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (15, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 50) := by
  have f9 : InstrSpec (π.pc code 49) [0x42, 0xC6, 0x04, 0x24, 0x80] (StorePre (π.pc code 49) 5 (fun s => AddrMode.addr (.sib 4 (some 12) 0 .none) s ((π.pc code 49) + BitVec.ofNat 64 5)) 1) (movM8Imm8RexEffect (π.pc code 49) (.sib 4 (some 12) 0 .none) 0x80)
      [.gpr 4, .gpr 12] [] [.rip] :=
    ((movM8Imm8RexEffect_footprint (π.pc code 49) (.sib 4 (some 12) 0 .none) 0x80).toInstrSpec (mov_m8_imm8_rex_effect_step (π.pc code 49) 0x42 (by kernel_decide) (.sib 4 (some 12) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x80) (StorePre.of_addr rfl))
  exact InstrStepOn.ofInside (n := 73) (InstrInsideOn.exec (n := 73) (ρ' := rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (15, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 50) f9.facts (InstrSpec.runsEffect f9 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b5_10 (π : Placement) : Ops (OpOn Ram) 74 76 :=
  .letOp (n := 74) (.out (π.pc code 50) (leaR64Effect (π.pc code 50) 7 (.sib 4 (some 12) 0 .none)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4, .gpr 12] []) (.reg (.gpr 7))) #v[4, 65]
    (.letOp (n := 75) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (leaR64Effect (π.pc code 50) 7 (.sib 4 (some 12) 0 .none)) (Reg.operands [.gpr 4, .gpr 12] [])) #v[4, 65]
    (.nil))

theorem instr_b5_10 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 74) bareMachine cm blockCode rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (15, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 50)
      [0x4A, 0x8D, 0x3C, 0x24] (o_b5_10 π)
      rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (7, 74), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (15, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 51) := by
  have f10 : InstrSpec (π.pc code 50) [0x4A, 0x8D, 0x3C, 0x24] (fun s => s.RIP = (π.pc code 50)) (leaR64Effect (π.pc code 50) 7 (.sib 4 (some 12) 0 .none))
      [.gpr 4, .gpr 12] [] [.reg 7, .rip] :=
    ((leaR64Effect_footprint (π.pc code 50) 7 (.sib 4 (some 12) 0 .none)).toInstrSpec (lea_r64_effect_step (π.pc code 50) 0x4a (by kernel_decide) 7 (.sib 4 (some 12) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 74) (InstrInsideOn.out (n := 74) f10.facts (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 75) (ρ' := rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (7, 74), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (15, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 51) f10.facts (InstrSpec.runsEffect f10 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_11 (π : Placement) : Ops (OpOn Ram) 76 78 :=
  .letOp (n := 76) (.out (π.pc code 51) (incR64Effect (π.pc code 51) 7) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 7))) #v[74]
    (.letOp (n := 77) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (incR64Effect (π.pc code 51) 7) (Reg.operands [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[74]
    (.nil))

theorem instr_b5_11 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 76) bareMachine cm blockCode rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (7, 74), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (15, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 51)
      [0x48, 0xFF, 0xC7] (o_b5_11 π)
      rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (7, 76), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (15, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 52) := by
  have f11 : InstrSpec (π.pc code 51) [0x48, 0xFF, 0xC7] (fun s => s.RIP = (π.pc code 51)) (incR64Effect (π.pc code 51) 7)
      [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 7, .flags, .rip] :=
    ((incR64Effect_footprint (π.pc code 51) 7).toInstrSpec (inc_r64_effect_step (π.pc code 51) 0x48 0xc7 (by kernel_decide) (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 76) (InstrInsideOn.out (n := 76) f11.facts (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 77) (ρ' := rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (7, 76), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (15, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 52) f11.facts (InstrSpec.runsEffect f11 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_12 (π : Placement) : Ops (OpOn Ram) 78 80 :=
  .letOp (n := 78) (.out (π.pc code 52) (xorR32R32Effect (π.pc code 52) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 79) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (xorR32R32Effect (π.pc code 52) 2 6 6) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b5_12 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 78) bareMachine cm blockCode rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (7, 76), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (15, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 52)
      [0x31, 0xF6] (o_b5_12 π)
      rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (6, 78), (7, 76), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (15, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 53) := by
  have f12 : InstrSpec (π.pc code 52) [0x31, 0xF6] (fun s => s.RIP = (π.pc code 52)) (xorR32R32Effect (π.pc code 52) 2 6 6)
      [] [] [.reg 6, .flags, .rip] :=
    ((xorR32R32Effect_self_footprint (π.pc code 52) 2 6).toInstrSpec (xor_r32_r32_effect_step (π.pc code 52) 0xf6 (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 78) (InstrInsideOn.out (n := 78) f12.facts (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 79) (ρ' := rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (6, 78), (7, 76), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (15, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 53) f12.facts (InstrSpec.runsEffect f12 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_13 (π : Placement) : Ops (OpOn Ram) 80 82 :=
  .letOp (n := 80) (.out (π.pc code 53) (movR64R64Effect (π.pc code 53) 2 15) (EffectPart.reads (.reg (.gpr 2)) [.gpr 15] []) (.reg (.gpr 2))) #v[71]
    (.letOp (n := 81) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (movR64R64Effect (π.pc code 53) 2 15) (Reg.operands [.gpr 15] [])) #v[71]
    (.nil))

theorem instr_b5_13 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 80) bareMachine cm blockCode rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (6, 78), (7, 76), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (15, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 53)
      [0x4C, 0x89, 0xFA] (o_b5_13 π)
      rmap%[(0, 0), (1, 61), (2, 80), (3, 3), (4, 4), (5, 5), (6, 78), (7, 76), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (15, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 54) := by
  have f13 : InstrSpec (π.pc code 53) [0x4C, 0x89, 0xFA] (fun s => s.RIP = (π.pc code 53)) (movR64R64Effect (π.pc code 53) 2 15)
      [.gpr 15] [] [.reg 2, .rip] :=
    ((movR64R64Effect_footprint (π.pc code 53) 2 15).toInstrSpec (mov_r64_r64_effect_step (π.pc code 53) 0x4c 0xfa (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 80) (InstrInsideOn.out (n := 80) f13.facts (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 81) (ρ' := rmap%[(0, 0), (1, 61), (2, 80), (3, 3), (4, 4), (5, 5), (6, 78), (7, 76), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (15, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 54) f13.facts (InstrSpec.runsEffect f13 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b5 (π : Placement) : Body Ram 82 :=
  .letOp (n := 82) (.out (π.pc code 54) (callEffect (callMemPtr (π.pc code 54) (.rip (π.rel32 code 3))) ((π.pc code 54) + BitVec.ofNat 64 (callMemLen (.rip (π.rel32 code 3))))) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 83) (.exec (π.pc code 54) (GoesTo (CallMemPre (π.pc code 54) (.rip (π.rel32 code 3))) (callEffect (callMemPtr (π.pc code 54) (.rip (π.rel32 code 3))) ((π.pc code 54) + BitVec.ofNat 64 (callMemLen (.rip (π.rel32 code 3))))) (π.sym "memset")) (callEffect (callMemPtr (π.pc code 54) (.rip (π.rel32 code 3))) ((π.pc code 54) + BitVec.ofNat 64 (callMemLen (.rip (π.rel32 code 3))))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 84) (.const ⟨64, π.pc code 55⟩) #v[]
    (.terminate (.call ⟨.fn "memset", RegMap.args [(0, 0), (1, 61), (2, 80), (3, 3), (4, 82), (5, 5), (6, 78), (7, 76), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (15, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 85⟩ { target := .local 6, kept := #v[], arity := rfl, guard := some (Fin.last 84) }))))

theorem last_b5 [Bindings] (π : Placement) (ctx : FnCtx) (hsigs : env.Sigs ctx) (cm blockCode : CodeMap) :
    InstrLast (n := 82) bareMachine cm blockCode (ReachedV bareMachine cm code π ctx (ir π)) rmap%[(0, 0), (1, 61), (2, 80), (3, 3), (4, 4), (5, 5), (6, 78), (7, 76), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (15, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 54)
      (0xFF :: 0x15 :: immBytes 32 (π.rel32 code 3)) (t_b5 π) := by
  have hsig : ctx.sigOf "memset" = ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩ := hsigs.2.2.1
  have f14 : InstrSpec (π.pc code 54) (0xFF :: 0x15 :: immBytes 32 (π.rel32 code 3)) (GoesTo (CallMemPre (π.pc code 54) (.rip (π.rel32 code 3))) (callEffect (callMemPtr (π.pc code 54) (.rip (π.rel32 code 3))) ((π.pc code 54) + BitVec.ofNat 64 (callMemLen (.rip (π.rel32 code 3))))) (π.sym "memset")) (callEffect (callMemPtr (π.pc code 54) (.rip (π.rel32 code 3))) ((π.pc code 54) + BitVec.ofNat 64 (callMemLen (.rip (π.rel32 code 3)))))
      [.gpr 4] [] [.reg 4, .rip] :=
    (VM.InstrSpec.ofBytes (InstrSpec.goesTo ((callMemEffect_footprint (π.pc code 54) (.rip (π.rel32 code 3))).toInstrSpec (call_m64_effect_step (π.pc code 54) (.rip (π.rel32 code 3)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (CallMemPre.of_addr rfl (by lift_reads))) (π.sym "memset")) (by kernel_rfl))
  refine InstrLast.ofInside (n := 82) (InstrLastInside.out (n := 82) f14.facts (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact VM.InstrLastInside.callVia (n := 83) (ρ' := rmap%[(0, 0), (1, 61), (2, 80), (3, 3), (4, 82), (5, 5), (6, 78), (7, 76), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (15, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) f14.facts (InstrSpec.runsEffect f14 _) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by rw [hsig]; kernel_decide) (by rw [hsig]; kernel_decide)

noncomputable def o_b6_0 (π : Placement) : Ops (OpOn Ram) 55 58 :=
  .letOp (n := 55) (.out (π.pc code 55) (cmpR64Imm8Effect (π.pc code 55) 15 0x7) (EffectPart.reads (.flag .CF) [.gpr 15] []) (.flag .CF)) #v[15]
    (.letOp (n := 56) (.out (π.pc code 55) (cmpR64Imm8Effect (π.pc code 55) 15 0x7) (EffectPart.reads (.flag .ZF) [.gpr 15] []) (.flag .ZF)) #v[15]
    (.letOp (n := 57) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (cmpR64Imm8Effect (π.pc code 55) 15 0x7) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil)))

theorem instr_b6_0 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) bareMachine cm blockCode (entryMap (live 6)) (π.pc code 55)
      [0x49, 0x83, 0xFF, 0x07] (o_b6_0 π)
      rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 56) := by
  have f0 : InstrSpec (π.pc code 55) [0x49, 0x83, 0xFF, 0x07] (fun s => s.RIP = (π.pc code 55)) (cmpR64Imm8Effect (π.pc code 55) 15 0x7)
      [.gpr 15] [] [.flags, .rip] :=
    ((cmpR64Imm8Effect_footprint (π.pc code 55) 15 0x7).toInstrSpec (cmp_r64_imm8_effect_step (π.pc code 55) 0x49 0xff 0x7 (by kernel_decide) (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0.facts (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0.facts (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 56) f0.facts (InstrSpec.runsEffect f0 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b6 (_π : Placement) : Body Ram 58 :=
  .letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 9, RegMap.args [(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 7, RegMap.args [(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩))

theorem last_b6 [Bindings] (π : Placement) (ctx : FnCtx) (hbelow : π.Below code) (cm blockCode : CodeMap) :
    InstrLast (n := 58) bareMachine cm blockCode (ReachedV bareMachine cm code π ctx (ir π)) rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 56)
      [0x0F, 0x87, 0xAE, 0x00, 0x00, 0x00] (t_b6 π) := by
  exact VM.InstrLast.jcc (n := 58) (RunsEffect.machine (StepEffect.runs (jcc_rel32_effect_step (π.pc code 56) 7 0xae)) (fun _ _ h => nomatch h) []) (fun _ h => ⟨h, fun _ => by rw [memoryLimit_ram]; exact VM.Placement.branch_lt hbelow (by kernel_decide)⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (fun s => VM.jccEffect_rip_eq (VM.Placement.branch_eq_blockAddr _ _ (by kernel_decide))
      (VM.Placement.add_eq_blockAddr _ _ (by kernel_decide)) s)
    (taken := π.blockAddr code 9) (fall := π.blockAddr code 7) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b7_0 (π : Placement) : Ops (OpOn Ram) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 57) (movR64M64Effect (π.pc code 57) 0 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 57) (LoadPre (π.pc code 57) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 57) + BitVec.ofNat 64 5)) 8) (movR64M64Effect (π.pc code 57) 0 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b7_0 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) bareMachine cm blockCode (entryMap (live 7)) (π.pc code 57)
      [0x48, 0x8B, 0x44, 0x24, 0x38] (o_b7_0 π)
      rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 58) := by
  have f0 : InstrSpec (π.pc code 57) [0x48, 0x8B, 0x44, 0x24, 0x38] (LoadPre (π.pc code 57) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 57) + BitVec.ofNat 64 5)) 8) (movR64M64Effect (π.pc code 57) 0 (.sib 4 none 0 (.d8 0x38)))
      [.gpr 4] [] [.reg 0, .rip] :=
    ((movR64M64Effect_footprint (π.pc code 57) 0 (.sib 4 none 0 (.d8 0x38))).toInstrSpec (mov_r64_m64_effect_step (π.pc code 57) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x38)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (LoadPre.of_addr rfl))
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0.facts (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 58) f0.facts (InstrSpec.runsEffect f0 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b7_1 (π : Placement) : Ops (OpOn Ram) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 58) (StorePre (π.pc code 58) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa0)) s ((π.pc code 58) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 58) 0 (.sib 4 none 0 (.d32 0xa0))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.nil)

theorem instr_b7_1 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) bareMachine cm blockCode rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 58)
      [0x48, 0x89, 0x84, 0x24, 0xA0, 0x00, 0x00, 0x00] (o_b7_1 π)
      rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 59) := by
  have f1 : InstrSpec (π.pc code 58) [0x48, 0x89, 0x84, 0x24, 0xA0, 0x00, 0x00, 0x00] (StorePre (π.pc code 58) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa0)) s ((π.pc code 58) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 58) 0 (.sib 4 none 0 (.d32 0xa0)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (π.pc code 58) 0 (.sib 4 none 0 (.d32 0xa0))).toInstrSpec (mov_m64_r64_effect_step (π.pc code 58) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d32 0xa0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (StorePre.of_addr rfl))
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 59) f1.facts (InstrSpec.runsEffect f1 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b7_2 (π : Placement) : Ops (OpOn Ram) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 59) (movR64M64Effect (π.pc code 59) 0 (.sib 4 none 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 59) (LoadPre (π.pc code 59) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 59) + BitVec.ofNat 64 5)) 8) (movR64M64Effect (π.pc code 59) 0 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b7_2 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) bareMachine cm blockCode rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 59)
      [0x48, 0x8B, 0x44, 0x24, 0x30] (o_b7_2 π)
      rmap%[(0, 58), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 60) := by
  have f2 := spec_488B442430 (π.pc code 59)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2.facts (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 58), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 60) f2.facts (InstrSpec.runsEffect f2 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b7_3 (π : Placement) : Ops (OpOn Ram) 60 61 :=
  .letOp (n := 60) (.exec (π.pc code 60) (StorePre (π.pc code 60) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x98)) s ((π.pc code 60) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 60) 0 (.sib 4 none 0 (.d32 0x98))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[58, 4]
    (.nil)

theorem instr_b7_3 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) bareMachine cm blockCode rmap%[(0, 58), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 60)
      [0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00] (o_b7_3 π)
      rmap%[(0, 58), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 61) := by
  have f3 := spec_4889842498000000 (π.pc code 60)
  exact InstrStepOn.ofInside (n := 60) (InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 58), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 61) f3.facts (InstrSpec.runsEffect f3 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b7_4 (π : Placement) : Ops (OpOn Ram) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 61) (movR64M64Effect (π.pc code 61) 0 (.sib 4 none 0 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 61) (LoadPre (π.pc code 61) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 61) + BitVec.ofNat 64 5)) 8) (movR64M64Effect (π.pc code 61) 0 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b7_4 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) bareMachine cm blockCode rmap%[(0, 58), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 61)
      [0x48, 0x8B, 0x44, 0x24, 0x28] (o_b7_4 π)
      rmap%[(0, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 62) := by
  have f4 := spec_488B442428 (π.pc code 61)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f4.facts (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 62) f4.facts (InstrSpec.runsEffect f4 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b7_5 (π : Placement) : Ops (OpOn Ram) 63 64 :=
  .letOp (n := 63) (.exec (π.pc code 62) (StorePre (π.pc code 62) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x90)) s ((π.pc code 62) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 62) 0 (.sib 4 none 0 (.d32 0x90))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[61, 4]
    (.nil)

theorem instr_b7_5 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) bareMachine cm blockCode rmap%[(0, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 62)
      [0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00] (o_b7_5 π)
      rmap%[(0, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 63) := by
  have f5 := spec_4889842490000000 (π.pc code 62)
  exact InstrStepOn.ofInside (n := 63) (InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 63) f5.facts (InstrSpec.runsEffect f5 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b7_6 (π : Placement) : Ops (OpOn Ram) 64 66 :=
  .letOp (n := 64) (.out (π.pc code 63) (movR64M64Effect (π.pc code 63) 0 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 63) (LoadPre (π.pc code 63) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 63) + BitVec.ofNat 64 5)) 8) (movR64M64Effect (π.pc code 63) 0 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b7_6 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) bareMachine cm blockCode rmap%[(0, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 63)
      [0x48, 0x8B, 0x44, 0x24, 0x20] (o_b7_6 π)
      rmap%[(0, 64), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 64) := by
  have f6 := spec_488B442420 (π.pc code 63)
  refine InstrStepOn.ofInside (n := 64) (InstrInsideOn.out (n := 64) f6.facts (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 64), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 64) f6.facts (InstrSpec.runsEffect f6 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b7_7 (π : Placement) : Ops (OpOn Ram) 66 67 :=
  .letOp (n := 66) (.exec (π.pc code 64) (StorePre (π.pc code 64) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s ((π.pc code 64) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 64) 0 (.sib 4 none 0 (.d32 0x88))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[64, 4]
    (.nil)

theorem instr_b7_7 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) bareMachine cm blockCode rmap%[(0, 64), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 64)
      [0x48, 0x89, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00] (o_b7_7 π)
      rmap%[(0, 64), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 65) := by
  have f7 := spec_4889842488000000 (π.pc code 64)
  exact InstrStepOn.ofInside (n := 66) (InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 64), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 65) f7.facts (InstrSpec.runsEffect f7 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b7_8 (π : Placement) : Ops (OpOn Ram) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 65) (movR64M64Effect (π.pc code 65) 0 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 65) (LoadPre (π.pc code 65) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 65) + BitVec.ofNat 64 5)) 8) (movR64M64Effect (π.pc code 65) 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b7_8 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) bareMachine cm blockCode rmap%[(0, 64), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 65)
      [0x48, 0x8B, 0x44, 0x24, 0x18] (o_b7_8 π)
      rmap%[(0, 67), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 66) := by
  have f8 := spec_488B442418 (π.pc code 65)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f8.facts (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 67), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 66) f8.facts (InstrSpec.runsEffect f8 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b7_9 (π : Placement) : Ops (OpOn Ram) 69 70 :=
  .letOp (n := 69) (.exec (π.pc code 66) (StorePre (π.pc code 66) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s ((π.pc code 66) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 66) 0 (.sib 4 none 0 (.d32 0x80))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[67, 4]
    (.nil)

theorem instr_b7_9 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) bareMachine cm blockCode rmap%[(0, 67), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 66)
      [0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00] (o_b7_9 π)
      rmap%[(0, 67), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 67) := by
  have f9 := spec_4889842480000000 (π.pc code 66)
  exact InstrStepOn.ofInside (n := 69) (InstrInsideOn.exec (n := 69) (ρ' := rmap%[(0, 67), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 67) f9.facts (InstrSpec.runsEffect f9 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b7_10 (π : Placement) : Ops (OpOn Ram) 70 72 :=
  .letOp (n := 70) (.out (π.pc code 67) (movR64M64Effect (π.pc code 67) 0 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 71) (.exec (π.pc code 67) (LoadPre (π.pc code 67) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 67) + BitVec.ofNat 64 5)) 8) (movR64M64Effect (π.pc code 67) 0 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b7_10 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 70) bareMachine cm blockCode rmap%[(0, 67), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 67)
      [0x48, 0x8B, 0x44, 0x24, 0x10] (o_b7_10 π)
      rmap%[(0, 70), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 68) := by
  have f10 := spec_488B442410 (π.pc code 67)
  refine InstrStepOn.ofInside (n := 70) (InstrInsideOn.out (n := 70) f10.facts (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 71) (ρ' := rmap%[(0, 70), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 68) f10.facts (InstrSpec.runsEffect f10 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b7_11 (π : Placement) : Ops (OpOn Ram) 72 73 :=
  .letOp (n := 72) (.exec (π.pc code 68) (StorePre (π.pc code 68) 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s ((π.pc code 68) + BitVec.ofNat 64 5)) 8) (movM64R64Effect (π.pc code 68) 0 (.sib 4 none 0 (.d8 0x78))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[70, 4]
    (.nil)

theorem instr_b7_11 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 72) bareMachine cm blockCode rmap%[(0, 70), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 68)
      [0x48, 0x89, 0x44, 0x24, 0x78] (o_b7_11 π)
      rmap%[(0, 70), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 69) := by
  have f11 := spec_4889442478 (π.pc code 68)
  exact InstrStepOn.ofInside (n := 72) (InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 70), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 69) f11.facts (InstrSpec.runsEffect f11 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b7_12 (π : Placement) : Ops (OpOn Ram) 73 75 :=
  .letOp (n := 73) (.out (π.pc code 69) (movR64M64Effect (π.pc code 69) 0 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 74) (.exec (π.pc code 69) (LoadPre (π.pc code 69) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 69) + BitVec.ofNat 64 4)) 8) (movR64M64Effect (π.pc code 69) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b7_12 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) bareMachine cm blockCode rmap%[(0, 70), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 69)
      [0x48, 0x8B, 0x04, 0x24] (o_b7_12 π)
      rmap%[(0, 73), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 70) := by
  have f12 := spec_488B0424 (π.pc code 69)
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f12.facts (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(0, 73), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 70) f12.facts (InstrSpec.runsEffect f12 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b7_13 (π : Placement) : Ops (OpOn Ram) 75 77 :=
  .letOp (n := 75) (.out (π.pc code 70) (movR64M64Effect (π.pc code 70) 1 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 76) (.exec (π.pc code 70) (LoadPre (π.pc code 70) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 70) + BitVec.ofNat 64 5)) 8) (movR64M64Effect (π.pc code 70) 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b7_13 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 75) bareMachine cm blockCode rmap%[(0, 73), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 70)
      [0x48, 0x8B, 0x4C, 0x24, 0x08] (o_b7_13 π)
      rmap%[(0, 73), (1, 75), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 71) := by
  have f13 := spec_488B4C2408 (π.pc code 70)
  refine InstrStepOn.ofInside (n := 75) (InstrInsideOn.out (n := 75) f13.facts (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 76) (ρ' := rmap%[(0, 73), (1, 75), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 71) f13.facts (InstrSpec.runsEffect f13 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b7_14 (π : Placement) : Ops (OpOn Ram) 77 78 :=
  .letOp (n := 77) (.exec (π.pc code 71) (StorePre (π.pc code 71) 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s ((π.pc code 71) + BitVec.ofNat 64 5)) 8) (movM64R64Effect (π.pc code 71) 1 (.sib 4 none 0 (.d8 0x70))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[75, 4]
    (.nil)

theorem instr_b7_14 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 77) bareMachine cm blockCode rmap%[(0, 73), (1, 75), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 71)
      [0x48, 0x89, 0x4C, 0x24, 0x70] (o_b7_14 π)
      rmap%[(0, 73), (1, 75), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 72) := by
  have f14 := spec_48894C2470 (π.pc code 71)
  exact InstrStepOn.ofInside (n := 77) (InstrInsideOn.exec (n := 77) (ρ' := rmap%[(0, 73), (1, 75), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 72) f14.facts (InstrSpec.runsEffect f14 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b7_15 (π : Placement) : Ops (OpOn Ram) 78 79 :=
  .letOp (n := 78) (.exec (π.pc code 72) (StorePre (π.pc code 72) 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x68)) s ((π.pc code 72) + BitVec.ofNat 64 5)) 8) (movM64R64Effect (π.pc code 72) 0 (.sib 4 none 0 (.d8 0x68))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[73, 4]
    (.nil)

theorem instr_b7_15 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 78) bareMachine cm blockCode rmap%[(0, 73), (1, 75), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 72)
      [0x48, 0x89, 0x44, 0x24, 0x68] (o_b7_15 π)
      rmap%[(0, 73), (1, 75), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 73) := by
  have f15 := spec_4889442468 (π.pc code 72)
  exact InstrStepOn.ofInside (n := 78) (InstrInsideOn.exec (n := 78) (ρ' := rmap%[(0, 73), (1, 75), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 73) f15.facts (InstrSpec.runsEffect f15 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b7_16 (π : Placement) : Ops (OpOn Ram) 79 81 :=
  .letOp (n := 79) (.out (π.pc code 73) (leaR64Effect (π.pc code 73) 6 (.sib 4 none 0 (.d8 0x68))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 80) (.exec (π.pc code 73) (fun s => s.RIP = (π.pc code 73)) (leaR64Effect (π.pc code 73) 6 (.sib 4 none 0 (.d8 0x68))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b7_16 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 79) bareMachine cm blockCode rmap%[(0, 73), (1, 75), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 73)
      [0x48, 0x8D, 0x74, 0x24, 0x68] (o_b7_16 π)
      rmap%[(0, 73), (1, 75), (3, 3), (4, 4), (5, 5), (6, 79), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 74) := by
  have f16 := spec_488D742468 (π.pc code 73)
  refine InstrStepOn.ofInside (n := 79) (InstrInsideOn.out (n := 79) f16.facts (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 80) (ρ' := rmap%[(0, 73), (1, 75), (3, 3), (4, 4), (5, 5), (6, 79), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 74) f16.facts (InstrSpec.runsEffect f16 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b7_17 (π : Placement) : Ops (OpOn Ram) 81 83 :=
  .letOp (n := 81) (.out (π.pc code 74) (movR32Imm32Effect (π.pc code 74) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 82) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (movR32Imm32Effect (π.pc code 74) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b7_17 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 81) bareMachine cm blockCode rmap%[(0, 73), (1, 75), (3, 3), (4, 4), (5, 5), (6, 79), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 74)
      [0xBA, 0x01, 0x00, 0x00, 0x00] (o_b7_17 π)
      rmap%[(0, 73), (1, 75), (2, 81), (3, 3), (4, 4), (5, 5), (6, 79), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 75) := by
  have f17 := spec_BA01000000 (π.pc code 74)
  refine InstrStepOn.ofInside (n := 81) (InstrInsideOn.out (n := 81) f17.facts (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 82) (ρ' := rmap%[(0, 73), (1, 75), (2, 81), (3, 3), (4, 4), (5, 5), (6, 79), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 75) f17.facts (InstrSpec.runsEffect f17 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b7_18 (π : Placement) : Ops (OpOn Ram) 83 85 :=
  .letOp (n := 83) (.out (π.pc code 75) (movR64R64Effect (π.pc code 75) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 14] []) (.reg (.gpr 7))) #v[14]
    (.letOp (n := 84) (.exec (π.pc code 75) (fun s => s.RIP = (π.pc code 75)) (movR64R64Effect (π.pc code 75) 7 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.nil))

theorem instr_b7_18 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 83) bareMachine cm blockCode rmap%[(0, 73), (1, 75), (2, 81), (3, 3), (4, 4), (5, 5), (6, 79), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 75)
      [0x4C, 0x89, 0xF7] (o_b7_18 π)
      rmap%[(0, 73), (1, 75), (2, 81), (3, 3), (4, 4), (5, 5), (6, 79), (7, 83), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 76) := by
  have f18 := spec_4C89F7 (π.pc code 75)
  refine InstrStepOn.ofInside (n := 83) (InstrInsideOn.out (n := 83) f18.facts (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 84) (ρ' := rmap%[(0, 73), (1, 75), (2, 81), (3, 3), (4, 4), (5, 5), (6, 79), (7, 83), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 76) f18.facts (InstrSpec.runsEffect f18 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b7 (π : Placement) : Body Ram 85 :=
  .letOp (n := 85) (.out (π.pc code 76) (callEffect (fun _ => (π.sym "sha256Compress")) (π.pc code 77)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 86) (.exec (π.pc code 76) (PushPre (π.pc code 76) 5) (callEffect (fun _ => (π.sym "sha256Compress")) (π.pc code 77)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 87) (.const ⟨64, π.pc code 77⟩) #v[]
    (.terminate (.call ⟨.fn "sha256Compress", RegMap.args [(0, 73), (1, 75), (2, 81), (3, 3), (4, 85), (5, 5), (6, 79), (7, 83), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 88⟩ { target := .local 8, kept := #v[], arity := rfl, guard := some (Fin.last 87) }))))

theorem last_b7 [Bindings] (π : Placement) (ctx : FnCtx) (hsigs : env.Sigs ctx) (hcallees : env.CalleesBelow π) (cm blockCode : CodeMap) (hplaced : code.Placed π cm) :
    InstrLast (n := 85) bareMachine cm blockCode (ReachedV bareMachine cm code π ctx (ir π)) rmap%[(0, 73), (1, 75), (2, 81), (3, 3), (4, 4), (5, 5), (6, 79), (7, 83), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 76)
      (0xE8 :: immBytes 32 (π.rel32 code 4)) (t_b7 π) := by
  have hsig : ctx.sigOf "sha256Compress" = ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩ := hsigs.2.1
  have htgt : branchTarget (π.pc code 76) 5 ((π.rel32 code 4).signExtend 64) = π.sym "sha256Compress" :=
    hplaced.branchTarget_eq_sym (r := 4) rfl (.inr rfl) (by kernel_decide)
  have hlow : (π.sym "sha256Compress").toNat < 2 ^ 32 := hcallees.2.1
  have f19 : InstrSpec (π.pc code 76) (0xE8 :: immBytes 32 (π.rel32 code 4)) (PushPre (π.pc code 76) 5) (callEffect (fun _ => (π.sym "sha256Compress")) (π.pc code 77))
      [.gpr 4] [] [.reg 4, .rip] :=
    (VM.InstrSpec.ofBytes ((callEffect_footprint (π.pc code 76) (π.sym "sha256Compress") (π.pc code 77)).toInstrSpec (VM.call_step_fn (call_rel32_effect_step (π.pc code 76) (π.rel32 code 4) (htgt ▸ hlow)) htgt (VM.Placement.add_eq_pc _ _ (by kernel_decide))) (StorePre.of_stateOf (by lift_reads))) (by kernel_rfl))
  refine InstrLast.ofInside (n := 85) (InstrLastInside.out (n := 85) f19.facts (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 86) (ρ' := rmap%[(0, 73), (1, 75), (2, 81), (3, 3), (4, 85), (5, 5), (6, 79), (7, 83), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.sym "sha256Compress") f19.facts (InstrSpec.runsEffect f19 _) (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 87) (by kernel_rfl) (by kernel_rfl) (by rw [hsig]; kernel_decide) (by rw [hsig]; kernel_decide))

noncomputable def o_b8_0 (π : Placement) : Ops (OpOn Ram) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 77) (StorePre (π.pc code 77) 8 (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 77) + BitVec.ofNat 64 8)) 8) (movM64Imm32Effect (π.pc code 77) (.sib 4 none 0 .none) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil)

theorem instr_b8_0 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) bareMachine cm blockCode (entryMap (live 8)) (π.pc code 77)
      [0x48, 0xC7, 0x04, 0x24, 0x00, 0x00, 0x00, 0x00] (o_b8_0 π)
      rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 78) := by
  have f0 : InstrSpec (π.pc code 77) [0x48, 0xC7, 0x04, 0x24, 0x00, 0x00, 0x00, 0x00] (StorePre (π.pc code 77) 8 (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 77) + BitVec.ofNat 64 8)) 8) (movM64Imm32Effect (π.pc code 77) (.sib 4 none 0 .none) 0x0)
      [.gpr 4] [] [.rip] :=
    ((movM64Imm32Effect_footprint (π.pc code 77) (.sib 4 none 0 .none) 0x0).toInstrSpec (mov_m64_imm32_effect_step (π.pc code 77) 0x48 (by kernel_decide) (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0) (StorePre.of_addr rfl))
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 78) f0.facts (InstrSpec.runsEffect f0 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b8_1 (π : Placement) : Ops (OpOn Ram) 56 57 :=
  .letOp (n := 56) (.exec (π.pc code 78) (StorePre (π.pc code 78) 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 78) + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect (π.pc code 78) (.sib 4 none 0 (.d8 0x8)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil)

theorem instr_b8_1 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) bareMachine cm blockCode rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 78)
      [0x48, 0xC7, 0x44, 0x24, 0x08, 0x00, 0x00, 0x00, 0x00] (o_b8_1 π)
      rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 79) := by
  have f1 : InstrSpec (π.pc code 78) [0x48, 0xC7, 0x44, 0x24, 0x08, 0x00, 0x00, 0x00, 0x00] (StorePre (π.pc code 78) 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 78) + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect (π.pc code 78) (.sib 4 none 0 (.d8 0x8)) 0x0)
      [.gpr 4] [] [.rip] :=
    ((movM64Imm32Effect_footprint (π.pc code 78) (.sib 4 none 0 (.d8 0x8)) 0x0).toInstrSpec (mov_m64_imm32_effect_step (π.pc code 78) 0x48 (by kernel_decide) (.sib 4 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0) (StorePre.of_addr rfl))
  exact InstrStepOn.ofInside (n := 56) (InstrInsideOn.exec (n := 56) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 79) f1.facts (InstrSpec.runsEffect f1 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b8_2 (π : Placement) : Ops (OpOn Ram) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 79) (StorePre (π.pc code 79) 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 79) + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect (π.pc code 79) (.sib 4 none 0 (.d8 0x10)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil)

theorem instr_b8_2 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) bareMachine cm blockCode rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 79)
      [0x48, 0xC7, 0x44, 0x24, 0x10, 0x00, 0x00, 0x00, 0x00] (o_b8_2 π)
      rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 80) := by
  have f2 : InstrSpec (π.pc code 79) [0x48, 0xC7, 0x44, 0x24, 0x10, 0x00, 0x00, 0x00, 0x00] (StorePre (π.pc code 79) 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 79) + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect (π.pc code 79) (.sib 4 none 0 (.d8 0x10)) 0x0)
      [.gpr 4] [] [.rip] :=
    ((movM64Imm32Effect_footprint (π.pc code 79) (.sib 4 none 0 (.d8 0x10)) 0x0).toInstrSpec (mov_m64_imm32_effect_step (π.pc code 79) 0x48 (by kernel_decide) (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0) (StorePre.of_addr rfl))
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 80) f2.facts (InstrSpec.runsEffect f2 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b8_3 (π : Placement) : Ops (OpOn Ram) 58 59 :=
  .letOp (n := 58) (.exec (π.pc code 80) (StorePre (π.pc code 80) 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 80) + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect (π.pc code 80) (.sib 4 none 0 (.d8 0x18)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil)

theorem instr_b8_3 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) bareMachine cm blockCode rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 80)
      [0x48, 0xC7, 0x44, 0x24, 0x18, 0x00, 0x00, 0x00, 0x00] (o_b8_3 π)
      rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 81) := by
  have f3 : InstrSpec (π.pc code 80) [0x48, 0xC7, 0x44, 0x24, 0x18, 0x00, 0x00, 0x00, 0x00] (StorePre (π.pc code 80) 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 80) + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect (π.pc code 80) (.sib 4 none 0 (.d8 0x18)) 0x0)
      [.gpr 4] [] [.rip] :=
    ((movM64Imm32Effect_footprint (π.pc code 80) (.sib 4 none 0 (.d8 0x18)) 0x0).toInstrSpec (mov_m64_imm32_effect_step (π.pc code 80) 0x48 (by kernel_decide) (.sib 4 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0) (StorePre.of_addr rfl))
  exact InstrStepOn.ofInside (n := 58) (InstrInsideOn.exec (n := 58) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 81) f3.facts (InstrSpec.runsEffect f3 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b8_4 (π : Placement) : Ops (OpOn Ram) 59 60 :=
  .letOp (n := 59) (.exec (π.pc code 81) (StorePre (π.pc code 81) 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 81) + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect (π.pc code 81) (.sib 4 none 0 (.d8 0x20)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil)

theorem instr_b8_4 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) bareMachine cm blockCode rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 81)
      [0x48, 0xC7, 0x44, 0x24, 0x20, 0x00, 0x00, 0x00, 0x00] (o_b8_4 π)
      rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 82) := by
  have f4 : InstrSpec (π.pc code 81) [0x48, 0xC7, 0x44, 0x24, 0x20, 0x00, 0x00, 0x00, 0x00] (StorePre (π.pc code 81) 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 81) + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect (π.pc code 81) (.sib 4 none 0 (.d8 0x20)) 0x0)
      [.gpr 4] [] [.rip] :=
    ((movM64Imm32Effect_footprint (π.pc code 81) (.sib 4 none 0 (.d8 0x20)) 0x0).toInstrSpec (mov_m64_imm32_effect_step (π.pc code 81) 0x48 (by kernel_decide) (.sib 4 none 0 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0) (StorePre.of_addr rfl))
  exact InstrStepOn.ofInside (n := 59) (InstrInsideOn.exec (n := 59) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 82) f4.facts (InstrSpec.runsEffect f4 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b8_5 (π : Placement) : Ops (OpOn Ram) 60 61 :=
  .letOp (n := 60) (.exec (π.pc code 82) (StorePre (π.pc code 82) 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 82) + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect (π.pc code 82) (.sib 4 none 0 (.d8 0x28)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil)

theorem instr_b8_5 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) bareMachine cm blockCode rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 82)
      [0x48, 0xC7, 0x44, 0x24, 0x28, 0x00, 0x00, 0x00, 0x00] (o_b8_5 π)
      rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 83) := by
  have f5 : InstrSpec (π.pc code 82) [0x48, 0xC7, 0x44, 0x24, 0x28, 0x00, 0x00, 0x00, 0x00] (StorePre (π.pc code 82) 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 82) + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect (π.pc code 82) (.sib 4 none 0 (.d8 0x28)) 0x0)
      [.gpr 4] [] [.rip] :=
    ((movM64Imm32Effect_footprint (π.pc code 82) (.sib 4 none 0 (.d8 0x28)) 0x0).toInstrSpec (mov_m64_imm32_effect_step (π.pc code 82) 0x48 (by kernel_decide) (.sib 4 none 0 (.d8 0x28)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0) (StorePre.of_addr rfl))
  exact InstrStepOn.ofInside (n := 60) (InstrInsideOn.exec (n := 60) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 83) f5.facts (InstrSpec.runsEffect f5 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b8 (π : Placement) : Body Ram 61 :=
  .letOp (n := 61) (.exec (π.pc code 83) (StorePre (π.pc code 83) 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 83) + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect (π.pc code 83) (.sib 4 none 0 (.d8 0x30)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 9, RegMap.args [(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))

theorem last_b8 [Bindings] (π : Placement) (ctx : FnCtx) (cm blockCode : CodeMap) :
    InstrLast (n := 61) bareMachine cm blockCode (ReachedV bareMachine cm code π ctx (ir π)) rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 83)
      [0x48, 0xC7, 0x44, 0x24, 0x30, 0x00, 0x00, 0x00, 0x00] (t_b8 π) := by
  have f6 : InstrSpec (π.pc code 83) [0x48, 0xC7, 0x44, 0x24, 0x30, 0x00, 0x00, 0x00, 0x00] (StorePre (π.pc code 83) 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 83) + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect (π.pc code 83) (.sib 4 none 0 (.d8 0x30)) 0x0)
      [.gpr 4] [] [.rip] :=
    ((movM64Imm32Effect_footprint (π.pc code 83) (.sib 4 none 0 (.d8 0x30)) 0x0).toInstrSpec (mov_m64_imm32_effect_step (π.pc code 83) 0x48 (by kernel_decide) (.sib 4 none 0 (.d8 0x30)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0) (StorePre.of_addr rfl))
  exact InstrLast.ofInside (n := 61) (InstrLastInside.exec (n := 61) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (π.pc code 84)) f6.facts (InstrSpec.runsEffect f6 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 62) (by kernel_rfl) (by kernel_decide)))

noncomputable def o_b9_0 (π : Placement) : Ops (OpOn Ram) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 84) (shlR64Effect (π.pc code 84) 4 13 9) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 13))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 84) (fun s => s.RIP = (π.pc code 84)) (shlR64Effect (π.pc code 84) 4 13 9) (Reg.operands [.gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[13]
    (.nil))

theorem instr_b9_0 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) bareMachine cm blockCode (entryMap (live 9)) (π.pc code 84)
      [0x49, 0xC1, 0xE5, 0x09] (o_b9_0 π)
      rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 85) := by
  have f0 : InstrSpec (π.pc code 84) [0x49, 0xC1, 0xE5, 0x09] (fun s => s.RIP = (π.pc code 84)) (shlR64Effect (π.pc code 84) 4 13 9)
      [.gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 13, .flags, .rip] :=
    ((shlR64Effect_footprint (π.pc code 84) 4 13 9).toInstrSpec (shl_r64_imm8_effect_step (π.pc code 84) 0x49 0xe5 0x9 (by kernel_decide) (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0.facts (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 85) f0.facts (InstrSpec.runsEffect f0 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b9_1 (π : Placement) : Ops (OpOn Ram) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 85) (shlR32Effect (π.pc code 85) 4 12 3) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 12))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 85) (fun s => s.RIP = (π.pc code 85)) (shlR32Effect (π.pc code 85) 4 12 3) (Reg.operands [.gpr 12, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[12]
    (.nil))

theorem instr_b9_1 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) bareMachine cm blockCode rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 85)
      [0x41, 0xC1, 0xE4, 0x03] (o_b9_1 π)
      rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 57), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 86) := by
  have f1 : InstrSpec (π.pc code 85) [0x41, 0xC1, 0xE4, 0x03] (fun s => s.RIP = (π.pc code 85)) (shlR32Effect (π.pc code 85) 4 12 3)
      [.gpr 12, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 12, .flags, .rip] :=
    ((shlR32Effect_footprint (π.pc code 85) 4 12 3).toInstrSpec (shl_r32_imm8_rex_effect_step (π.pc code 85) 0x41 0xe4 0x3 (by kernel_decide) (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1.facts (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 57), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 86) f1.facts (InstrSpec.runsEffect f1 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b9_2 (π : Placement) : Ops (OpOn Ram) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 86) (orR64R64Effect (π.pc code 86) 12 13) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 13] []) (.reg (.gpr 12))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 86) (fun s => s.RIP = (π.pc code 86)) (orR64R64Effect (π.pc code 86) 12 13) (Reg.operands [.gpr 12, .gpr 13] [])) #v[57, 55]
    (.nil))

theorem instr_b9_2 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) bareMachine cm blockCode rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 57), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 86)
      [0x4D, 0x09, 0xEC] (o_b9_2 π)
      rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 59), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 87) := by
  have f2 : InstrSpec (π.pc code 86) [0x4D, 0x09, 0xEC] (fun s => s.RIP = (π.pc code 86)) (orR64R64Effect (π.pc code 86) 12 13)
      [.gpr 12, .gpr 13] [] [.reg 12, .flags, .rip] :=
    ((orR64R64Effect_footprint (π.pc code 86) 12 13).toInstrSpec (or_r64_r64_effect_step (π.pc code 86) 0x4d 0xec (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2.facts (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 59), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 87) f2.facts (InstrSpec.runsEffect f2 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b9_3 (π : Placement) : Ops (OpOn Ram) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 87) (bswapR64Effect (π.pc code 87) 3 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12] []) (.reg (.gpr 12))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 87) (fun s => s.RIP = (π.pc code 87)) (bswapR64Effect (π.pc code 87) 3 12) (Reg.operands [.gpr 12] [])) #v[59]
    (.nil))

theorem instr_b9_3 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) bareMachine cm blockCode rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 59), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 87)
      [0x49, 0x0F, 0xCC] (o_b9_3 π)
      rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 88) := by
  have f3 : InstrSpec (π.pc code 87) [0x49, 0x0F, 0xCC] (fun s => s.RIP = (π.pc code 87)) (bswapR64Effect (π.pc code 87) 3 12)
      [.gpr 12] [] [.reg 12, .rip] :=
    ((bswapR64Effect_footprint (π.pc code 87) 3 12).toInstrSpec (bswap_r64_effect_step (π.pc code 87) 0x49 (by kernel_decide) 0xcc (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3.facts (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 88) f3.facts (InstrSpec.runsEffect f3 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b9_4 (π : Placement) : Ops (OpOn Ram) 63 64 :=
  .letOp (n := 63) (.exec (π.pc code 88) (StorePre (π.pc code 88) 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 88) + BitVec.ofNat 64 5)) 8) (movM64R64Effect (π.pc code 88) 12 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 12, .gpr 4] [])) #v[61, 4]
    (.nil)

theorem instr_b9_4 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) bareMachine cm blockCode rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 88)
      [0x4C, 0x89, 0x64, 0x24, 0x38] (o_b9_4 π)
      rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 89) := by
  have f4 : InstrSpec (π.pc code 88) [0x4C, 0x89, 0x64, 0x24, 0x38] (StorePre (π.pc code 88) 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 88) + BitVec.ofNat 64 5)) 8) (movM64R64Effect (π.pc code 88) 12 (.sib 4 none 0 (.d8 0x38)))
      [.gpr 12, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (π.pc code 88) 12 (.sib 4 none 0 (.d8 0x38))).toInstrSpec (mov_m64_r64_effect_step (π.pc code 88) 0x4c (by kernel_decide) 4 (.sib 4 none 0 (.d8 0x38)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (StorePre.of_addr rfl))
  exact InstrStepOn.ofInside (n := 63) (InstrInsideOn.exec (n := 63) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 89) f4.facts (InstrSpec.runsEffect f4 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b9_5 (π : Placement) : Ops (OpOn Ram) 64 65 :=
  .letOp (n := 64) (.exec (π.pc code 89) (StorePre (π.pc code 89) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa0)) s ((π.pc code 89) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 89) 12 (.sib 4 none 0 (.d32 0xa0))) (Reg.operands [.gpr 12, .gpr 4] [])) #v[61, 4]
    (.nil)

theorem instr_b9_5 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) bareMachine cm blockCode rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 89)
      [0x4C, 0x89, 0xA4, 0x24, 0xA0, 0x00, 0x00, 0x00] (o_b9_5 π)
      rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 90) := by
  have f5 : InstrSpec (π.pc code 89) [0x4C, 0x89, 0xA4, 0x24, 0xA0, 0x00, 0x00, 0x00] (StorePre (π.pc code 89) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa0)) s ((π.pc code 89) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 89) 12 (.sib 4 none 0 (.d32 0xa0)))
      [.gpr 12, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (π.pc code 89) 12 (.sib 4 none 0 (.d32 0xa0))).toInstrSpec (mov_m64_r64_effect_step (π.pc code 89) 0x4c (by kernel_decide) 4 (.sib 4 none 0 (.d32 0xa0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (StorePre.of_addr rfl))
  exact InstrStepOn.ofInside (n := 64) (InstrInsideOn.exec (n := 64) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 90) f5.facts (InstrSpec.runsEffect f5 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b9_6 (π : Placement) : Ops (OpOn Ram) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 90) (movR64M64Effect (π.pc code 90) 0 (.sib 4 none 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 90) (LoadPre (π.pc code 90) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 90) + BitVec.ofNat 64 5)) 8) (movR64M64Effect (π.pc code 90) 0 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b9_6 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) bareMachine cm blockCode rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 90)
      [0x48, 0x8B, 0x44, 0x24, 0x30] (o_b9_6 π)
      rmap%[(0, 65), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 91) := by
  have f6 := spec_488B442430 (π.pc code 90)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f6.facts (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 65), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 91) f6.facts (InstrSpec.runsEffect f6 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b9_7 (π : Placement) : Ops (OpOn Ram) 67 68 :=
  .letOp (n := 67) (.exec (π.pc code 91) (StorePre (π.pc code 91) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x98)) s ((π.pc code 91) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 91) 0 (.sib 4 none 0 (.d32 0x98))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[65, 4]
    (.nil)

theorem instr_b9_7 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) bareMachine cm blockCode rmap%[(0, 65), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 91)
      [0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00] (o_b9_7 π)
      rmap%[(0, 65), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 92) := by
  have f7 := spec_4889842498000000 (π.pc code 91)
  exact InstrStepOn.ofInside (n := 67) (InstrInsideOn.exec (n := 67) (ρ' := rmap%[(0, 65), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 92) f7.facts (InstrSpec.runsEffect f7 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b9_8 (π : Placement) : Ops (OpOn Ram) 68 70 :=
  .letOp (n := 68) (.out (π.pc code 92) (movR64M64Effect (π.pc code 92) 0 (.sib 4 none 0 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 69) (.exec (π.pc code 92) (LoadPre (π.pc code 92) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 92) + BitVec.ofNat 64 5)) 8) (movR64M64Effect (π.pc code 92) 0 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b9_8 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 68) bareMachine cm blockCode rmap%[(0, 65), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 92)
      [0x48, 0x8B, 0x44, 0x24, 0x28] (o_b9_8 π)
      rmap%[(0, 68), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 93) := by
  have f8 := spec_488B442428 (π.pc code 92)
  refine InstrStepOn.ofInside (n := 68) (InstrInsideOn.out (n := 68) f8.facts (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 69) (ρ' := rmap%[(0, 68), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 93) f8.facts (InstrSpec.runsEffect f8 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b9_9 (π : Placement) : Ops (OpOn Ram) 70 71 :=
  .letOp (n := 70) (.exec (π.pc code 93) (StorePre (π.pc code 93) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x90)) s ((π.pc code 93) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 93) 0 (.sib 4 none 0 (.d32 0x90))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[68, 4]
    (.nil)

theorem instr_b9_9 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 70) bareMachine cm blockCode rmap%[(0, 68), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 93)
      [0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00] (o_b9_9 π)
      rmap%[(0, 68), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 94) := by
  have f9 := spec_4889842490000000 (π.pc code 93)
  exact InstrStepOn.ofInside (n := 70) (InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 68), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 94) f9.facts (InstrSpec.runsEffect f9 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b9_10 (π : Placement) : Ops (OpOn Ram) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 94) (movR64M64Effect (π.pc code 94) 0 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 72) (.exec (π.pc code 94) (LoadPre (π.pc code 94) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 94) + BitVec.ofNat 64 5)) 8) (movR64M64Effect (π.pc code 94) 0 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b9_10 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) bareMachine cm blockCode rmap%[(0, 68), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 94)
      [0x48, 0x8B, 0x44, 0x24, 0x20] (o_b9_10 π)
      rmap%[(0, 71), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 95) := by
  have f10 := spec_488B442420 (π.pc code 94)
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f10.facts (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 71), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 95) f10.facts (InstrSpec.runsEffect f10 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b9_11 (π : Placement) : Ops (OpOn Ram) 73 74 :=
  .letOp (n := 73) (.exec (π.pc code 95) (StorePre (π.pc code 95) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s ((π.pc code 95) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 95) 0 (.sib 4 none 0 (.d32 0x88))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[71, 4]
    (.nil)

theorem instr_b9_11 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) bareMachine cm blockCode rmap%[(0, 71), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 95)
      [0x48, 0x89, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00] (o_b9_11 π)
      rmap%[(0, 71), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 96) := by
  have f11 := spec_4889842488000000 (π.pc code 95)
  exact InstrStepOn.ofInside (n := 73) (InstrInsideOn.exec (n := 73) (ρ' := rmap%[(0, 71), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 96) f11.facts (InstrSpec.runsEffect f11 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b9_12 (π : Placement) : Ops (OpOn Ram) 74 76 :=
  .letOp (n := 74) (.out (π.pc code 96) (movR64M64Effect (π.pc code 96) 0 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 75) (.exec (π.pc code 96) (LoadPre (π.pc code 96) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 96) + BitVec.ofNat 64 5)) 8) (movR64M64Effect (π.pc code 96) 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b9_12 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 74) bareMachine cm blockCode rmap%[(0, 71), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 96)
      [0x48, 0x8B, 0x44, 0x24, 0x18] (o_b9_12 π)
      rmap%[(0, 74), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 97) := by
  have f12 := spec_488B442418 (π.pc code 96)
  refine InstrStepOn.ofInside (n := 74) (InstrInsideOn.out (n := 74) f12.facts (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 75) (ρ' := rmap%[(0, 74), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 97) f12.facts (InstrSpec.runsEffect f12 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b9_13 (π : Placement) : Ops (OpOn Ram) 76 77 :=
  .letOp (n := 76) (.exec (π.pc code 97) (StorePre (π.pc code 97) 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s ((π.pc code 97) + BitVec.ofNat 64 8)) 8) (movM64R64Effect (π.pc code 97) 0 (.sib 4 none 0 (.d32 0x80))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[74, 4]
    (.nil)

theorem instr_b9_13 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 76) bareMachine cm blockCode rmap%[(0, 74), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 97)
      [0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00] (o_b9_13 π)
      rmap%[(0, 74), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 98) := by
  have f13 := spec_4889842480000000 (π.pc code 97)
  exact InstrStepOn.ofInside (n := 76) (InstrInsideOn.exec (n := 76) (ρ' := rmap%[(0, 74), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 98) f13.facts (InstrSpec.runsEffect f13 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b9_14 (π : Placement) : Ops (OpOn Ram) 77 79 :=
  .letOp (n := 77) (.out (π.pc code 98) (movR64M64Effect (π.pc code 98) 0 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 78) (.exec (π.pc code 98) (LoadPre (π.pc code 98) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 98) + BitVec.ofNat 64 5)) 8) (movR64M64Effect (π.pc code 98) 0 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b9_14 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 77) bareMachine cm blockCode rmap%[(0, 74), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 98)
      [0x48, 0x8B, 0x44, 0x24, 0x10] (o_b9_14 π)
      rmap%[(0, 77), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 99) := by
  have f14 := spec_488B442410 (π.pc code 98)
  refine InstrStepOn.ofInside (n := 77) (InstrInsideOn.out (n := 77) f14.facts (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 78) (ρ' := rmap%[(0, 77), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 99) f14.facts (InstrSpec.runsEffect f14 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b9_15 (π : Placement) : Ops (OpOn Ram) 79 80 :=
  .letOp (n := 79) (.exec (π.pc code 99) (StorePre (π.pc code 99) 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s ((π.pc code 99) + BitVec.ofNat 64 5)) 8) (movM64R64Effect (π.pc code 99) 0 (.sib 4 none 0 (.d8 0x78))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[77, 4]
    (.nil)

theorem instr_b9_15 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 79) bareMachine cm blockCode rmap%[(0, 77), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 99)
      [0x48, 0x89, 0x44, 0x24, 0x78] (o_b9_15 π)
      rmap%[(0, 77), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 100) := by
  have f15 := spec_4889442478 (π.pc code 99)
  exact InstrStepOn.ofInside (n := 79) (InstrInsideOn.exec (n := 79) (ρ' := rmap%[(0, 77), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 100) f15.facts (InstrSpec.runsEffect f15 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b9_16 (π : Placement) : Ops (OpOn Ram) 80 82 :=
  .letOp (n := 80) (.out (π.pc code 100) (movR64M64Effect (π.pc code 100) 0 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 81) (.exec (π.pc code 100) (LoadPre (π.pc code 100) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 100) + BitVec.ofNat 64 4)) 8) (movR64M64Effect (π.pc code 100) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b9_16 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 80) bareMachine cm blockCode rmap%[(0, 77), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 100)
      [0x48, 0x8B, 0x04, 0x24] (o_b9_16 π)
      rmap%[(0, 80), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 101) := by
  have f16 := spec_488B0424 (π.pc code 100)
  refine InstrStepOn.ofInside (n := 80) (InstrInsideOn.out (n := 80) f16.facts (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 81) (ρ' := rmap%[(0, 80), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 101) f16.facts (InstrSpec.runsEffect f16 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b9_17 (π : Placement) : Ops (OpOn Ram) 82 84 :=
  .letOp (n := 82) (.out (π.pc code 101) (movR64M64Effect (π.pc code 101) 1 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 83) (.exec (π.pc code 101) (LoadPre (π.pc code 101) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 101) + BitVec.ofNat 64 5)) 8) (movR64M64Effect (π.pc code 101) 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b9_17 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 82) bareMachine cm blockCode rmap%[(0, 80), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 101)
      [0x48, 0x8B, 0x4C, 0x24, 0x08] (o_b9_17 π)
      rmap%[(0, 80), (1, 82), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 102) := by
  have f17 := spec_488B4C2408 (π.pc code 101)
  refine InstrStepOn.ofInside (n := 82) (InstrInsideOn.out (n := 82) f17.facts (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 83) (ρ' := rmap%[(0, 80), (1, 82), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 102) f17.facts (InstrSpec.runsEffect f17 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b9_18 (π : Placement) : Ops (OpOn Ram) 84 85 :=
  .letOp (n := 84) (.exec (π.pc code 102) (StorePre (π.pc code 102) 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s ((π.pc code 102) + BitVec.ofNat 64 5)) 8) (movM64R64Effect (π.pc code 102) 1 (.sib 4 none 0 (.d8 0x70))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[82, 4]
    (.nil)

theorem instr_b9_18 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 84) bareMachine cm blockCode rmap%[(0, 80), (1, 82), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 102)
      [0x48, 0x89, 0x4C, 0x24, 0x70] (o_b9_18 π)
      rmap%[(0, 80), (1, 82), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 103) := by
  have f18 := spec_48894C2470 (π.pc code 102)
  exact InstrStepOn.ofInside (n := 84) (InstrInsideOn.exec (n := 84) (ρ' := rmap%[(0, 80), (1, 82), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 103) f18.facts (InstrSpec.runsEffect f18 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b9_19 (π : Placement) : Ops (OpOn Ram) 85 86 :=
  .letOp (n := 85) (.exec (π.pc code 103) (StorePre (π.pc code 103) 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x68)) s ((π.pc code 103) + BitVec.ofNat 64 5)) 8) (movM64R64Effect (π.pc code 103) 0 (.sib 4 none 0 (.d8 0x68))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[80, 4]
    (.nil)

theorem instr_b9_19 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 85) bareMachine cm blockCode rmap%[(0, 80), (1, 82), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 103)
      [0x48, 0x89, 0x44, 0x24, 0x68] (o_b9_19 π)
      rmap%[(0, 80), (1, 82), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 104) := by
  have f19 := spec_4889442468 (π.pc code 103)
  exact InstrStepOn.ofInside (n := 85) (InstrInsideOn.exec (n := 85) (ρ' := rmap%[(0, 80), (1, 82), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 104) f19.facts (InstrSpec.runsEffect f19 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b9_20 (π : Placement) : Ops (OpOn Ram) 86 88 :=
  .letOp (n := 86) (.out (π.pc code 104) (leaR64Effect (π.pc code 104) 6 (.sib 4 none 0 (.d8 0x68))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 87) (.exec (π.pc code 104) (fun s => s.RIP = (π.pc code 104)) (leaR64Effect (π.pc code 104) 6 (.sib 4 none 0 (.d8 0x68))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b9_20 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 86) bareMachine cm blockCode rmap%[(0, 80), (1, 82), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 104)
      [0x48, 0x8D, 0x74, 0x24, 0x68] (o_b9_20 π)
      rmap%[(0, 80), (1, 82), (3, 3), (4, 4), (5, 5), (6, 86), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 105) := by
  have f20 := spec_488D742468 (π.pc code 104)
  refine InstrStepOn.ofInside (n := 86) (InstrInsideOn.out (n := 86) f20.facts (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 87) (ρ' := rmap%[(0, 80), (1, 82), (3, 3), (4, 4), (5, 5), (6, 86), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 105) f20.facts (InstrSpec.runsEffect f20 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b9_21 (π : Placement) : Ops (OpOn Ram) 88 90 :=
  .letOp (n := 88) (.out (π.pc code 105) (movR32Imm32Effect (π.pc code 105) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 89) (.exec (π.pc code 105) (fun s => s.RIP = (π.pc code 105)) (movR32Imm32Effect (π.pc code 105) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b9_21 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 88) bareMachine cm blockCode rmap%[(0, 80), (1, 82), (3, 3), (4, 4), (5, 5), (6, 86), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 105)
      [0xBA, 0x01, 0x00, 0x00, 0x00] (o_b9_21 π)
      rmap%[(0, 80), (1, 82), (2, 88), (3, 3), (4, 4), (5, 5), (6, 86), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 106) := by
  have f21 := spec_BA01000000 (π.pc code 105)
  refine InstrStepOn.ofInside (n := 88) (InstrInsideOn.out (n := 88) f21.facts (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 89) (ρ' := rmap%[(0, 80), (1, 82), (2, 88), (3, 3), (4, 4), (5, 5), (6, 86), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 106) f21.facts (InstrSpec.runsEffect f21 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b9_22 (π : Placement) : Ops (OpOn Ram) 90 92 :=
  .letOp (n := 90) (.out (π.pc code 106) (movR64R64Effect (π.pc code 106) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 14] []) (.reg (.gpr 7))) #v[14]
    (.letOp (n := 91) (.exec (π.pc code 106) (fun s => s.RIP = (π.pc code 106)) (movR64R64Effect (π.pc code 106) 7 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.nil))

theorem instr_b9_22 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 90) bareMachine cm blockCode rmap%[(0, 80), (1, 82), (2, 88), (3, 3), (4, 4), (5, 5), (6, 86), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 106)
      [0x4C, 0x89, 0xF7] (o_b9_22 π)
      rmap%[(0, 80), (1, 82), (2, 88), (3, 3), (4, 4), (5, 5), (6, 86), (7, 90), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 107) := by
  have f22 := spec_4C89F7 (π.pc code 106)
  refine InstrStepOn.ofInside (n := 90) (InstrInsideOn.out (n := 90) f22.facts (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 91) (ρ' := rmap%[(0, 80), (1, 82), (2, 88), (3, 3), (4, 4), (5, 5), (6, 86), (7, 90), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 107) f22.facts (InstrSpec.runsEffect f22 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b9 (π : Placement) : Body Ram 92 :=
  .letOp (n := 92) (.out (π.pc code 107) (callEffect (fun _ => (π.sym "sha256Compress")) (π.pc code 108)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 93) (.exec (π.pc code 107) (PushPre (π.pc code 107) 5) (callEffect (fun _ => (π.sym "sha256Compress")) (π.pc code 108)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 94) (.const ⟨64, π.pc code 108⟩) #v[]
    (.terminate (.call ⟨.fn "sha256Compress", RegMap.args [(0, 80), (1, 82), (2, 88), (3, 3), (4, 92), (5, 5), (6, 86), (7, 90), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 95⟩ { target := .local 10, kept := #v[], arity := rfl, guard := some (Fin.last 94) }))))

theorem last_b9 [Bindings] (π : Placement) (ctx : FnCtx) (hsigs : env.Sigs ctx) (hcallees : env.CalleesBelow π) (cm blockCode : CodeMap) (hplaced : code.Placed π cm) :
    InstrLast (n := 92) bareMachine cm blockCode (ReachedV bareMachine cm code π ctx (ir π)) rmap%[(0, 80), (1, 82), (2, 88), (3, 3), (4, 4), (5, 5), (6, 86), (7, 90), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 107)
      (0xE8 :: immBytes 32 (π.rel32 code 5)) (t_b9 π) := by
  have hsig : ctx.sigOf "sha256Compress" = ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩ := hsigs.2.1
  have htgt : branchTarget (π.pc code 107) 5 ((π.rel32 code 5).signExtend 64) = π.sym "sha256Compress" :=
    hplaced.branchTarget_eq_sym (r := 5) rfl (.inr rfl) (by kernel_decide)
  have hlow : (π.sym "sha256Compress").toNat < 2 ^ 32 := hcallees.2.1
  have f23 : InstrSpec (π.pc code 107) (0xE8 :: immBytes 32 (π.rel32 code 5)) (PushPre (π.pc code 107) 5) (callEffect (fun _ => (π.sym "sha256Compress")) (π.pc code 108))
      [.gpr 4] [] [.reg 4, .rip] :=
    (VM.InstrSpec.ofBytes ((callEffect_footprint (π.pc code 107) (π.sym "sha256Compress") (π.pc code 108)).toInstrSpec (VM.call_step_fn (call_rel32_effect_step (π.pc code 107) (π.rel32 code 5) (htgt ▸ hlow)) htgt (VM.Placement.add_eq_pc _ _ (by kernel_decide))) (StorePre.of_stateOf (by lift_reads))) (by kernel_rfl))
  refine InstrLast.ofInside (n := 92) (InstrLastInside.out (n := 92) f23.facts (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 93) (ρ' := rmap%[(0, 80), (1, 82), (2, 88), (3, 3), (4, 92), (5, 5), (6, 86), (7, 90), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.sym "sha256Compress") f23.facts (InstrSpec.runsEffect f23 _) (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 94) (by kernel_rfl) (by kernel_rfl) (by rw [hsig]; kernel_decide) (by rw [hsig]; kernel_decide))

noncomputable def o_b10_0 (π : Placement) : Ops (OpOn Ram) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 108) (movR32M32LowEffect (π.pc code 108) 0 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 108) (LoadPre (π.pc code 108) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 108) + BitVec.ofNat 64 4)) 4) (movR32M32LowEffect (π.pc code 108) 0 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b10_0 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) bareMachine cm blockCode (entryMap (live 10)) (π.pc code 108)
      [0x8B, 0x44, 0x24, 0x40] (o_b10_0 π)
      rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 109) := by
  have f0 : InstrSpec (π.pc code 108) [0x8B, 0x44, 0x24, 0x40] (LoadPre (π.pc code 108) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 108) + BitVec.ofNat 64 4)) 4) (movR32M32LowEffect (π.pc code 108) 0 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 4] [] [.reg 0, .rip] :=
    ((movR32M32LowEffect_footprint (π.pc code 108) 0 (.sib 4 none 0 (.d8 0x40))).toInstrSpec (mov_r32_m32_low_effect_step (π.pc code 108) 0 (.sib 4 none 0 (.d8 0x40)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (LoadPre.of_addr rfl))
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0.facts (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 109) f0.facts (InstrSpec.runsEffect f0 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_1 (π : Placement) : Ops (OpOn Ram) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 109) (movR32M32LowEffect (π.pc code 109) 1 (.sib 4 none 0 (.d8 0x44))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 109) (LoadPre (π.pc code 109) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x44)) s ((π.pc code 109) + BitVec.ofNat 64 4)) 4) (movR32M32LowEffect (π.pc code 109) 1 (.sib 4 none 0 (.d8 0x44))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b10_1 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) bareMachine cm blockCode rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 109)
      [0x8B, 0x4C, 0x24, 0x44] (o_b10_1 π)
      rmap%[(0, 55), (1, 57), (3, 3), (4, 4), (5, 5), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 110) := by
  have f1 : InstrSpec (π.pc code 109) [0x8B, 0x4C, 0x24, 0x44] (LoadPre (π.pc code 109) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x44)) s ((π.pc code 109) + BitVec.ofNat 64 4)) 4) (movR32M32LowEffect (π.pc code 109) 1 (.sib 4 none 0 (.d8 0x44)))
      [.gpr 4] [] [.reg 1, .rip] :=
    ((movR32M32LowEffect_footprint (π.pc code 109) 1 (.sib 4 none 0 (.d8 0x44))).toInstrSpec (mov_r32_m32_low_effect_step (π.pc code 109) 1 (.sib 4 none 0 (.d8 0x44)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (LoadPre.of_addr rfl))
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1.facts (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 57), (3, 3), (4, 4), (5, 5), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 110) f1.facts (InstrSpec.runsEffect f1 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_2 (π : Placement) : Ops (OpOn Ram) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 110) (bswapR32Effect (π.pc code 110) 2 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 110) (fun s => s.RIP = (π.pc code 110)) (bswapR32Effect (π.pc code 110) 2 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b10_2 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) bareMachine cm blockCode rmap%[(0, 55), (1, 57), (3, 3), (4, 4), (5, 5), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 110)
      [0x0F, 0xC8] (o_b10_2 π)
      rmap%[(0, 59), (1, 57), (3, 3), (4, 4), (5, 5), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 111) := by
  have f2 : InstrSpec (π.pc code 110) [0x0F, 0xC8] (fun s => s.RIP = (π.pc code 110)) (bswapR32Effect (π.pc code 110) 2 0)
      [.gpr 0] [] [.reg 0, .rip] :=
    ((bswapR32Effect_footprint (π.pc code 110) 2 0).toInstrSpec (bswap_r32_effect_step (π.pc code 110) 0xc8 (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2.facts (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 59), (1, 57), (3, 3), (4, 4), (5, 5), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 111) f2.facts (InstrSpec.runsEffect f2 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_3 (π : Placement) : Ops (OpOn Ram) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 111) (bswapR32Effect (π.pc code 111) 2 1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 111) (fun s => s.RIP = (π.pc code 111)) (bswapR32Effect (π.pc code 111) 2 1) (Reg.operands [.gpr 1] [])) #v[57]
    (.nil))

theorem instr_b10_3 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) bareMachine cm blockCode rmap%[(0, 59), (1, 57), (3, 3), (4, 4), (5, 5), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 111)
      [0x0F, 0xC9] (o_b10_3 π)
      rmap%[(0, 59), (1, 61), (3, 3), (4, 4), (5, 5), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 112) := by
  have f3 : InstrSpec (π.pc code 111) [0x0F, 0xC9] (fun s => s.RIP = (π.pc code 111)) (bswapR32Effect (π.pc code 111) 2 1)
      [.gpr 1] [] [.reg 1, .rip] :=
    ((bswapR32Effect_footprint (π.pc code 111) 2 1).toInstrSpec (bswap_r32_effect_step (π.pc code 111) 0xc9 (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3.facts (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 59), (1, 61), (3, 3), (4, 4), (5, 5), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 112) f3.facts (InstrSpec.runsEffect f3 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_4 (π : Placement) : Ops (OpOn Ram) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 112) (movR32M32LowEffect (π.pc code 112) 2 (.sib 4 none 0 (.d8 0x48))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 112) (LoadPre (π.pc code 112) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s ((π.pc code 112) + BitVec.ofNat 64 4)) 4) (movR32M32LowEffect (π.pc code 112) 2 (.sib 4 none 0 (.d8 0x48))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b10_4 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) bareMachine cm blockCode rmap%[(0, 59), (1, 61), (3, 3), (4, 4), (5, 5), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 112)
      [0x8B, 0x54, 0x24, 0x48] (o_b10_4 π)
      rmap%[(0, 59), (1, 61), (2, 63), (3, 3), (4, 4), (5, 5), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 113) := by
  have f4 : InstrSpec (π.pc code 112) [0x8B, 0x54, 0x24, 0x48] (LoadPre (π.pc code 112) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s ((π.pc code 112) + BitVec.ofNat 64 4)) 4) (movR32M32LowEffect (π.pc code 112) 2 (.sib 4 none 0 (.d8 0x48)))
      [.gpr 4] [] [.reg 2, .rip] :=
    ((movR32M32LowEffect_footprint (π.pc code 112) 2 (.sib 4 none 0 (.d8 0x48))).toInstrSpec (mov_r32_m32_low_effect_step (π.pc code 112) 2 (.sib 4 none 0 (.d8 0x48)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (LoadPre.of_addr rfl))
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4.facts (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 59), (1, 61), (2, 63), (3, 3), (4, 4), (5, 5), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 113) f4.facts (InstrSpec.runsEffect f4 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_5 (π : Placement) : Ops (OpOn Ram) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 113) (bswapR32Effect (π.pc code 113) 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 113) (fun s => s.RIP = (π.pc code 113)) (bswapR32Effect (π.pc code 113) 2 2) (Reg.operands [.gpr 2] [])) #v[63]
    (.nil))

theorem instr_b10_5 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) bareMachine cm blockCode rmap%[(0, 59), (1, 61), (2, 63), (3, 3), (4, 4), (5, 5), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 113)
      [0x0F, 0xCA] (o_b10_5 π)
      rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 114) := by
  have f5 : InstrSpec (π.pc code 113) [0x0F, 0xCA] (fun s => s.RIP = (π.pc code 113)) (bswapR32Effect (π.pc code 113) 2 2)
      [.gpr 2] [] [.reg 2, .rip] :=
    ((bswapR32Effect_footprint (π.pc code 113) 2 2).toInstrSpec (bswap_r32_effect_step (π.pc code 113) 0xca (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5.facts (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 114) f5.facts (InstrSpec.runsEffect f5 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_6 (π : Placement) : Ops (OpOn Ram) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 114) (movR32M32LowEffect (π.pc code 114) 6 (.sib 4 none 0 (.d8 0x4c))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 114) (LoadPre (π.pc code 114) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4c)) s ((π.pc code 114) + BitVec.ofNat 64 4)) 4) (movR32M32LowEffect (π.pc code 114) 6 (.sib 4 none 0 (.d8 0x4c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b10_6 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) bareMachine cm blockCode rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 114)
      [0x8B, 0x74, 0x24, 0x4C] (o_b10_6 π)
      rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 115) := by
  have f6 : InstrSpec (π.pc code 114) [0x8B, 0x74, 0x24, 0x4C] (LoadPre (π.pc code 114) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4c)) s ((π.pc code 114) + BitVec.ofNat 64 4)) 4) (movR32M32LowEffect (π.pc code 114) 6 (.sib 4 none 0 (.d8 0x4c)))
      [.gpr 4] [] [.reg 6, .rip] :=
    ((movR32M32LowEffect_footprint (π.pc code 114) 6 (.sib 4 none 0 (.d8 0x4c))).toInstrSpec (mov_r32_m32_low_effect_step (π.pc code 114) 6 (.sib 4 none 0 (.d8 0x4c)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (LoadPre.of_addr rfl))
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6.facts (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 115) f6.facts (InstrSpec.runsEffect f6 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_7 (π : Placement) : Ops (OpOn Ram) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 115) (bswapR32Effect (π.pc code 115) 2 6) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[67]
    (.letOp (n := 70) (.exec (π.pc code 115) (fun s => s.RIP = (π.pc code 115)) (bswapR32Effect (π.pc code 115) 2 6) (Reg.operands [.gpr 6] [])) #v[67]
    (.nil))

theorem instr_b10_7 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) bareMachine cm blockCode rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 115)
      [0x0F, 0xCE] (o_b10_7 π)
      rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 116) := by
  have f7 : InstrSpec (π.pc code 115) [0x0F, 0xCE] (fun s => s.RIP = (π.pc code 115)) (bswapR32Effect (π.pc code 115) 2 6)
      [.gpr 6] [] [.reg 6, .rip] :=
    ((bswapR32Effect_footprint (π.pc code 115) 2 6).toInstrSpec (bswap_r32_effect_step (π.pc code 115) 0xce (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7.facts (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 116) f7.facts (InstrSpec.runsEffect f7 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_8 (π : Placement) : Ops (OpOn Ram) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 116) (movR32M32LowEffect (π.pc code 116) 7 (.sib 4 none 0 (.d8 0x50))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 72) (.exec (π.pc code 116) (LoadPre (π.pc code 116) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x50)) s ((π.pc code 116) + BitVec.ofNat 64 4)) 4) (movR32M32LowEffect (π.pc code 116) 7 (.sib 4 none 0 (.d8 0x50))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b10_8 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) bareMachine cm blockCode rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 116)
      [0x8B, 0x7C, 0x24, 0x50] (o_b10_8 π)
      rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 117) := by
  have f8 : InstrSpec (π.pc code 116) [0x8B, 0x7C, 0x24, 0x50] (LoadPre (π.pc code 116) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x50)) s ((π.pc code 116) + BitVec.ofNat 64 4)) 4) (movR32M32LowEffect (π.pc code 116) 7 (.sib 4 none 0 (.d8 0x50)))
      [.gpr 4] [] [.reg 7, .rip] :=
    ((movR32M32LowEffect_footprint (π.pc code 116) 7 (.sib 4 none 0 (.d8 0x50))).toInstrSpec (mov_r32_m32_low_effect_step (π.pc code 116) 7 (.sib 4 none 0 (.d8 0x50)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (LoadPre.of_addr rfl))
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f8.facts (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 117) f8.facts (InstrSpec.runsEffect f8 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_9 (π : Placement) : Ops (OpOn Ram) 73 75 :=
  .letOp (n := 73) (.out (π.pc code 117) (bswapR32Effect (π.pc code 117) 2 7) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[71]
    (.letOp (n := 74) (.exec (π.pc code 117) (fun s => s.RIP = (π.pc code 117)) (bswapR32Effect (π.pc code 117) 2 7) (Reg.operands [.gpr 7] [])) #v[71]
    (.nil))

theorem instr_b10_9 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) bareMachine cm blockCode rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 117)
      [0x0F, 0xCF] (o_b10_9 π)
      rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 118) := by
  have f9 : InstrSpec (π.pc code 117) [0x0F, 0xCF] (fun s => s.RIP = (π.pc code 117)) (bswapR32Effect (π.pc code 117) 2 7)
      [.gpr 7] [] [.reg 7, .rip] :=
    ((bswapR32Effect_footprint (π.pc code 117) 2 7).toInstrSpec (bswap_r32_effect_step (π.pc code 117) 0xcf (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f9.facts (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 118) f9.facts (InstrSpec.runsEffect f9 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_10 (π : Placement) : Ops (OpOn Ram) 75 77 :=
  .letOp (n := 75) (.out (π.pc code 118) (movR32M32Effect (π.pc code 118) 8 (.sib 4 none 0 (.d8 0x54))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[4]
    (.letOp (n := 76) (.exec (π.pc code 118) (LoadPre (π.pc code 118) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x54)) s ((π.pc code 118) + BitVec.ofNat 64 5)) 4) (movR32M32Effect (π.pc code 118) 8 (.sib 4 none 0 (.d8 0x54))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b10_10 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 75) bareMachine cm blockCode rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 118)
      [0x44, 0x8B, 0x44, 0x24, 0x54] (o_b10_10 π)
      rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 119) := by
  have f10 : InstrSpec (π.pc code 118) [0x44, 0x8B, 0x44, 0x24, 0x54] (LoadPre (π.pc code 118) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x54)) s ((π.pc code 118) + BitVec.ofNat 64 5)) 4) (movR32M32Effect (π.pc code 118) 8 (.sib 4 none 0 (.d8 0x54)))
      [.gpr 4] [] [.reg 8, .rip] :=
    ((movR32M32Effect_footprint (π.pc code 118) 8 (.sib 4 none 0 (.d8 0x54))).toInstrSpec (mov_r32_m32_effect_step (π.pc code 118) 0x44 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x54)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (LoadPre.of_addr rfl))
  refine InstrStepOn.ofInside (n := 75) (InstrInsideOn.out (n := 75) f10.facts (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 76) (ρ' := rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 119) f10.facts (InstrSpec.runsEffect f10 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_11 (π : Placement) : Ops (OpOn Ram) 77 79 :=
  .letOp (n := 77) (.out (π.pc code 119) (bswapR32Effect (π.pc code 119) 3 8) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[75]
    (.letOp (n := 78) (.exec (π.pc code 119) (fun s => s.RIP = (π.pc code 119)) (bswapR32Effect (π.pc code 119) 3 8) (Reg.operands [.gpr 8] [])) #v[75]
    (.nil))

theorem instr_b10_11 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 77) bareMachine cm blockCode rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 119)
      [0x41, 0x0F, 0xC8] (o_b10_11 π)
      rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 120) := by
  have f11 : InstrSpec (π.pc code 119) [0x41, 0x0F, 0xC8] (fun s => s.RIP = (π.pc code 119)) (bswapR32Effect (π.pc code 119) 3 8)
      [.gpr 8] [] [.reg 8, .rip] :=
    ((bswapR32Effect_footprint (π.pc code 119) 3 8).toInstrSpec (bswap_r32_rex_effect_step (π.pc code 119) 0x41 (by kernel_decide) 0xc8 (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 77) (InstrInsideOn.out (n := 77) f11.facts (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 78) (ρ' := rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 120) f11.facts (InstrSpec.runsEffect f11 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_12 (π : Placement) : Ops (OpOn Ram) 79 81 :=
  .letOp (n := 79) (.out (π.pc code 120) (movR32M32Effect (π.pc code 120) 9 (.sib 4 none 0 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 80) (.exec (π.pc code 120) (LoadPre (π.pc code 120) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x58)) s ((π.pc code 120) + BitVec.ofNat 64 5)) 4) (movR32M32Effect (π.pc code 120) 9 (.sib 4 none 0 (.d8 0x58))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b10_12 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 79) bareMachine cm blockCode rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 120)
      [0x44, 0x8B, 0x4C, 0x24, 0x58] (o_b10_12 π)
      rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 79), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 121) := by
  have f12 : InstrSpec (π.pc code 120) [0x44, 0x8B, 0x4C, 0x24, 0x58] (LoadPre (π.pc code 120) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x58)) s ((π.pc code 120) + BitVec.ofNat 64 5)) 4) (movR32M32Effect (π.pc code 120) 9 (.sib 4 none 0 (.d8 0x58)))
      [.gpr 4] [] [.reg 9, .rip] :=
    ((movR32M32Effect_footprint (π.pc code 120) 9 (.sib 4 none 0 (.d8 0x58))).toInstrSpec (mov_r32_m32_effect_step (π.pc code 120) 0x44 (by kernel_decide) 1 (.sib 4 none 0 (.d8 0x58)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (LoadPre.of_addr rfl))
  refine InstrStepOn.ofInside (n := 79) (InstrInsideOn.out (n := 79) f12.facts (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 80) (ρ' := rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 79), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 121) f12.facts (InstrSpec.runsEffect f12 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_13 (π : Placement) : Ops (OpOn Ram) 81 83 :=
  .letOp (n := 81) (.out (π.pc code 121) (bswapR32Effect (π.pc code 121) 3 9) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9] []) (.reg (.gpr 9))) #v[79]
    (.letOp (n := 82) (.exec (π.pc code 121) (fun s => s.RIP = (π.pc code 121)) (bswapR32Effect (π.pc code 121) 3 9) (Reg.operands [.gpr 9] [])) #v[79]
    (.nil))

theorem instr_b10_13 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 81) bareMachine cm blockCode rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 79), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 121)
      [0x41, 0x0F, 0xC9] (o_b10_13 π)
      rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 122) := by
  have f13 : InstrSpec (π.pc code 121) [0x41, 0x0F, 0xC9] (fun s => s.RIP = (π.pc code 121)) (bswapR32Effect (π.pc code 121) 3 9)
      [.gpr 9] [] [.reg 9, .rip] :=
    ((bswapR32Effect_footprint (π.pc code 121) 3 9).toInstrSpec (bswap_r32_rex_effect_step (π.pc code 121) 0x41 (by kernel_decide) 0xc9 (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 81) (InstrInsideOn.out (n := 81) f13.facts (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 82) (ρ' := rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 122) f13.facts (InstrSpec.runsEffect f13 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_14 (π : Placement) : Ops (OpOn Ram) 83 85 :=
  .letOp (n := 83) (.out (π.pc code 122) (movR32M32Effect (π.pc code 122) 10 (.sib 4 none 0 (.d8 0x5c))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 4] []) (.reg (.gpr 10))) #v[4]
    (.letOp (n := 84) (.exec (π.pc code 122) (LoadPre (π.pc code 122) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((π.pc code 122) + BitVec.ofNat 64 5)) 4) (movR32M32Effect (π.pc code 122) 10 (.sib 4 none 0 (.d8 0x5c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b10_14 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 83) bareMachine cm blockCode rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 122)
      [0x44, 0x8B, 0x54, 0x24, 0x5C] (o_b10_14 π)
      rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 83), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 123) := by
  have f14 : InstrSpec (π.pc code 122) [0x44, 0x8B, 0x54, 0x24, 0x5C] (LoadPre (π.pc code 122) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((π.pc code 122) + BitVec.ofNat 64 5)) 4) (movR32M32Effect (π.pc code 122) 10 (.sib 4 none 0 (.d8 0x5c)))
      [.gpr 4] [] [.reg 10, .rip] :=
    ((movR32M32Effect_footprint (π.pc code 122) 10 (.sib 4 none 0 (.d8 0x5c))).toInstrSpec (mov_r32_m32_effect_step (π.pc code 122) 0x44 (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x5c)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (LoadPre.of_addr rfl))
  refine InstrStepOn.ofInside (n := 83) (InstrInsideOn.out (n := 83) f14.facts (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 84) (ρ' := rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 83), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 123) f14.facts (InstrSpec.runsEffect f14 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_15 (π : Placement) : Ops (OpOn Ram) 85 87 :=
  .letOp (n := 85) (.out (π.pc code 123) (bswapR32Effect (π.pc code 123) 3 10) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10] []) (.reg (.gpr 10))) #v[83]
    (.letOp (n := 86) (.exec (π.pc code 123) (fun s => s.RIP = (π.pc code 123)) (bswapR32Effect (π.pc code 123) 3 10) (Reg.operands [.gpr 10] [])) #v[83]
    (.nil))

theorem instr_b10_15 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 85) bareMachine cm blockCode rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 83), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 123)
      [0x41, 0x0F, 0xCA] (o_b10_15 π)
      rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 124) := by
  have f15 : InstrSpec (π.pc code 123) [0x41, 0x0F, 0xCA] (fun s => s.RIP = (π.pc code 123)) (bswapR32Effect (π.pc code 123) 3 10)
      [.gpr 10] [] [.reg 10, .rip] :=
    ((bswapR32Effect_footprint (π.pc code 123) 3 10).toInstrSpec (bswap_r32_rex_effect_step (π.pc code 123) 0x41 (by kernel_decide) 0xca (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 85) (InstrInsideOn.out (n := 85) f15.facts (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 86) (ρ' := rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 124) f15.facts (InstrSpec.runsEffect f15 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_16 (π : Placement) : Ops (OpOn Ram) 87 88 :=
  .letOp (n := 87) (.exec (π.pc code 124) (StorePre (π.pc code 124) 2 (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 124) + BitVec.ofNat 64 2)) 4) (movM32R32LowEffect (π.pc code 124) 0 (.base 3 .none)) (Reg.operands [.gpr 0, .gpr 3] [])) #v[59, 3]
    (.nil)

theorem instr_b10_16 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 87) bareMachine cm blockCode rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 124)
      [0x89, 0x03] (o_b10_16 π)
      rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 125) := by
  have f16 : InstrSpec (π.pc code 124) [0x89, 0x03] (StorePre (π.pc code 124) 2 (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 124) + BitVec.ofNat 64 2)) 4) (movM32R32LowEffect (π.pc code 124) 0 (.base 3 .none))
      [.gpr 0, .gpr 3] [] [.rip] :=
    ((movM32R32LowEffect_footprint (π.pc code 124) 0 (.base 3 .none)).toInstrSpec (mov_m32_r32_low_effect_step (π.pc code 124) 0 (.base 3 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (StorePre.of_addr rfl))
  exact InstrStepOn.ofInside (n := 87) (InstrInsideOn.exec (n := 87) (ρ' := rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 125) f16.facts (InstrSpec.runsEffect f16 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b10_17 (π : Placement) : Ops (OpOn Ram) 88 89 :=
  .letOp (n := 88) (.exec (π.pc code 125) (StorePre (π.pc code 125) 3 (fun s => AddrMode.addr (.base 3 (.d8 0x4)) s ((π.pc code 125) + BitVec.ofNat 64 3)) 4) (movM32R32LowEffect (π.pc code 125) 1 (.base 3 (.d8 0x4))) (Reg.operands [.gpr 1, .gpr 3] [])) #v[61, 3]
    (.nil)

theorem instr_b10_17 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 88) bareMachine cm blockCode rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 125)
      [0x89, 0x4B, 0x04] (o_b10_17 π)
      rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 126) := by
  have f17 : InstrSpec (π.pc code 125) [0x89, 0x4B, 0x04] (StorePre (π.pc code 125) 3 (fun s => AddrMode.addr (.base 3 (.d8 0x4)) s ((π.pc code 125) + BitVec.ofNat 64 3)) 4) (movM32R32LowEffect (π.pc code 125) 1 (.base 3 (.d8 0x4)))
      [.gpr 1, .gpr 3] [] [.rip] :=
    ((movM32R32LowEffect_footprint (π.pc code 125) 1 (.base 3 (.d8 0x4))).toInstrSpec (mov_m32_r32_low_effect_step (π.pc code 125) 1 (.base 3 (.d8 0x4)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (StorePre.of_addr rfl))
  exact InstrStepOn.ofInside (n := 88) (InstrInsideOn.exec (n := 88) (ρ' := rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 126) f17.facts (InstrSpec.runsEffect f17 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b10_18 (π : Placement) : Ops (OpOn Ram) 89 90 :=
  .letOp (n := 89) (.exec (π.pc code 126) (StorePre (π.pc code 126) 3 (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 126) + BitVec.ofNat 64 3)) 4) (movM32R32LowEffect (π.pc code 126) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[65, 3]
    (.nil)

theorem instr_b10_18 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 89) bareMachine cm blockCode rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 126)
      [0x89, 0x53, 0x08] (o_b10_18 π)
      rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 127) := by
  have f18 : InstrSpec (π.pc code 126) [0x89, 0x53, 0x08] (StorePre (π.pc code 126) 3 (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 126) + BitVec.ofNat 64 3)) 4) (movM32R32LowEffect (π.pc code 126) 2 (.base 3 (.d8 0x8)))
      [.gpr 2, .gpr 3] [] [.rip] :=
    ((movM32R32LowEffect_footprint (π.pc code 126) 2 (.base 3 (.d8 0x8))).toInstrSpec (mov_m32_r32_low_effect_step (π.pc code 126) 2 (.base 3 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (StorePre.of_addr rfl))
  exact InstrStepOn.ofInside (n := 89) (InstrInsideOn.exec (n := 89) (ρ' := rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 127) f18.facts (InstrSpec.runsEffect f18 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b10_19 (π : Placement) : Ops (OpOn Ram) 90 91 :=
  .letOp (n := 90) (.exec (π.pc code 127) (StorePre (π.pc code 127) 3 (fun s => AddrMode.addr (.base 3 (.d8 0xc)) s ((π.pc code 127) + BitVec.ofNat 64 3)) 4) (movM32R32LowEffect (π.pc code 127) 6 (.base 3 (.d8 0xc))) (Reg.operands [.gpr 6, .gpr 3] [])) #v[69, 3]
    (.nil)

theorem instr_b10_19 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 90) bareMachine cm blockCode rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 127)
      [0x89, 0x73, 0x0C] (o_b10_19 π)
      rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 128) := by
  have f19 : InstrSpec (π.pc code 127) [0x89, 0x73, 0x0C] (StorePre (π.pc code 127) 3 (fun s => AddrMode.addr (.base 3 (.d8 0xc)) s ((π.pc code 127) + BitVec.ofNat 64 3)) 4) (movM32R32LowEffect (π.pc code 127) 6 (.base 3 (.d8 0xc)))
      [.gpr 6, .gpr 3] [] [.rip] :=
    ((movM32R32LowEffect_footprint (π.pc code 127) 6 (.base 3 (.d8 0xc))).toInstrSpec (mov_m32_r32_low_effect_step (π.pc code 127) 6 (.base 3 (.d8 0xc)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (StorePre.of_addr rfl))
  exact InstrStepOn.ofInside (n := 90) (InstrInsideOn.exec (n := 90) (ρ' := rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 128) f19.facts (InstrSpec.runsEffect f19 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b10_20 (π : Placement) : Ops (OpOn Ram) 91 92 :=
  .letOp (n := 91) (.exec (π.pc code 128) (StorePre (π.pc code 128) 3 (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s ((π.pc code 128) + BitVec.ofNat 64 3)) 4) (movM32R32LowEffect (π.pc code 128) 7 (.base 3 (.d8 0x10))) (Reg.operands [.gpr 7, .gpr 3] [])) #v[73, 3]
    (.nil)

theorem instr_b10_20 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 91) bareMachine cm blockCode rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 128)
      [0x89, 0x7B, 0x10] (o_b10_20 π)
      rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 129) := by
  have f20 : InstrSpec (π.pc code 128) [0x89, 0x7B, 0x10] (StorePre (π.pc code 128) 3 (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s ((π.pc code 128) + BitVec.ofNat 64 3)) 4) (movM32R32LowEffect (π.pc code 128) 7 (.base 3 (.d8 0x10)))
      [.gpr 7, .gpr 3] [] [.rip] :=
    ((movM32R32LowEffect_footprint (π.pc code 128) 7 (.base 3 (.d8 0x10))).toInstrSpec (mov_m32_r32_low_effect_step (π.pc code 128) 7 (.base 3 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (StorePre.of_addr rfl))
  exact InstrStepOn.ofInside (n := 91) (InstrInsideOn.exec (n := 91) (ρ' := rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 129) f20.facts (InstrSpec.runsEffect f20 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b10_21 (π : Placement) : Ops (OpOn Ram) 92 93 :=
  .letOp (n := 92) (.exec (π.pc code 129) (StorePre (π.pc code 129) 4 (fun s => AddrMode.addr (.base 3 (.d8 0x14)) s ((π.pc code 129) + BitVec.ofNat 64 4)) 4) (movM32R32Effect (π.pc code 129) 8 (.base 3 (.d8 0x14))) (Reg.operands [.gpr 8, .gpr 3] [])) #v[77, 3]
    (.nil)

theorem instr_b10_21 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 92) bareMachine cm blockCode rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 129)
      [0x44, 0x89, 0x43, 0x14] (o_b10_21 π)
      rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 130) := by
  have f21 : InstrSpec (π.pc code 129) [0x44, 0x89, 0x43, 0x14] (StorePre (π.pc code 129) 4 (fun s => AddrMode.addr (.base 3 (.d8 0x14)) s ((π.pc code 129) + BitVec.ofNat 64 4)) 4) (movM32R32Effect (π.pc code 129) 8 (.base 3 (.d8 0x14)))
      [.gpr 8, .gpr 3] [] [.rip] :=
    ((movM32R32Effect_footprint (π.pc code 129) 8 (.base 3 (.d8 0x14))).toInstrSpec (mov_m32_r32_effect_step (π.pc code 129) 0x44 (by kernel_decide) 0 (.base 3 (.d8 0x14)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (StorePre.of_addr rfl))
  exact InstrStepOn.ofInside (n := 92) (InstrInsideOn.exec (n := 92) (ρ' := rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 130) f21.facts (InstrSpec.runsEffect f21 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b10_22 (π : Placement) : Ops (OpOn Ram) 93 94 :=
  .letOp (n := 93) (.exec (π.pc code 130) (StorePre (π.pc code 130) 4 (fun s => AddrMode.addr (.base 3 (.d8 0x18)) s ((π.pc code 130) + BitVec.ofNat 64 4)) 4) (movM32R32Effect (π.pc code 130) 9 (.base 3 (.d8 0x18))) (Reg.operands [.gpr 9, .gpr 3] [])) #v[81, 3]
    (.nil)

theorem instr_b10_22 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 93) bareMachine cm blockCode rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 130)
      [0x44, 0x89, 0x4B, 0x18] (o_b10_22 π)
      rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 131) := by
  have f22 : InstrSpec (π.pc code 130) [0x44, 0x89, 0x4B, 0x18] (StorePre (π.pc code 130) 4 (fun s => AddrMode.addr (.base 3 (.d8 0x18)) s ((π.pc code 130) + BitVec.ofNat 64 4)) 4) (movM32R32Effect (π.pc code 130) 9 (.base 3 (.d8 0x18)))
      [.gpr 9, .gpr 3] [] [.rip] :=
    ((movM32R32Effect_footprint (π.pc code 130) 9 (.base 3 (.d8 0x18))).toInstrSpec (mov_m32_r32_effect_step (π.pc code 130) 0x44 (by kernel_decide) 1 (.base 3 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (StorePre.of_addr rfl))
  exact InstrStepOn.ofInside (n := 93) (InstrInsideOn.exec (n := 93) (ρ' := rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 131) f22.facts (InstrSpec.runsEffect f22 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b10_23 (π : Placement) : Ops (OpOn Ram) 94 95 :=
  .letOp (n := 94) (.exec (π.pc code 131) (StorePre (π.pc code 131) 4 (fun s => AddrMode.addr (.base 3 (.d8 0x1c)) s ((π.pc code 131) + BitVec.ofNat 64 4)) 4) (movM32R32Effect (π.pc code 131) 10 (.base 3 (.d8 0x1c))) (Reg.operands [.gpr 10, .gpr 3] [])) #v[85, 3]
    (.nil)

theorem instr_b10_23 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 94) bareMachine cm blockCode rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 131)
      [0x44, 0x89, 0x53, 0x1C] (o_b10_23 π)
      rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 132) := by
  have f23 : InstrSpec (π.pc code 131) [0x44, 0x89, 0x53, 0x1C] (StorePre (π.pc code 131) 4 (fun s => AddrMode.addr (.base 3 (.d8 0x1c)) s ((π.pc code 131) + BitVec.ofNat 64 4)) 4) (movM32R32Effect (π.pc code 131) 10 (.base 3 (.d8 0x1c)))
      [.gpr 10, .gpr 3] [] [.rip] :=
    ((movM32R32Effect_footprint (π.pc code 131) 10 (.base 3 (.d8 0x1c))).toInstrSpec (mov_m32_r32_effect_step (π.pc code 131) 0x44 (by kernel_decide) 2 (.base 3 (.d8 0x1c)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (StorePre.of_addr rfl))
  exact InstrStepOn.ofInside (n := 94) (InstrInsideOn.exec (n := 94) (ρ' := rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 132) f23.facts (InstrSpec.runsEffect f23 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b10_24 (π : Placement) : Ops (OpOn Ram) 95 97 :=
  .letOp (n := 95) (.out (π.pc code 132) (addR64Imm32Effect (π.pc code 132) 4 0x110) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 96) (.exec (π.pc code 132) (fun s => s.RIP = (π.pc code 132)) (addR64Imm32Effect (π.pc code 132) 4 0x110) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b10_24 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 95) bareMachine cm blockCode rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 132)
      [0x48, 0x81, 0xC4, 0x10, 0x01, 0x00, 0x00] (o_b10_24 π)
      rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 95), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 133) := by
  have f24 : InstrSpec (π.pc code 132) [0x48, 0x81, 0xC4, 0x10, 0x01, 0x00, 0x00] (fun s => s.RIP = (π.pc code 132)) (addR64Imm32Effect (π.pc code 132) 4 0x110)
      [.gpr 4] [] [.reg 4, .flags, .rip] :=
    ((addR64Imm32Effect_footprint (π.pc code 132) 4 0x110).toInstrSpec (add_r64_imm32_effect_step (π.pc code 132) 0x48 0xc4 0x110 (by kernel_decide) (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 95) (InstrInsideOn.out (n := 95) f24.facts (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 96) (ρ' := rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 95), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 133) f24.facts (InstrSpec.runsEffect f24 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_25 (π : Placement) : Ops (OpOn Ram) 97 100 :=
  .letOp (n := 97) (.out (π.pc code 133) (popR64Effect (π.pc code 133) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[95]
    (.letOp (n := 98) (.out (π.pc code 133) (popR64Effect (π.pc code 133) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[95]
    (.letOp (n := 99) (.exec (π.pc code 133) (PopPre (π.pc code 133)) (popR64Effect (π.pc code 133) 1 3) (Reg.operands [.gpr 4] [])) #v[95]
    (.nil)))

theorem instr_b10_25 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 97) bareMachine cm blockCode rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 95), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 133)
      [0x5B] (o_b10_25 π)
      rmap%[(0, 59), (1, 61), (2, 65), (3, 97), (4, 98), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 134) := by
  have f25 : InstrSpec (π.pc code 133) [0x5B] (PopPre (π.pc code 133)) (popR64Effect (π.pc code 133) 1 3)
      [.gpr 4] [] [.reg 3, .reg 4, .rip] :=
    ((popR64Effect_footprint (π.pc code 133) 1 3).toInstrSpec (pop_r64_effect_step (π.pc code 133) 0x5b (by kernel_decide) (by kernel_decide)) (LoadPre.of_stateOf (by lift_reads)))
  refine InstrStepOn.ofInside (n := 97) (InstrInsideOn.out (n := 97) f25.facts (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 98) f25.facts (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 99) (ρ' := rmap%[(0, 59), (1, 61), (2, 65), (3, 97), (4, 98), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 134) f25.facts (InstrSpec.runsEffect f25 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_26 (π : Placement) : Ops (OpOn Ram) 100 103 :=
  .letOp (n := 100) (.out (π.pc code 134) (popR64Effect (π.pc code 134) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[98]
    (.letOp (n := 101) (.out (π.pc code 134) (popR64Effect (π.pc code 134) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[98]
    (.letOp (n := 102) (.exec (π.pc code 134) (PopPre (π.pc code 134)) (popR64Effect (π.pc code 134) 2 12) (Reg.operands [.gpr 4] [])) #v[98]
    (.nil)))

theorem instr_b10_26 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 100) bareMachine cm blockCode rmap%[(0, 59), (1, 61), (2, 65), (3, 97), (4, 98), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 134)
      [0x41, 0x5C] (o_b10_26 π)
      rmap%[(0, 59), (1, 61), (2, 65), (3, 97), (4, 101), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (12, 100), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 135) := by
  have f26 : InstrSpec (π.pc code 134) [0x41, 0x5C] (PopPre (π.pc code 134)) (popR64Effect (π.pc code 134) 2 12)
      [.gpr 4] [] [.reg 12, .reg 4, .rip] :=
    ((popR64Effect_footprint (π.pc code 134) 2 12).toInstrSpec (pop_r64_rex_effect_step (π.pc code 134) 0x41 0x5c (by kernel_decide) (by kernel_decide) (by kernel_decide)) (LoadPre.of_stateOf (by lift_reads)))
  refine InstrStepOn.ofInside (n := 100) (InstrInsideOn.out (n := 100) f26.facts (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 101) f26.facts (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 102) (ρ' := rmap%[(0, 59), (1, 61), (2, 65), (3, 97), (4, 101), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (12, 100), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 135) f26.facts (InstrSpec.runsEffect f26 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_27 (π : Placement) : Ops (OpOn Ram) 103 106 :=
  .letOp (n := 103) (.out (π.pc code 135) (popR64Effect (π.pc code 135) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[101]
    (.letOp (n := 104) (.out (π.pc code 135) (popR64Effect (π.pc code 135) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[101]
    (.letOp (n := 105) (.exec (π.pc code 135) (PopPre (π.pc code 135)) (popR64Effect (π.pc code 135) 2 13) (Reg.operands [.gpr 4] [])) #v[101]
    (.nil)))

theorem instr_b10_27 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 103) bareMachine cm blockCode rmap%[(0, 59), (1, 61), (2, 65), (3, 97), (4, 101), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (12, 100), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 135)
      [0x41, 0x5D] (o_b10_27 π)
      rmap%[(0, 59), (1, 61), (2, 65), (3, 97), (4, 104), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (12, 100), (13, 103), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 136) := by
  have f27 : InstrSpec (π.pc code 135) [0x41, 0x5D] (PopPre (π.pc code 135)) (popR64Effect (π.pc code 135) 2 13)
      [.gpr 4] [] [.reg 13, .reg 4, .rip] :=
    ((popR64Effect_footprint (π.pc code 135) 2 13).toInstrSpec (pop_r64_rex_effect_step (π.pc code 135) 0x41 0x5d (by kernel_decide) (by kernel_decide) (by kernel_decide)) (LoadPre.of_stateOf (by lift_reads)))
  refine InstrStepOn.ofInside (n := 103) (InstrInsideOn.out (n := 103) f27.facts (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 104) f27.facts (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 105) (ρ' := rmap%[(0, 59), (1, 61), (2, 65), (3, 97), (4, 104), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (12, 100), (13, 103), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 136) f27.facts (InstrSpec.runsEffect f27 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_28 (π : Placement) : Ops (OpOn Ram) 106 109 :=
  .letOp (n := 106) (.out (π.pc code 136) (popR64Effect (π.pc code 136) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[104]
    (.letOp (n := 107) (.out (π.pc code 136) (popR64Effect (π.pc code 136) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[104]
    (.letOp (n := 108) (.exec (π.pc code 136) (PopPre (π.pc code 136)) (popR64Effect (π.pc code 136) 2 14) (Reg.operands [.gpr 4] [])) #v[104]
    (.nil)))

theorem instr_b10_28 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 106) bareMachine cm blockCode rmap%[(0, 59), (1, 61), (2, 65), (3, 97), (4, 104), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (12, 100), (13, 103), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 136)
      [0x41, 0x5E] (o_b10_28 π)
      rmap%[(0, 59), (1, 61), (2, 65), (3, 97), (4, 107), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (12, 100), (13, 103), (14, 106), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 137) := by
  have f28 : InstrSpec (π.pc code 136) [0x41, 0x5E] (PopPre (π.pc code 136)) (popR64Effect (π.pc code 136) 2 14)
      [.gpr 4] [] [.reg 14, .reg 4, .rip] :=
    ((popR64Effect_footprint (π.pc code 136) 2 14).toInstrSpec (pop_r64_rex_effect_step (π.pc code 136) 0x41 0x5e (by kernel_decide) (by kernel_decide) (by kernel_decide)) (LoadPre.of_stateOf (by lift_reads)))
  refine InstrStepOn.ofInside (n := 106) (InstrInsideOn.out (n := 106) f28.facts (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 107) f28.facts (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 108) (ρ' := rmap%[(0, 59), (1, 61), (2, 65), (3, 97), (4, 107), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (12, 100), (13, 103), (14, 106), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 137) f28.facts (InstrSpec.runsEffect f28 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_29 (π : Placement) : Ops (OpOn Ram) 109 112 :=
  .letOp (n := 109) (.out (π.pc code 137) (popR64Effect (π.pc code 137) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[107]
    (.letOp (n := 110) (.out (π.pc code 137) (popR64Effect (π.pc code 137) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[107]
    (.letOp (n := 111) (.exec (π.pc code 137) (PopPre (π.pc code 137)) (popR64Effect (π.pc code 137) 2 15) (Reg.operands [.gpr 4] [])) #v[107]
    (.nil)))

theorem instr_b10_29 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 109) bareMachine cm blockCode rmap%[(0, 59), (1, 61), (2, 65), (3, 97), (4, 107), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (12, 100), (13, 103), (14, 106), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 137)
      [0x41, 0x5F] (o_b10_29 π)
      rmap%[(0, 59), (1, 61), (2, 65), (3, 97), (4, 110), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (12, 100), (13, 103), (14, 106), (15, 109), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 138) := by
  have f29 : InstrSpec (π.pc code 137) [0x41, 0x5F] (PopPre (π.pc code 137)) (popR64Effect (π.pc code 137) 2 15)
      [.gpr 4] [] [.reg 15, .reg 4, .rip] :=
    ((popR64Effect_footprint (π.pc code 137) 2 15).toInstrSpec (pop_r64_rex_effect_step (π.pc code 137) 0x41 0x5f (by kernel_decide) (by kernel_decide) (by kernel_decide)) (LoadPre.of_stateOf (by lift_reads)))
  refine InstrStepOn.ofInside (n := 109) (InstrInsideOn.out (n := 109) f29.facts (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 110) f29.facts (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 111) (ρ' := rmap%[(0, 59), (1, 61), (2, 65), (3, 97), (4, 110), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (12, 100), (13, 103), (14, 106), (15, 109), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 138) f29.facts (InstrSpec.runsEffect f29 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b10 (π : Placement) : Body Ram 112 :=
  .letOp (n := 112) (.out (π.pc code 138) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[110]
    (.letOp (n := 113) (.out (π.pc code 138) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[110]
    (.letOp (n := 114) (.exec (π.pc code 138) (RetPre (π.pc code 138)) (retEffect) (Reg.operands [.gpr 4] [])) #v[110]
    (.terminate (.ret (RegMap.args [(0, 59), (1, 61), (2, 65), (3, 97), (4, 113), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (12, 100), (13, 103), (14, 106), (15, 109), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 115) (some ⟨112, by decide⟩)))))

theorem last_b10 [Bindings] (π : Placement) (ctx : FnCtx) (cm blockCode : CodeMap) :
    InstrLast (n := 112) bareMachine cm blockCode (ReachedV bareMachine cm code π ctx (ir π)) rmap%[(0, 59), (1, 61), (2, 65), (3, 97), (4, 110), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (12, 100), (13, 103), (14, 106), (15, 109), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 138)
      [0xC3] (t_b10 π) := by
  have f30 : InstrSpec (π.pc code 138) [0xC3] (RetPre (π.pc code 138)) (retEffect)
      [.gpr 4] [] [.reg 4, .rip] :=
    ((retEffect_footprint (π.pc code 138)).toInstrSpec (ret_effect_step (π.pc code 138)) (RetPre.of_stateOf (by lift_reads)))
  refine InstrLast.ofInside (n := 112) (InstrLastInside.out (n := 112) f30.facts (.target) trivial (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrLastInside.out (n := 113) f30.facts (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact VM.InstrLastInside.ret (n := 114) (ρ' := rmap%[(0, 59), (1, 61), (2, 65), (3, 97), (4, 113), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (12, 100), (13, 103), (14, 106), (15, 109), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) f30.facts (InstrSpec.runsEffect f30 _) (by kernel_decide) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def instrs_b0_1 (π : Placement) : InstrsOn Ram Target Target.sig 90 :=
  .last rmap%[(0, 82), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (16, 87), (19, 88), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 20) [0x77, 0x1B] 1 (t_b0 π)

theorem instrs_b0_1_lockstep [Bindings] (π : Placement) (ctx : FnCtx) (hbelow : π.Below code) (cm blockCode : CodeMap) :
    VM.BlockLockstep bareMachine cm (ReachedV bareMachine cm code π ctx (ir π)) blockCode (instrs_b0_1 π) :=
  .last (last_b0 π ctx hbelow cm blockCode) (List.cons_ne_nil _ _)

theorem instrs_b0_1_counts (π : Placement) : (instrs_b0_1 π).counts = counts_b0_1 := rfl

theorem instrs_b0_1_block (π : Placement) : (instrs_b0_1 π).block = b0_1 π := rfl

theorem instrs_b0_1_pcs (π : Placement) : (instrs_b0_1 π).addresses =
    (List.range counts_b0_1.length).map fun i => π.pc code (20 + i) :=
  rfl

noncomputable def instrs_b0 (π : Placement) : InstrsOn Ram Target Target.sig Reg.count :=
  .cons (entryMap (live 0)) (π.pc code 0) [0x41, 0x57] (o_b0_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1) [0x41, 0x56] (o_b0_1 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 2) [0x41, 0x55] (o_b0_2 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 3) [0x41, 0x54] (o_b0_3 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 4) [0x53] (o_b0_4 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 5) [0x48, 0x81, 0xEC, 0x10, 0x01, 0x00, 0x00] (o_b0_5 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 65), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 6) [0x48, 0x89, 0xD3] (o_b0_6 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 7) [0x49, 0x89, 0xF6] (o_b0_7 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 8) [0x48, 0x89, 0xFE] (o_b0_8 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 9) [0x48, 0xB8, 0xAB, 0xD9, 0x83, 0x1F, 0x19, 0xCD, 0xE0, 0x5B] (o_b0_9 π)
    (.cons rmap%[(0, 73), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 10) [0x48, 0x89, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00] (o_b0_10 π)
    (.cons rmap%[(0, 73), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 11) [0x48, 0xB8, 0x7F, 0x52, 0x0E, 0x51, 0x8C, 0x68, 0x05, 0x9B] (o_b0_11 π)
    (.cons rmap%[(0, 76), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 12) [0x48, 0x89, 0x84, 0x24, 0xF8, 0x00, 0x00, 0x00] (o_b0_12 π)
    (.cons rmap%[(0, 76), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 13) [0x48, 0xB8, 0x72, 0xF3, 0x6E, 0x3C, 0x3A, 0xF5, 0x4F, 0xA5] (o_b0_13 π)
    (.cons rmap%[(0, 79), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 14) [0x48, 0x89, 0x84, 0x24, 0xF0, 0x00, 0x00, 0x00] (o_b0_14 π)
    (.cons rmap%[(0, 79), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 15) [0x48, 0xB8, 0x67, 0xE6, 0x09, 0x6A, 0x85, 0xAE, 0x67, 0xBB] (o_b0_15 π)
    (.cons rmap%[(0, 82), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 16) [0x48, 0x89, 0x84, 0x24, 0xE8, 0x00, 0x00, 0x00] (o_b0_16 π)
    (.cons rmap%[(0, 82), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 17) [0x48, 0xC7, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (o_b0_17 π)
    (.cons rmap%[(0, 82), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 18) [0xC6, 0x84, 0x24, 0xE7, 0x00, 0x00, 0x00, 0x00] (o_b0_18 π)
    (.cons rmap%[(0, 82), (1, 1), (2, 2), (3, 67), (4, 65), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 19) [0x49, 0x83, 0xFE, 0x3F] (o_b0_19 π)
    (instrs_b0_1 π))))))))))))))))))))

theorem instrs_b0_lockstep [Bindings] (π : Placement) (ctx : FnCtx) (hbelow : π.Below code) (cm blockCode : CodeMap) :
    VM.BlockLockstep bareMachine cm (ReachedV bareMachine cm code π ctx (ir π)) blockCode (instrs_b0 π) :=
  .cons (instr_b0_0 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_1 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_2 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_3 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_4 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_5 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_6 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_7 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_8 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_9 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_10 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_11 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_12 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_13 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_14 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_15 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_16 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_17 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_18 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_19 π cm blockCode) (List.cons_ne_nil _ _)
    (instrs_b0_1_lockstep π ctx hbelow cm blockCode))))))))))))))))))))

theorem instrs_b0_counts (π : Placement) : (instrs_b0 π).counts = counts_b0 := by
  rw [show (instrs_b0 π).counts = [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 1, 2, 1, 2, 1, 1, 1, 3] ++ (instrs_b0_1 π).counts from rfl, instrs_b0_1_counts]
  rfl

theorem instrs_b0_block (π : Placement) : (instrs_b0 π).block = b0 π := by
  rw [show (instrs_b0 π).block = (o_b0_0 π).append ((o_b0_1 π).append ((o_b0_2 π).append ((o_b0_3 π).append ((o_b0_4 π).append ((o_b0_5 π).append ((o_b0_6 π).append ((o_b0_7 π).append ((o_b0_8 π).append ((o_b0_9 π).append ((o_b0_10 π).append ((o_b0_11 π).append ((o_b0_12 π).append ((o_b0_13 π).append ((o_b0_14 π).append ((o_b0_15 π).append ((o_b0_16 π).append ((o_b0_17 π).append ((o_b0_18 π).append ((o_b0_19 π).append ((instrs_b0_1 π).block)))))))))))))))))))) from rfl, instrs_b0_1_block]
  rfl

theorem instrs_b0_pcs (π : Placement) : (instrs_b0 π).addresses =
    (List.range counts_b0.length).map fun i => π.pc code (0 + i) :=
  Placement.pcs_cons (n := 20) (instrs_b0_1_pcs π) rfl rfl rfl

theorem code_b0 (π : Placement) (cm : CodeMap) (hplaced : code.Placed π cm) :
    ∀ x ∈ codeRange (π.blockAddr code 0) (instrs_b0 π).code, x ∈ cm :=
  hplaced.block_bytes_rel32 (by kernel_decide) (by kernel_rfl)

theorem block_b0 [Bindings] (π : Placement) (ctx : FnCtx) (hbelow : π.Below code) (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.BlockInstrs bareMachine cm code π ctx (ir π) 0 (b0 π) (instrs_b0 π) :=
  ⟨instrs_b0_block π, instrs_b0_counts π, (by kernel_rfl),
    Placement.pcs_counts (instrs_b0_counts π) (instrs_b0_pcs π),
  instrs_b0_lockstep π ctx hbelow cm _, code_b0 π cm hplaced⟩

noncomputable def instrs_b1 (π : Placement) : InstrsOn Ram Target Target.sig Reg.count :=
  .cons (entryMap (live 1)) (π.pc code 21) [0x48, 0x8D, 0xBC, 0x24, 0xA8, 0x00, 0x00, 0x00] (o_b1_0 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 22) [0x4C, 0x89, 0xF2] (o_b1_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 23) (0xFF :: 0x15 :: immBytes 32 (π.rel32 code 0)) 1 (t_b1 π)))

theorem instrs_b1_lockstep [Bindings] (π : Placement) (ctx : FnCtx) (hsigs : env.Sigs ctx) (cm blockCode : CodeMap) :
    VM.BlockLockstep bareMachine cm (ReachedV bareMachine cm code π ctx (ir π)) blockCode (instrs_b1 π) :=
  .cons (instr_b1_0 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_1 π cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b1 π ctx hsigs cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b1 (π : Placement) (cm : CodeMap) (hplaced : code.Placed π cm) :
    ∀ x ∈ codeRange (π.blockAddr code 1) (instrs_b1 π).code, x ∈ cm :=
  hplaced.block_bytes_rel32 (by kernel_decide) (by kernel_rfl)

theorem block_b1 [Bindings] (π : Placement) (ctx : FnCtx) (hsigs : env.Sigs ctx) (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.BlockInstrs bareMachine cm code π ctx (ir π) 1 (b1 π) (instrs_b1 π) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b1_lockstep π ctx hsigs cm _, code_b1 π cm hplaced⟩

noncomputable def instrs_b2 (π : Placement) : InstrsOn Ram Target Target.sig Reg.count :=
  .cons (entryMap (live 2)) (π.pc code 24) [0x44, 0x88, 0xB4, 0x24, 0xE7, 0x00, 0x00, 0x00] (o_b2_0 π)
    (.last rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 25) [0xEB, 0x4C] 1 (t_b2 π))

theorem instrs_b2_lockstep [Bindings] (π : Placement) (ctx : FnCtx) (hbelow : π.Below code) (cm blockCode : CodeMap) :
    VM.BlockLockstep bareMachine cm (ReachedV bareMachine cm code π ctx (ir π)) blockCode (instrs_b2 π) :=
  .cons (instr_b2_0 π cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b2 π ctx hbelow cm blockCode) (List.cons_ne_nil _ _))

theorem code_b2 (π : Placement) (cm : CodeMap) (hplaced : code.Placed π cm) :
    ∀ x ∈ codeRange (π.blockAddr code 2) (instrs_b2 π).code, x ∈ cm :=
  hplaced.block_bytes_rel32 (by kernel_decide) (by kernel_rfl)

theorem block_b2 [Bindings] (π : Placement) (ctx : FnCtx) (hbelow : π.Below code) (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.BlockInstrs bareMachine cm code π ctx (ir π) 2 (b2 π) (instrs_b2 π) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b2_lockstep π ctx hbelow cm _, code_b2 π cm hplaced⟩

noncomputable def instrs_b3 (π : Placement) : InstrsOn Ram Target Target.sig Reg.count :=
  .cons (entryMap (live 3)) (π.pc code 26) [0x48, 0x8D, 0xBC, 0x24, 0xE8, 0x00, 0x00, 0x00] (o_b3_0 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 27) [0x4C, 0x89, 0xF2] (o_b3_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 28) [0x48, 0xC1, 0xEA, 0x06] (o_b3_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 29) [0x49, 0xBF, 0xC0, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x7F] (o_b3_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 30) [0x4D, 0x21, 0xF7] (o_b3_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 31) [0x41, 0x83, 0xE6, 0x3F] (o_b3_5 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 65), (15, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 32) [0x49, 0x01, 0xF7] (o_b3_6 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 65), (15, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 33) [0x48, 0x89, 0x94, 0x24, 0x08, 0x01, 0x00, 0x00] (o_b3_7 π)
    (.last rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 65), (15, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 34) (0xE8 :: immBytes 32 (π.rel32 code 1)) 1 (t_b3 π)))))))))

theorem instrs_b3_lockstep [Bindings] (π : Placement) (ctx : FnCtx) (hsigs : env.Sigs ctx) (hcallees : env.CalleesBelow π) (cm blockCode : CodeMap) (hplaced : code.Placed π cm) :
    VM.BlockLockstep bareMachine cm (ReachedV bareMachine cm code π ctx (ir π)) blockCode (instrs_b3 π) :=
  .cons (instr_b3_0 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_1 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_2 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_3 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_4 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_5 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_6 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_7 π cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b3 π ctx hsigs hcallees cm blockCode hplaced) (List.cons_ne_nil _ _)))))))))

theorem code_b3 (π : Placement) (cm : CodeMap) (hplaced : code.Placed π cm) :
    ∀ x ∈ codeRange (π.blockAddr code 3) (instrs_b3 π).code, x ∈ cm :=
  hplaced.block_bytes_rel32 (by kernel_decide) (by kernel_rfl)

theorem block_b3 [Bindings] (π : Placement) (ctx : FnCtx) (hsigs : env.Sigs ctx) (hcallees : env.CalleesBelow π) (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.BlockInstrs bareMachine cm code π ctx (ir π) 3 (b3 π) (instrs_b3 π) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b3_lockstep π ctx hsigs hcallees cm _ hplaced, code_b3 π cm hplaced⟩

noncomputable def instrs_b4 (π : Placement) : InstrsOn Ram Target Target.sig Reg.count :=
  .cons (entryMap (live 4)) (π.pc code 35) [0x44, 0x88, 0xB4, 0x24, 0xE7, 0x00, 0x00, 0x00] (o_b4_0 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 36) [0x48, 0x8D, 0xBC, 0x24, 0xA8, 0x00, 0x00, 0x00] (o_b4_1 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (7, 56), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 37) [0x4C, 0x89, 0xFE] (o_b4_2 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 58), (7, 56), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 38) [0x4C, 0x89, 0xF2] (o_b4_3 π)
    (.last rmap%[(0, 0), (1, 1), (2, 60), (3, 3), (4, 4), (5, 5), (6, 58), (7, 56), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 39) (0xFF :: 0x15 :: immBytes 32 (π.rel32 code 2)) 1 (t_b4 π)))))

theorem instrs_b4_lockstep [Bindings] (π : Placement) (ctx : FnCtx) (hsigs : env.Sigs ctx) (cm blockCode : CodeMap) :
    VM.BlockLockstep bareMachine cm (ReachedV bareMachine cm code π ctx (ir π)) blockCode (instrs_b4 π) :=
  .cons (instr_b4_0 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_1 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_2 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_3 π cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b4 π ctx hsigs cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b4 (π : Placement) (cm : CodeMap) (hplaced : code.Placed π cm) :
    ∀ x ∈ codeRange (π.blockAddr code 4) (instrs_b4 π).code, x ∈ cm :=
  hplaced.block_bytes_rel32 (by kernel_decide) (by kernel_rfl)

theorem block_b4 [Bindings] (π : Placement) (ctx : FnCtx) (hsigs : env.Sigs ctx) (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.BlockInstrs bareMachine cm code π ctx (ir π) 4 (b4 π) (instrs_b4 π) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b4_lockstep π ctx hsigs cm _, code_b4 π cm hplaced⟩

noncomputable def instrs_b5 (π : Placement) : InstrsOn Ram Target Target.sig Reg.count :=
  .cons (entryMap (live 5)) (π.pc code 40) [0x48, 0x89, 0xE7] (o_b5_0 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 41) [0x48, 0x8D, 0xB4, 0x24, 0xA8, 0x00, 0x00, 0x00] (o_b5_1 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 42) [0xB9, 0x0D, 0x00, 0x00, 0x00] (o_b5_2 π)
    (.cons rmap%[(0, 0), (1, 59), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 43) [0xF3, 0x48, 0xA5] (o_b5_3 π)
    (.cons rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 44) [0x4C, 0x8D, 0x74, 0x24, 0x40] (o_b5_4 π)
    (.cons rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (14, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 45) [0x44, 0x0F, 0xB6, 0x64, 0x24, 0x3F] (o_b5_5 π)
    (.cons rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 65), (14, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 46) [0x4C, 0x8B, 0x6C, 0x24, 0x60] (o_b5_6 π)
    (.cons rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 47) [0x4D, 0x89, 0xE7] (o_b5_7 π)
    (.cons rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (15, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 48) [0x49, 0x83, 0xF7, 0x3F] (o_b5_8 π)
    (.cons rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (15, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 49) [0x42, 0xC6, 0x04, 0x24, 0x80] (o_b5_9 π)
    (.cons rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (15, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 50) [0x4A, 0x8D, 0x3C, 0x24] (o_b5_10 π)
    (.cons rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (7, 74), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (15, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 51) [0x48, 0xFF, 0xC7] (o_b5_11 π)
    (.cons rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (7, 76), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (15, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 52) [0x31, 0xF6] (o_b5_12 π)
    (.cons rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (6, 78), (7, 76), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (15, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 53) [0x4C, 0x89, 0xFA] (o_b5_13 π)
    (.last rmap%[(0, 0), (1, 61), (2, 80), (3, 3), (4, 4), (5, 5), (6, 78), (7, 76), (8, 8), (9, 9), (12, 65), (13, 67), (14, 63), (15, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 54) (0xFF :: 0x15 :: immBytes 32 (π.rel32 code 3)) 1 (t_b5 π)))))))))))))))

theorem instrs_b5_lockstep [inst : Bindings] (hstride : Prelude.UnitStringStride inst) (π : Placement) (ctx : FnCtx) (hsigs : env.Sigs ctx) (cm blockCode : CodeMap) :
    VM.BlockLockstep bareMachine cm (ReachedV bareMachine cm code π ctx (ir π)) blockCode (instrs_b5 π) :=
  .cons (instr_b5_0 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_1 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_2 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_3 hstride π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_4 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_5 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_6 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_7 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_8 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_9 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_10 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_11 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_12 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_13 π cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b5 π ctx hsigs cm blockCode) (List.cons_ne_nil _ _)))))))))))))))

theorem code_b5 (π : Placement) (cm : CodeMap) (hplaced : code.Placed π cm) :
    ∀ x ∈ codeRange (π.blockAddr code 5) (instrs_b5 π).code, x ∈ cm :=
  hplaced.block_bytes_rel32 (by kernel_decide) (by kernel_rfl)

theorem block_b5 [inst : Bindings] (hstride : Prelude.UnitStringStride inst) (π : Placement) (ctx : FnCtx) (hsigs : env.Sigs ctx) (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.BlockInstrs bareMachine cm code π ctx (ir π) 5 (b5 π) (instrs_b5 π) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b5_lockstep hstride π ctx hsigs cm _, code_b5 π cm hplaced⟩

noncomputable def instrs_b6 (π : Placement) : InstrsOn Ram Target Target.sig Reg.count :=
  .cons (entryMap (live 6)) (π.pc code 55) [0x49, 0x83, 0xFF, 0x07] (o_b6_0 π)
    (.last rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 56) [0x0F, 0x87, 0xAE, 0x00, 0x00, 0x00] 1 (t_b6 π))

theorem instrs_b6_lockstep [Bindings] (π : Placement) (ctx : FnCtx) (hbelow : π.Below code) (cm blockCode : CodeMap) :
    VM.BlockLockstep bareMachine cm (ReachedV bareMachine cm code π ctx (ir π)) blockCode (instrs_b6 π) :=
  .cons (instr_b6_0 π cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b6 π ctx hbelow cm blockCode) (List.cons_ne_nil _ _))

theorem code_b6 (π : Placement) (cm : CodeMap) (hplaced : code.Placed π cm) :
    ∀ x ∈ codeRange (π.blockAddr code 6) (instrs_b6 π).code, x ∈ cm :=
  hplaced.block_bytes_rel32 (by kernel_decide) (by kernel_rfl)

theorem block_b6 [Bindings] (π : Placement) (ctx : FnCtx) (hbelow : π.Below code) (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.BlockInstrs bareMachine cm code π ctx (ir π) 6 (b6 π) (instrs_b6 π) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b6_lockstep π ctx hbelow cm _, code_b6 π cm hplaced⟩

noncomputable def instrs_b7 (π : Placement) : InstrsOn Ram Target Target.sig Reg.count :=
  .cons (entryMap (live 7)) (π.pc code 57) [0x48, 0x8B, 0x44, 0x24, 0x38] (o_b7_0 π)
    (.cons rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 58) [0x48, 0x89, 0x84, 0x24, 0xA0, 0x00, 0x00, 0x00] (o_b7_1 π)
    (.cons rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 59) [0x48, 0x8B, 0x44, 0x24, 0x30] (o_b7_2 π)
    (.cons rmap%[(0, 58), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 60) [0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00] (o_b7_3 π)
    (.cons rmap%[(0, 58), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 61) [0x48, 0x8B, 0x44, 0x24, 0x28] (o_b7_4 π)
    (.cons rmap%[(0, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 62) [0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00] (o_b7_5 π)
    (.cons rmap%[(0, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 63) [0x48, 0x8B, 0x44, 0x24, 0x20] (o_b7_6 π)
    (.cons rmap%[(0, 64), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 64) [0x48, 0x89, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00] (o_b7_7 π)
    (.cons rmap%[(0, 64), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 65) [0x48, 0x8B, 0x44, 0x24, 0x18] (o_b7_8 π)
    (.cons rmap%[(0, 67), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 66) [0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00] (o_b7_9 π)
    (.cons rmap%[(0, 67), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 67) [0x48, 0x8B, 0x44, 0x24, 0x10] (o_b7_10 π)
    (.cons rmap%[(0, 70), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 68) [0x48, 0x89, 0x44, 0x24, 0x78] (o_b7_11 π)
    (.cons rmap%[(0, 70), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 69) [0x48, 0x8B, 0x04, 0x24] (o_b7_12 π)
    (.cons rmap%[(0, 73), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 70) [0x48, 0x8B, 0x4C, 0x24, 0x08] (o_b7_13 π)
    (.cons rmap%[(0, 73), (1, 75), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 71) [0x48, 0x89, 0x4C, 0x24, 0x70] (o_b7_14 π)
    (.cons rmap%[(0, 73), (1, 75), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 72) [0x48, 0x89, 0x44, 0x24, 0x68] (o_b7_15 π)
    (.cons rmap%[(0, 73), (1, 75), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 73) [0x48, 0x8D, 0x74, 0x24, 0x68] (o_b7_16 π)
    (.cons rmap%[(0, 73), (1, 75), (3, 3), (4, 4), (5, 5), (6, 79), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 74) [0xBA, 0x01, 0x00, 0x00, 0x00] (o_b7_17 π)
    (.cons rmap%[(0, 73), (1, 75), (2, 81), (3, 3), (4, 4), (5, 5), (6, 79), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 75) [0x4C, 0x89, 0xF7] (o_b7_18 π)
    (.last rmap%[(0, 73), (1, 75), (2, 81), (3, 3), (4, 4), (5, 5), (6, 79), (7, 83), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 76) (0xE8 :: immBytes 32 (π.rel32 code 4)) 1 (t_b7 π))))))))))))))))))))

theorem instrs_b7_lockstep [Bindings] (π : Placement) (ctx : FnCtx) (hsigs : env.Sigs ctx) (hcallees : env.CalleesBelow π) (cm blockCode : CodeMap) (hplaced : code.Placed π cm) :
    VM.BlockLockstep bareMachine cm (ReachedV bareMachine cm code π ctx (ir π)) blockCode (instrs_b7 π) :=
  .cons (instr_b7_0 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_1 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_2 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_3 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_4 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_5 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_6 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_7 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_8 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_9 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_10 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_11 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_12 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_13 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_14 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_15 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_16 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_17 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_18 π cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b7 π ctx hsigs hcallees cm blockCode hplaced) (List.cons_ne_nil _ _))))))))))))))))))))

theorem code_b7 (π : Placement) (cm : CodeMap) (hplaced : code.Placed π cm) :
    ∀ x ∈ codeRange (π.blockAddr code 7) (instrs_b7 π).code, x ∈ cm :=
  hplaced.block_bytes_rel32 (by kernel_decide) (by kernel_rfl)

theorem block_b7 [Bindings] (π : Placement) (ctx : FnCtx) (hsigs : env.Sigs ctx) (hcallees : env.CalleesBelow π) (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.BlockInstrs bareMachine cm code π ctx (ir π) 7 (b7 π) (instrs_b7 π) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b7_lockstep π ctx hsigs hcallees cm _ hplaced, code_b7 π cm hplaced⟩

noncomputable def instrs_b8 (π : Placement) : InstrsOn Ram Target Target.sig Reg.count :=
  .cons (entryMap (live 8)) (π.pc code 77) [0x48, 0xC7, 0x04, 0x24, 0x00, 0x00, 0x00, 0x00] (o_b8_0 π)
    (.cons rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 78) [0x48, 0xC7, 0x44, 0x24, 0x08, 0x00, 0x00, 0x00, 0x00] (o_b8_1 π)
    (.cons rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 79) [0x48, 0xC7, 0x44, 0x24, 0x10, 0x00, 0x00, 0x00, 0x00] (o_b8_2 π)
    (.cons rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 80) [0x48, 0xC7, 0x44, 0x24, 0x18, 0x00, 0x00, 0x00, 0x00] (o_b8_3 π)
    (.cons rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 81) [0x48, 0xC7, 0x44, 0x24, 0x20, 0x00, 0x00, 0x00, 0x00] (o_b8_4 π)
    (.cons rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 82) [0x48, 0xC7, 0x44, 0x24, 0x28, 0x00, 0x00, 0x00, 0x00] (o_b8_5 π)
    (.last rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 83) [0x48, 0xC7, 0x44, 0x24, 0x30, 0x00, 0x00, 0x00, 0x00] 1 (t_b8 π)))))))

theorem instrs_b8_lockstep [Bindings] (π : Placement) (ctx : FnCtx) (cm blockCode : CodeMap) :
    VM.BlockLockstep bareMachine cm (ReachedV bareMachine cm code π ctx (ir π)) blockCode (instrs_b8 π) :=
  .cons (instr_b8_0 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b8_1 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b8_2 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b8_3 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b8_4 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b8_5 π cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b8 π ctx cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b8 (π : Placement) (cm : CodeMap) (hplaced : code.Placed π cm) :
    ∀ x ∈ codeRange (π.blockAddr code 8) (instrs_b8 π).code, x ∈ cm :=
  hplaced.block_bytes_rel32 (by kernel_decide) (by kernel_rfl)

theorem block_b8 [Bindings] (π : Placement) (ctx : FnCtx) (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.BlockInstrs bareMachine cm code π ctx (ir π) 8 (b8 π) (instrs_b8 π) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b8_lockstep π ctx cm _, code_b8 π cm hplaced⟩

noncomputable def instrs_b9_1 (π : Placement) : InstrsOn Ram Target Target.sig 86 :=
  .cons rmap%[(0, 80), (1, 82), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 104) [0x48, 0x8D, 0x74, 0x24, 0x68] (o_b9_20 π)
    (.cons rmap%[(0, 80), (1, 82), (3, 3), (4, 4), (5, 5), (6, 86), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 105) [0xBA, 0x01, 0x00, 0x00, 0x00] (o_b9_21 π)
    (.cons rmap%[(0, 80), (1, 82), (2, 88), (3, 3), (4, 4), (5, 5), (6, 86), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 106) [0x4C, 0x89, 0xF7] (o_b9_22 π)
    (.last rmap%[(0, 80), (1, 82), (2, 88), (3, 3), (4, 4), (5, 5), (6, 86), (7, 90), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 107) (0xE8 :: immBytes 32 (π.rel32 code 5)) 1 (t_b9 π))))

theorem instrs_b9_1_lockstep [Bindings] (π : Placement) (ctx : FnCtx) (hsigs : env.Sigs ctx) (hcallees : env.CalleesBelow π) (cm blockCode : CodeMap) (hplaced : code.Placed π cm) :
    VM.BlockLockstep bareMachine cm (ReachedV bareMachine cm code π ctx (ir π)) blockCode (instrs_b9_1 π) :=
  .cons (instr_b9_20 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_21 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_22 π cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b9 π ctx hsigs hcallees cm blockCode hplaced) (List.cons_ne_nil _ _))))

theorem instrs_b9_1_counts (π : Placement) : (instrs_b9_1 π).counts = counts_b9_1 := rfl

theorem instrs_b9_1_block (π : Placement) : (instrs_b9_1 π).block = b9_1 π := rfl

theorem instrs_b9_1_pcs (π : Placement) : (instrs_b9_1 π).addresses =
    (List.range counts_b9_1.length).map fun i => π.pc code (104 + i) :=
  rfl

noncomputable def instrs_b9 (π : Placement) : InstrsOn Ram Target Target.sig Reg.count :=
  .cons (entryMap (live 9)) (π.pc code 84) [0x49, 0xC1, 0xE5, 0x09] (o_b9_0 π)
    (.cons rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 85) [0x41, 0xC1, 0xE4, 0x03] (o_b9_1 π)
    (.cons rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 57), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 86) [0x4D, 0x09, 0xEC] (o_b9_2 π)
    (.cons rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 59), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 87) [0x49, 0x0F, 0xCC] (o_b9_3 π)
    (.cons rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 88) [0x4C, 0x89, 0x64, 0x24, 0x38] (o_b9_4 π)
    (.cons rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 89) [0x4C, 0x89, 0xA4, 0x24, 0xA0, 0x00, 0x00, 0x00] (o_b9_5 π)
    (.cons rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 90) [0x48, 0x8B, 0x44, 0x24, 0x30] (o_b9_6 π)
    (.cons rmap%[(0, 65), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 91) [0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00] (o_b9_7 π)
    (.cons rmap%[(0, 65), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 92) [0x48, 0x8B, 0x44, 0x24, 0x28] (o_b9_8 π)
    (.cons rmap%[(0, 68), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 93) [0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00] (o_b9_9 π)
    (.cons rmap%[(0, 68), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 94) [0x48, 0x8B, 0x44, 0x24, 0x20] (o_b9_10 π)
    (.cons rmap%[(0, 71), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 95) [0x48, 0x89, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00] (o_b9_11 π)
    (.cons rmap%[(0, 71), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 96) [0x48, 0x8B, 0x44, 0x24, 0x18] (o_b9_12 π)
    (.cons rmap%[(0, 74), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 97) [0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00] (o_b9_13 π)
    (.cons rmap%[(0, 74), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 98) [0x48, 0x8B, 0x44, 0x24, 0x10] (o_b9_14 π)
    (.cons rmap%[(0, 77), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 99) [0x48, 0x89, 0x44, 0x24, 0x78] (o_b9_15 π)
    (.cons rmap%[(0, 77), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 100) [0x48, 0x8B, 0x04, 0x24] (o_b9_16 π)
    (.cons rmap%[(0, 80), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 101) [0x48, 0x8B, 0x4C, 0x24, 0x08] (o_b9_17 π)
    (.cons rmap%[(0, 80), (1, 82), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 102) [0x48, 0x89, 0x4C, 0x24, 0x70] (o_b9_18 π)
    (.cons rmap%[(0, 80), (1, 82), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 61), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 103) [0x48, 0x89, 0x44, 0x24, 0x68] (o_b9_19 π)
    (instrs_b9_1 π))))))))))))))))))))

theorem instrs_b9_lockstep [Bindings] (π : Placement) (ctx : FnCtx) (hsigs : env.Sigs ctx) (hcallees : env.CalleesBelow π) (cm blockCode : CodeMap) (hplaced : code.Placed π cm) :
    VM.BlockLockstep bareMachine cm (ReachedV bareMachine cm code π ctx (ir π)) blockCode (instrs_b9 π) :=
  .cons (instr_b9_0 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_1 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_2 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_3 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_4 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_5 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_6 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_7 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_8 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_9 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_10 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_11 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_12 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_13 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_14 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_15 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_16 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_17 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_18 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_19 π cm blockCode) (List.cons_ne_nil _ _)
    (instrs_b9_1_lockstep π ctx hsigs hcallees cm blockCode hplaced))))))))))))))))))))

theorem instrs_b9_counts (π : Placement) : (instrs_b9 π).counts = counts_b9 := by
  rw [show (instrs_b9 π).counts = [2, 2, 2, 2, 1, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 1] ++ (instrs_b9_1 π).counts from rfl, instrs_b9_1_counts]
  rfl

theorem instrs_b9_block (π : Placement) : (instrs_b9 π).block = b9 π := by
  rw [show (instrs_b9 π).block = (o_b9_0 π).append ((o_b9_1 π).append ((o_b9_2 π).append ((o_b9_3 π).append ((o_b9_4 π).append ((o_b9_5 π).append ((o_b9_6 π).append ((o_b9_7 π).append ((o_b9_8 π).append ((o_b9_9 π).append ((o_b9_10 π).append ((o_b9_11 π).append ((o_b9_12 π).append ((o_b9_13 π).append ((o_b9_14 π).append ((o_b9_15 π).append ((o_b9_16 π).append ((o_b9_17 π).append ((o_b9_18 π).append ((o_b9_19 π).append ((instrs_b9_1 π).block)))))))))))))))))))) from rfl, instrs_b9_1_block]
  rfl

theorem instrs_b9_pcs (π : Placement) : (instrs_b9 π).addresses =
    (List.range counts_b9.length).map fun i => π.pc code (84 + i) :=
  Placement.pcs_cons (n := 20) (instrs_b9_1_pcs π) rfl rfl rfl

theorem code_b9 (π : Placement) (cm : CodeMap) (hplaced : code.Placed π cm) :
    ∀ x ∈ codeRange (π.blockAddr code 9) (instrs_b9 π).code, x ∈ cm :=
  hplaced.block_bytes_rel32 (by kernel_decide) (by kernel_rfl)

theorem block_b9 [Bindings] (π : Placement) (ctx : FnCtx) (hsigs : env.Sigs ctx) (hcallees : env.CalleesBelow π) (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.BlockInstrs bareMachine cm code π ctx (ir π) 9 (b9 π) (instrs_b9 π) :=
  ⟨instrs_b9_block π, instrs_b9_counts π, (by kernel_rfl),
    Placement.pcs_counts (instrs_b9_counts π) (instrs_b9_pcs π),
  instrs_b9_lockstep π ctx hsigs hcallees cm _ hplaced, code_b9 π cm hplaced⟩

noncomputable def instrs_b10_1 (π : Placement) : InstrsOn Ram Target Target.sig 91 :=
  .cons rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 128) [0x89, 0x7B, 0x10] (o_b10_20 π)
    (.cons rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 129) [0x44, 0x89, 0x43, 0x14] (o_b10_21 π)
    (.cons rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 130) [0x44, 0x89, 0x4B, 0x18] (o_b10_22 π)
    (.cons rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 131) [0x44, 0x89, 0x53, 0x1C] (o_b10_23 π)
    (.cons rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 132) [0x48, 0x81, 0xC4, 0x10, 0x01, 0x00, 0x00] (o_b10_24 π)
    (.cons rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 95), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 133) [0x5B] (o_b10_25 π)
    (.cons rmap%[(0, 59), (1, 61), (2, 65), (3, 97), (4, 98), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 134) [0x41, 0x5C] (o_b10_26 π)
    (.cons rmap%[(0, 59), (1, 61), (2, 65), (3, 97), (4, 101), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (12, 100), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 135) [0x41, 0x5D] (o_b10_27 π)
    (.cons rmap%[(0, 59), (1, 61), (2, 65), (3, 97), (4, 104), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (12, 100), (13, 103), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 136) [0x41, 0x5E] (o_b10_28 π)
    (.cons rmap%[(0, 59), (1, 61), (2, 65), (3, 97), (4, 107), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (12, 100), (13, 103), (14, 106), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 137) [0x41, 0x5F] (o_b10_29 π)
    (.last rmap%[(0, 59), (1, 61), (2, 65), (3, 97), (4, 110), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (12, 100), (13, 103), (14, 106), (15, 109), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 138) [0xC3] 1 (t_b10 π)))))))))))

theorem instrs_b10_1_lockstep [Bindings] (π : Placement) (ctx : FnCtx) (cm blockCode : CodeMap) :
    VM.BlockLockstep bareMachine cm (ReachedV bareMachine cm code π ctx (ir π)) blockCode (instrs_b10_1 π) :=
  .cons (instr_b10_20 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_21 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_22 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_23 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_24 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_25 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_26 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_27 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_28 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_29 π cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b10 π ctx cm blockCode) (List.cons_ne_nil _ _)))))))))))

theorem instrs_b10_1_counts (π : Placement) : (instrs_b10_1 π).counts = counts_b10_1 := rfl

theorem instrs_b10_1_block (π : Placement) : (instrs_b10_1 π).block = b10_1 π := rfl

theorem instrs_b10_1_pcs (π : Placement) : (instrs_b10_1 π).addresses =
    (List.range counts_b10_1.length).map fun i => π.pc code (128 + i) :=
  rfl

noncomputable def instrs_b10 (π : Placement) : InstrsOn Ram Target Target.sig Reg.count :=
  .cons (entryMap (live 10)) (π.pc code 108) [0x8B, 0x44, 0x24, 0x40] (o_b10_0 π)
    (.cons rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 109) [0x8B, 0x4C, 0x24, 0x44] (o_b10_1 π)
    (.cons rmap%[(0, 55), (1, 57), (3, 3), (4, 4), (5, 5), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 110) [0x0F, 0xC8] (o_b10_2 π)
    (.cons rmap%[(0, 59), (1, 57), (3, 3), (4, 4), (5, 5), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 111) [0x0F, 0xC9] (o_b10_3 π)
    (.cons rmap%[(0, 59), (1, 61), (3, 3), (4, 4), (5, 5), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 112) [0x8B, 0x54, 0x24, 0x48] (o_b10_4 π)
    (.cons rmap%[(0, 59), (1, 61), (2, 63), (3, 3), (4, 4), (5, 5), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 113) [0x0F, 0xCA] (o_b10_5 π)
    (.cons rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 114) [0x8B, 0x74, 0x24, 0x4C] (o_b10_6 π)
    (.cons rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 115) [0x0F, 0xCE] (o_b10_7 π)
    (.cons rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 116) [0x8B, 0x7C, 0x24, 0x50] (o_b10_8 π)
    (.cons rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 117) [0x0F, 0xCF] (o_b10_9 π)
    (.cons rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 118) [0x44, 0x8B, 0x44, 0x24, 0x54] (o_b10_10 π)
    (.cons rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 119) [0x41, 0x0F, 0xC8] (o_b10_11 π)
    (.cons rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 120) [0x44, 0x8B, 0x4C, 0x24, 0x58] (o_b10_12 π)
    (.cons rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 79), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 121) [0x41, 0x0F, 0xC9] (o_b10_13 π)
    (.cons rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 122) [0x44, 0x8B, 0x54, 0x24, 0x5C] (o_b10_14 π)
    (.cons rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 83), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 123) [0x41, 0x0F, 0xCA] (o_b10_15 π)
    (.cons rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 124) [0x89, 0x03] (o_b10_16 π)
    (.cons rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 125) [0x89, 0x4B, 0x04] (o_b10_17 π)
    (.cons rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 126) [0x89, 0x53, 0x08] (o_b10_18 π)
    (.cons rmap%[(0, 59), (1, 61), (2, 65), (3, 3), (4, 4), (5, 5), (6, 69), (7, 73), (8, 77), (9, 81), (10, 85), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 127) [0x89, 0x73, 0x0C] (o_b10_19 π)
    (instrs_b10_1 π))))))))))))))))))))

theorem instrs_b10_lockstep [Bindings] (π : Placement) (ctx : FnCtx) (cm blockCode : CodeMap) :
    VM.BlockLockstep bareMachine cm (ReachedV bareMachine cm code π ctx (ir π)) blockCode (instrs_b10 π) :=
  .cons (instr_b10_0 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_1 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_2 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_3 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_4 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_5 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_6 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_7 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_8 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_9 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_10 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_11 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_12 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_13 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_14 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_15 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_16 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_17 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_18 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_19 π cm blockCode) (List.cons_ne_nil _ _)
    (instrs_b10_1_lockstep π ctx cm blockCode))))))))))))))))))))

theorem instrs_b10_counts (π : Placement) : (instrs_b10 π).counts = counts_b10 := by
  rw [show (instrs_b10 π).counts = [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1] ++ (instrs_b10_1 π).counts from rfl, instrs_b10_1_counts]
  rfl

theorem instrs_b10_block (π : Placement) : (instrs_b10 π).block = b10 π := by
  rw [show (instrs_b10 π).block = (o_b10_0 π).append ((o_b10_1 π).append ((o_b10_2 π).append ((o_b10_3 π).append ((o_b10_4 π).append ((o_b10_5 π).append ((o_b10_6 π).append ((o_b10_7 π).append ((o_b10_8 π).append ((o_b10_9 π).append ((o_b10_10 π).append ((o_b10_11 π).append ((o_b10_12 π).append ((o_b10_13 π).append ((o_b10_14 π).append ((o_b10_15 π).append ((o_b10_16 π).append ((o_b10_17 π).append ((o_b10_18 π).append ((o_b10_19 π).append ((instrs_b10_1 π).block)))))))))))))))))))) from rfl, instrs_b10_1_block]
  rfl

theorem instrs_b10_pcs (π : Placement) : (instrs_b10 π).addresses =
    (List.range counts_b10.length).map fun i => π.pc code (108 + i) :=
  Placement.pcs_cons (n := 20) (instrs_b10_1_pcs π) rfl rfl rfl

theorem code_b10 (π : Placement) (cm : CodeMap) (hplaced : code.Placed π cm) :
    ∀ x ∈ codeRange (π.blockAddr code 10) (instrs_b10 π).code, x ∈ cm :=
  hplaced.block_bytes_rel32 (by kernel_decide) (by kernel_rfl)

theorem block_b10 [Bindings] (π : Placement) (ctx : FnCtx) (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.BlockInstrs bareMachine cm code π ctx (ir π) 10 (b10 π) (instrs_b10 π) :=
  ⟨instrs_b10_block π, instrs_b10_counts π, (by kernel_rfl),
    Placement.pcs_counts (instrs_b10_counts π) (instrs_b10_pcs π),
  instrs_b10_lockstep π ctx cm _, code_b10 π cm hplaced⟩

noncomputable def instrs_from10 (π : Placement) : List (InstrsOn Ram Target Target.sig Reg.count) :=
  [instrs_b10 π]

theorem blocks_from10 [Bindings] (π : Placement) (ctx : FnCtx) (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.FuncInstrs.Blocks bareMachine cm code π ctx (ir π) 10 (instrs_from10 π) :=
  .cons (by kernel_rfl) (block_b10 π ctx cm hplaced) (.nil (blocks_past π))

noncomputable def instrs_from9 (π : Placement) : List (InstrsOn Ram Target Target.sig Reg.count) :=
  instrs_b9 π :: (instrs_from10 π)

theorem blocks_from9 [Bindings] (π : Placement) (ctx : FnCtx) (hsigs : env.Sigs ctx) (hcallees : env.CalleesBelow π) (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.FuncInstrs.Blocks bareMachine cm code π ctx (ir π) 9 (instrs_from9 π) :=
  .cons (by kernel_rfl) (block_b9 π ctx hsigs hcallees cm hplaced) (blocks_from10 π ctx cm hplaced)

noncomputable def instrs_from8 (π : Placement) : List (InstrsOn Ram Target Target.sig Reg.count) :=
  instrs_b8 π :: (instrs_from9 π)

theorem blocks_from8 [Bindings] (π : Placement) (ctx : FnCtx) (hsigs : env.Sigs ctx) (hcallees : env.CalleesBelow π) (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.FuncInstrs.Blocks bareMachine cm code π ctx (ir π) 8 (instrs_from8 π) :=
  .cons (by kernel_rfl) (block_b8 π ctx cm hplaced) (blocks_from9 π ctx hsigs hcallees cm hplaced)

noncomputable def instrs_from7 (π : Placement) : List (InstrsOn Ram Target Target.sig Reg.count) :=
  instrs_b7 π :: (instrs_from8 π)

theorem blocks_from7 [Bindings] (π : Placement) (ctx : FnCtx) (hsigs : env.Sigs ctx) (hcallees : env.CalleesBelow π) (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.FuncInstrs.Blocks bareMachine cm code π ctx (ir π) 7 (instrs_from7 π) :=
  .cons (by kernel_rfl) (block_b7 π ctx hsigs hcallees cm hplaced) (blocks_from8 π ctx hsigs hcallees cm hplaced)

noncomputable def instrs_from6 (π : Placement) : List (InstrsOn Ram Target Target.sig Reg.count) :=
  instrs_b6 π :: (instrs_from7 π)

theorem blocks_from6 [Bindings] (π : Placement) (ctx : FnCtx) (hbelow : π.Below code) (hsigs : env.Sigs ctx) (hcallees : env.CalleesBelow π) (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.FuncInstrs.Blocks bareMachine cm code π ctx (ir π) 6 (instrs_from6 π) :=
  .cons (by kernel_rfl) (block_b6 π ctx hbelow cm hplaced) (blocks_from7 π ctx hsigs hcallees cm hplaced)

noncomputable def instrs_from5 (π : Placement) : List (InstrsOn Ram Target Target.sig Reg.count) :=
  instrs_b5 π :: (instrs_from6 π)

theorem blocks_from5 [inst : Bindings] (hstride : Prelude.UnitStringStride inst) (π : Placement) (ctx : FnCtx) (hbelow : π.Below code) (hsigs : env.Sigs ctx) (hcallees : env.CalleesBelow π) (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.FuncInstrs.Blocks bareMachine cm code π ctx (ir π) 5 (instrs_from5 π) :=
  .cons (by kernel_rfl) (block_b5 hstride π ctx hsigs cm hplaced) (blocks_from6 π ctx hbelow hsigs hcallees cm hplaced)

noncomputable def instrs_from4 (π : Placement) : List (InstrsOn Ram Target Target.sig Reg.count) :=
  instrs_b4 π :: (instrs_from5 π)

theorem blocks_from4 [inst : Bindings] (hstride : Prelude.UnitStringStride inst) (π : Placement) (ctx : FnCtx) (hbelow : π.Below code) (hsigs : env.Sigs ctx) (hcallees : env.CalleesBelow π) (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.FuncInstrs.Blocks bareMachine cm code π ctx (ir π) 4 (instrs_from4 π) :=
  .cons (by kernel_rfl) (block_b4 π ctx hsigs cm hplaced) (blocks_from5 hstride π ctx hbelow hsigs hcallees cm hplaced)

noncomputable def instrs_from3 (π : Placement) : List (InstrsOn Ram Target Target.sig Reg.count) :=
  instrs_b3 π :: (instrs_from4 π)

theorem blocks_from3 [inst : Bindings] (hstride : Prelude.UnitStringStride inst) (π : Placement) (ctx : FnCtx) (hbelow : π.Below code) (hsigs : env.Sigs ctx) (hcallees : env.CalleesBelow π) (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.FuncInstrs.Blocks bareMachine cm code π ctx (ir π) 3 (instrs_from3 π) :=
  .cons (by kernel_rfl) (block_b3 π ctx hsigs hcallees cm hplaced) (blocks_from4 hstride π ctx hbelow hsigs hcallees cm hplaced)

noncomputable def instrs_from2 (π : Placement) : List (InstrsOn Ram Target Target.sig Reg.count) :=
  instrs_b2 π :: (instrs_from3 π)

theorem blocks_from2 [inst : Bindings] (hstride : Prelude.UnitStringStride inst) (π : Placement) (ctx : FnCtx) (hbelow : π.Below code) (hsigs : env.Sigs ctx) (hcallees : env.CalleesBelow π) (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.FuncInstrs.Blocks bareMachine cm code π ctx (ir π) 2 (instrs_from2 π) :=
  .cons (by kernel_rfl) (block_b2 π ctx hbelow cm hplaced) (blocks_from3 hstride π ctx hbelow hsigs hcallees cm hplaced)

noncomputable def instrs_from1 (π : Placement) : List (InstrsOn Ram Target Target.sig Reg.count) :=
  instrs_b1 π :: (instrs_from2 π)

theorem blocks_from1 [inst : Bindings] (hstride : Prelude.UnitStringStride inst) (π : Placement) (ctx : FnCtx) (hbelow : π.Below code) (hsigs : env.Sigs ctx) (hcallees : env.CalleesBelow π) (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.FuncInstrs.Blocks bareMachine cm code π ctx (ir π) 1 (instrs_from1 π) :=
  .cons (by kernel_rfl) (block_b1 π ctx hsigs cm hplaced) (blocks_from2 hstride π ctx hbelow hsigs hcallees cm hplaced)

noncomputable def instrs_from0 (π : Placement) : List (InstrsOn Ram Target Target.sig Reg.count) :=
  instrs_b0 π :: (instrs_from1 π)

theorem blocks_from0 [inst : Bindings] (hstride : Prelude.UnitStringStride inst) (π : Placement) (ctx : FnCtx) (hbelow : π.Below code) (hsigs : env.Sigs ctx) (hcallees : env.CalleesBelow π) (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.FuncInstrs.Blocks bareMachine cm code π ctx (ir π) 0 (instrs_from0 π) :=
  .cons (by kernel_rfl) (block_b0 π ctx hbelow cm hplaced) (blocks_from1 hstride π ctx hbelow hsigs hcallees cm hplaced)

noncomputable def funcInstrs [inst : Bindings] (hstride : Prelude.UnitStringStride inst) (π : Placement) (ctx : FnCtx) (hbelow : π.Below code)
    (hsigs : env.Sigs ctx) (hcallees : env.CalleesBelow π)
    (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.FuncInstrs bareMachine cm code π ctx (ir π) :=
  .ofBlocks (blocks_from0 hstride π ctx hbelow hsigs hcallees cm hplaced) (by kernel_decide)

end X86Proofs.UserProofs.Sha256Digest.Lifted.Fn.sha256Digest
