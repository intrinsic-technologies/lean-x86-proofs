/- Frozen by tools/userproofs/userproofs.py from tools/lift/lift.py's lift (lean-x86-proofs ecb9714ca128); not regenerated. -/

import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Lift.BareMachine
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
import X86Proofs.UserProofs.Memset.Lifted.Fn.memset
import X86Proofs.VM.Blocks
import X86Proofs.VM.Instrs
import X86Proofs.VM.Placed

namespace X86Proofs.UserProofs.Memset.Lifted.Fn.memset

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM

private theorem spec_F3AA [inst : Bindings] (hstride : Prelude.UnitStringStride inst) (p : BitVec 64) :
    InstrSpec p [0xF3, 0xAA] (RepPre p (RepStosbPre p)) (repStosbEffect p)
      [.gpr 0, .gpr 7, .gpr 1, .df] [] [.reg 7, .reg 1, .rip] :=
  ((repStosbEffect_footprint p).toInstrSpecOfRuns (rep_stosb_runs hstride p) (RepStosOk.of_stateOf RepStosbPre.iff (by lift_reads) (by lift_reads) (by lift_reads)))

noncomputable def o_b0_0 (π : Placement) : Ops (OpOn Ram) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 0) (movR64R64Effect (π.pc code 0) 8 2) (EffectPart.reads (.reg (.gpr 8)) [.gpr 2] []) (.reg (.gpr 8))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (movR64R64Effect (π.pc code 0) 8 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b0_0 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) bareMachine cm blockCode (entryMap (live 0)) (π.pc code 0)
      [0x49, 0x89, 0xD0] (o_b0_0 π)
      rmap%[(2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1) := by
  have f0 : InstrSpec (π.pc code 0) [0x49, 0x89, 0xD0] (fun s => s.RIP = (π.pc code 0)) (movR64R64Effect (π.pc code 0) 8 2)
      [.gpr 2] [] [.reg 8, .rip] :=
    ((movR64R64Effect_footprint (π.pc code 0) 8 2).toInstrSpec (mov_r64_r64_effect_step (π.pc code 0) 0x49 0xd0 (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0.facts (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 1) f0.facts (InstrSpec.runsEffect f0 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_1 (π : Placement) : Ops (OpOn Ram) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 2 7) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7] []) (.reg (.gpr 2))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 2 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b0_1 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) bareMachine cm blockCode rmap%[(2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1)
      [0x48, 0x89, 0xFA] (o_b0_1 π)
      rmap%[(2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 2) := by
  have f1 : InstrSpec (π.pc code 1) [0x48, 0x89, 0xFA] (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 2 7)
      [.gpr 7] [] [.reg 2, .rip] :=
    ((movR64R64Effect_footprint (π.pc code 1) 2 7).toInstrSpec (mov_r64_r64_effect_step (π.pc code 1) 0x48 0xfa (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1.facts (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 2) f1.facts (InstrSpec.runsEffect f1 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_2 (π : Placement) : Ops (OpOn Ram) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 2) (movzxR32R8Effect (π.pc code 2) 4 1 6) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[6]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movzxR32R8Effect (π.pc code 2) 4 1 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b0_2 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) bareMachine cm blockCode rmap%[(2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 2)
      [0x40, 0x0F, 0xB6, 0xCE] (o_b0_2 π)
      rmap%[(1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 3) := by
  have f2 : InstrSpec (π.pc code 2) [0x40, 0x0F, 0xB6, 0xCE] (fun s => s.RIP = (π.pc code 2)) (movzxR32R8Effect (π.pc code 2) 4 1 6)
      [.gpr 6] [] [.reg 1, .rip] :=
    ((movzxR32R8Effect_footprint (π.pc code 2) 4 1 6).toInstrSpec (movzx_r32_r8_rex_effect_step (π.pc code 2) 0x40 (by kernel_decide) 0xce (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2.facts (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 3) f2.facts (InstrSpec.runsEffect f2 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_3 (π : Placement) : Ops (OpOn Ram) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 3) (movR64Imm64Effect (π.pc code 3) 0 0x101010101010101) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movR64Imm64Effect (π.pc code 3) 0 0x101010101010101) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b0_3 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) bareMachine cm blockCode rmap%[(1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 3)
      [0x48, 0xB8, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01] (o_b0_3 π)
      rmap%[(0, 61), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 4) := by
  have f3 : InstrSpec (π.pc code 3) [0x48, 0xB8, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01] (fun s => s.RIP = (π.pc code 3)) (movR64Imm64Effect (π.pc code 3) 0 0x101010101010101)
      [] [] [.reg 0, .rip] :=
    ((movR64Imm64Effect_footprint (π.pc code 3) 0 0x101010101010101).toInstrSpec (mov_r64_imm64_effect_step (π.pc code 3) 0x48 0xb8 (by kernel_decide) (by kernel_decide) 0x101010101010101) pre_rip)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3.facts (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 61), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 4) f3.facts (InstrSpec.runsEffect f3 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_4 (π : Placement) : Ops (OpOn Ram) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 4) (imulR64R64Effect (π.pc code 4) 4 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1] []) (.reg (.gpr 0))) #v[61, 59]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (imulR64R64Effect (π.pc code 4) 4 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[61, 59]
    (.nil))

theorem instr_b0_4 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) bareMachine cm blockCode rmap%[(0, 61), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 4)
      [0x48, 0x0F, 0xAF, 0xC1] (o_b0_4 π)
      rmap%[(0, 63), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 5) := by
  have f4 : InstrSpec (π.pc code 4) [0x48, 0x0F, 0xAF, 0xC1] (fun s => s.RIP = (π.pc code 4)) (imulR64R64Effect (π.pc code 4) 4 0 1)
      [.gpr 0, .gpr 1] [] [.reg 0, .flags, .rip] :=
    ((imulR64R64Effect_footprint (π.pc code 4) 4 0 1).toInstrSpec (imul_r64_r64_effect_step (π.pc code 4) 0x48 (by kernel_decide) 0xc1 (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4.facts (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 63), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 5) f4.facts (InstrSpec.runsEffect f4 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_5 (π : Placement) : Ops (OpOn Ram) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 5) (movR32R32Effect (π.pc code 5) 2 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[57]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movR32R32Effect (π.pc code 5) 2 1 2) (Reg.operands [.gpr 2] [])) #v[57]
    (.nil))

theorem instr_b0_5 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) bareMachine cm blockCode rmap%[(0, 63), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 5)
      [0x89, 0xD1] (o_b0_5 π)
      rmap%[(0, 63), (1, 65), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 6) := by
  have f5 : InstrSpec (π.pc code 5) [0x89, 0xD1] (fun s => s.RIP = (π.pc code 5)) (movR32R32Effect (π.pc code 5) 2 1 2)
      [.gpr 2] [] [.reg 1, .rip] :=
    ((movR32R32Effect_footprint (π.pc code 5) 2 1 2).toInstrSpec (mov_r32_r32_effect_step (π.pc code 5) 0xd1 (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5.facts (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 63), (1, 65), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 6) f5.facts (InstrSpec.runsEffect f5 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_6 (π : Placement) : Ops (OpOn Ram) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 6) (negR32Effect (π.pc code 6) 2 1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (negR32Effect (π.pc code 6) 2 1) (Reg.operands [.gpr 1] [])) #v[65]
    (.nil))

theorem instr_b0_6 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) bareMachine cm blockCode rmap%[(0, 63), (1, 65), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 6)
      [0xF7, 0xD9] (o_b0_6 π)
      rmap%[(0, 63), (1, 67), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 7) := by
  have f6 : InstrSpec (π.pc code 6) [0xF7, 0xD9] (fun s => s.RIP = (π.pc code 6)) (negR32Effect (π.pc code 6) 2 1)
      [.gpr 1] [] [.reg 1, .flags, .rip] :=
    ((negR32Effect_footprint (π.pc code 6) 2 1).toInstrSpec (neg_r32_effect_step (π.pc code 6) 0xd9 (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6.facts (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 63), (1, 67), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 7) f6.facts (InstrSpec.runsEffect f6 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_7 (π : Placement) : Ops (OpOn Ram) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 7) (andR32Imm8Effect (π.pc code 7) 3 1 0x7) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[67]
    (.letOp (n := 70) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (andR32Imm8Effect (π.pc code 7) 3 1 0x7) (Reg.operands [.gpr 1] [])) #v[67]
    (.nil))

theorem instr_b0_7 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) bareMachine cm blockCode rmap%[(0, 63), (1, 67), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 7)
      [0x83, 0xE1, 0x07] (o_b0_7 π)
      rmap%[(0, 63), (1, 69), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 8) := by
  have f7 : InstrSpec (π.pc code 7) [0x83, 0xE1, 0x07] (fun s => s.RIP = (π.pc code 7)) (andR32Imm8Effect (π.pc code 7) 3 1 0x7)
      [.gpr 1] [] [.reg 1, .flags, .rip] :=
    ((andR32Imm8Effect_footprint (π.pc code 7) 3 1 0x7).toInstrSpec (and_r32_imm8_effect_step (π.pc code 7) 0xe1 0x7 (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7.facts (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 63), (1, 69), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 8) f7.facts (InstrSpec.runsEffect f7 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_8 (π : Placement) : Ops (OpOn Ram) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 8) (cmpR64R64Effect (π.pc code 8) 8 1) (EffectPart.reads (.flag .CF) [.gpr 8, .gpr 1] []) (.flag .CF)) #v[55, 69]
    (.letOp (n := 72) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (cmpR64R64Effect (π.pc code 8) 8 1) (Reg.operands [.gpr 8, .gpr 1] [])) #v[55, 69]
    (.nil))

theorem instr_b0_8 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) bareMachine cm blockCode rmap%[(0, 63), (1, 69), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 8)
      [0x49, 0x39, 0xC8] (o_b0_8 π)
      rmap%[(0, 63), (1, 69), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 9) := by
  have f8 : InstrSpec (π.pc code 8) [0x49, 0x39, 0xC8] (fun s => s.RIP = (π.pc code 8)) (cmpR64R64Effect (π.pc code 8) 8 1)
      [.gpr 8, .gpr 1] [] [.flags, .rip] :=
    ((cmpR64R64Effect_footprint (π.pc code 8) 8 1).toInstrSpec (cmp_r64_r64_effect_step (π.pc code 8) 0x49 0xc8 (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f8.facts (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 63), (1, 69), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 9) f8.facts (InstrSpec.runsEffect f8 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_9 (π : Placement) : Ops (OpOn Ram) 73 75 :=
  .letOp (n := 73) (.out (π.pc code 9) (atFlags (condHolds 2) (cmovR64R64Effect (π.pc code 9) 4 1 8)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF]) (.reg (.gpr 1))) #v[69, 55, 71]
    (.letOp (n := 74) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (atFlags (condHolds 2) (cmovR64R64Effect (π.pc code 9) 4 1 8)) (Reg.operands [.gpr 1, .gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF])) #v[69, 55, 71]
    (.nil))

theorem instr_b0_9 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) bareMachine cm blockCode rmap%[(0, 63), (1, 69), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 9)
      [0x49, 0x0F, 0x42, 0xC8] (o_b0_9 π)
      rmap%[(0, 63), (1, 73), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 10) := by
  have f9 : InstrSpec (π.pc code 9) [0x49, 0x0F, 0x42, 0xC8] (fun s => s.RIP = (π.pc code 9)) (atFlags (condHolds 2) (cmovR64R64Effect (π.pc code 9) 4 1 8))
      [.gpr 1, .gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF] [.reg 1, .rip] :=
    ((cmovR64R64Effect_footprint (π.pc code 9) 4 1 8 2).toInstrSpec (StepEffect.atFlags fun c => (cmov_r64_r64_effect_step (π.pc code 9) 2 0x49 (by kernel_decide) 0xc8 (by kernel_decide) c)) pre_rip)
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f9.facts (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(0, 63), (1, 73), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 10) f9.facts (InstrSpec.runsEffect f9 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_10 (π : Placement) : Ops (OpOn Ram) 75 77 :=
  .letOp (n := 75) (.out (π.pc code 10) (subR64R64Effect (π.pc code 10) 8 1) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .gpr 1] []) (.reg (.gpr 8))) #v[55, 73]
    (.letOp (n := 76) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (subR64R64Effect (π.pc code 10) 8 1) (Reg.operands [.gpr 8, .gpr 1] [])) #v[55, 73]
    (.nil))

theorem instr_b0_10 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 75) bareMachine cm blockCode rmap%[(0, 63), (1, 73), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 10)
      [0x49, 0x29, 0xC8] (o_b0_10 π)
      rmap%[(0, 63), (1, 73), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 75), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 11) := by
  have f10 : InstrSpec (π.pc code 10) [0x49, 0x29, 0xC8] (fun s => s.RIP = (π.pc code 10)) (subR64R64Effect (π.pc code 10) 8 1)
      [.gpr 8, .gpr 1] [] [.reg 8, .flags, .rip] :=
    ((subR64R64Effect_footprint (π.pc code 10) 8 1).toInstrSpec (sub_r64_r64_effect_step (π.pc code 10) 0x49 0xc8 (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 75) (InstrInsideOn.out (n := 75) f10.facts (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 76) (ρ' := rmap%[(0, 63), (1, 73), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 75), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 11) f10.facts (InstrSpec.runsEffect f10 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_11 (π : Placement) : Ops (OpOn Ram) 77 79 :=
  .letOp (n := 77) (.out (π.pc code 11) (movR64R64Effect (π.pc code 11) 6 8) (EffectPart.reads (.reg (.gpr 6)) [.gpr 8] []) (.reg (.gpr 6))) #v[75]
    (.letOp (n := 78) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (movR64R64Effect (π.pc code 11) 6 8) (Reg.operands [.gpr 8] [])) #v[75]
    (.nil))

theorem instr_b0_11 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 77) bareMachine cm blockCode rmap%[(0, 63), (1, 73), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 75), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 11)
      [0x4C, 0x89, 0xC6] (o_b0_11 π)
      rmap%[(0, 63), (1, 73), (2, 57), (3, 3), (4, 4), (5, 5), (6, 77), (7, 7), (8, 75), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 12) := by
  have f11 : InstrSpec (π.pc code 11) [0x4C, 0x89, 0xC6] (fun s => s.RIP = (π.pc code 11)) (movR64R64Effect (π.pc code 11) 6 8)
      [.gpr 8] [] [.reg 6, .rip] :=
    ((movR64R64Effect_footprint (π.pc code 11) 6 8).toInstrSpec (mov_r64_r64_effect_step (π.pc code 11) 0x4c 0xc6 (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 77) (InstrInsideOn.out (n := 77) f11.facts (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 78) (ρ' := rmap%[(0, 63), (1, 73), (2, 57), (3, 3), (4, 4), (5, 5), (6, 77), (7, 7), (8, 75), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 12) f11.facts (InstrSpec.runsEffect f11 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_12 (π : Placement) : Ops (OpOn Ram) 79 81 :=
  .letOp (n := 79) (.out (π.pc code 12) (shrR64Effect (π.pc code 12) 4 6 3) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 6))) #v[77]
    (.letOp (n := 80) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (shrR64Effect (π.pc code 12) 4 6 3) (Reg.operands [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[77]
    (.nil))

theorem instr_b0_12 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 79) bareMachine cm blockCode rmap%[(0, 63), (1, 73), (2, 57), (3, 3), (4, 4), (5, 5), (6, 77), (7, 7), (8, 75), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 12)
      [0x48, 0xC1, 0xEE, 0x03] (o_b0_12 π)
      rmap%[(0, 63), (1, 73), (2, 57), (3, 3), (4, 4), (5, 5), (6, 79), (7, 7), (8, 75), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 13) := by
  have f12 : InstrSpec (π.pc code 12) [0x48, 0xC1, 0xEE, 0x03] (fun s => s.RIP = (π.pc code 12)) (shrR64Effect (π.pc code 12) 4 6 3)
      [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 6, .flags, .rip] :=
    ((shrR64Effect_footprint (π.pc code 12) 4 6 3).toInstrSpec (shr_r64_imm8_effect_step (π.pc code 12) 0x48 0xee 0x3 (by kernel_decide) (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 79) (InstrInsideOn.out (n := 79) f12.facts (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 80) (ρ' := rmap%[(0, 63), (1, 73), (2, 57), (3, 3), (4, 4), (5, 5), (6, 79), (7, 7), (8, 75), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 13) f12.facts (InstrSpec.runsEffect f12 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_13 (π : Placement) : Ops (OpOn Ram) 81 83 :=
  .letOp (n := 81) (.out (π.pc code 13) (andR32Imm8Effect (π.pc code 13) 4 8 0x7) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[75]
    (.letOp (n := 82) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (andR32Imm8Effect (π.pc code 13) 4 8 0x7) (Reg.operands [.gpr 8] [])) #v[75]
    (.nil))

theorem instr_b0_13 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 81) bareMachine cm blockCode rmap%[(0, 63), (1, 73), (2, 57), (3, 3), (4, 4), (5, 5), (6, 79), (7, 7), (8, 75), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 13)
      [0x41, 0x83, 0xE0, 0x07] (o_b0_13 π)
      rmap%[(0, 63), (1, 73), (2, 57), (3, 3), (4, 4), (5, 5), (6, 79), (7, 7), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 14) := by
  have f13 : InstrSpec (π.pc code 13) [0x41, 0x83, 0xE0, 0x07] (fun s => s.RIP = (π.pc code 13)) (andR32Imm8Effect (π.pc code 13) 4 8 0x7)
      [.gpr 8] [] [.reg 8, .flags, .rip] :=
    ((andR32Imm8Effect_footprint (π.pc code 13) 4 8 0x7).toInstrSpec (and_r32_imm8_rex_effect_step (π.pc code 13) 0x41 0xe0 0x7 (by kernel_decide) (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 81) (InstrInsideOn.out (n := 81) f13.facts (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 82) (ρ' := rmap%[(0, 63), (1, 73), (2, 57), (3, 3), (4, 4), (5, 5), (6, 79), (7, 7), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 14) f13.facts (InstrSpec.runsEffect f13 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_14 (π : Placement) : Ops (OpOn Ram) 83 85 :=
  .letOp (n := 83) (.out (π.pc code 14) (repStosbEffect (π.pc code 14)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 7))) #v[63, 7, 73, 22]
    (.letOp (n := 84) (.exec (π.pc code 14) (RepPre (π.pc code 14) (RepStosbPre (π.pc code 14))) (repStosbEffect (π.pc code 14)) (Reg.operands [.gpr 0, .gpr 7, .gpr 1, .df] [])) #v[63, 7, 73, 22]
    (.nil))

theorem instr_b0_14 [inst : Bindings] (hstride : Prelude.UnitStringStride inst) (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 83) bareMachine cm blockCode rmap%[(0, 63), (1, 73), (2, 57), (3, 3), (4, 4), (5, 5), (6, 79), (7, 7), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 14)
      [0xF3, 0xAA] (o_b0_14 π)
      rmap%[(0, 63), (2, 57), (3, 3), (4, 4), (5, 5), (6, 79), (7, 83), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 15) := by
  have f14 := spec_F3AA hstride (π.pc code 14)
  refine InstrStepOn.ofInside (n := 83) (InstrInsideOn.out (n := 83) f14.facts (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 84) (ρ' := rmap%[(0, 63), (2, 57), (3, 3), (4, 4), (5, 5), (6, 79), (7, 83), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 15) f14.facts (InstrSpec.runsEffect f14 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_15 (π : Placement) : Ops (OpOn Ram) 85 87 :=
  .letOp (n := 85) (.out (π.pc code 15) (movR64R64Effect (π.pc code 15) 1 6) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[79]
    (.letOp (n := 86) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR64R64Effect (π.pc code 15) 1 6) (Reg.operands [.gpr 6] [])) #v[79]
    (.nil))

theorem instr_b0_15 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 85) bareMachine cm blockCode rmap%[(0, 63), (2, 57), (3, 3), (4, 4), (5, 5), (6, 79), (7, 83), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 15)
      [0x48, 0x89, 0xF1] (o_b0_15 π)
      rmap%[(0, 63), (1, 85), (2, 57), (3, 3), (4, 4), (5, 5), (6, 79), (7, 83), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 16) := by
  have f15 : InstrSpec (π.pc code 15) [0x48, 0x89, 0xF1] (fun s => s.RIP = (π.pc code 15)) (movR64R64Effect (π.pc code 15) 1 6)
      [.gpr 6] [] [.reg 1, .rip] :=
    ((movR64R64Effect_footprint (π.pc code 15) 1 6).toInstrSpec (mov_r64_r64_effect_step (π.pc code 15) 0x48 0xf1 (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 85) (InstrInsideOn.out (n := 85) f15.facts (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 86) (ρ' := rmap%[(0, 63), (1, 85), (2, 57), (3, 3), (4, 4), (5, 5), (6, 79), (7, 83), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 16) f15.facts (InstrSpec.runsEffect f15 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_16 (π : Placement) : Ops (OpOn Ram) 87 89 :=
  .letOp (n := 87) (.out (π.pc code 16) (repStosqEffect (π.pc code 16)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 7))) #v[63, 83, 85, 22]
    (.letOp (n := 88) (.exec (π.pc code 16) (RepPre (π.pc code 16) (RepStosqPre (π.pc code 16))) (repStosqEffect (π.pc code 16)) (Reg.operands [.gpr 0, .gpr 7, .gpr 1, .df] [])) #v[63, 83, 85, 22]
    (.nil))

theorem instr_b0_16 [inst : Bindings] (hstride : Prelude.UnitStringStride inst) (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 87) bareMachine cm blockCode rmap%[(0, 63), (1, 85), (2, 57), (3, 3), (4, 4), (5, 5), (6, 79), (7, 83), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 16)
      [0xF3, 0x48, 0xAB] (o_b0_16 π)
      rmap%[(0, 63), (2, 57), (3, 3), (4, 4), (5, 5), (6, 79), (7, 87), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 17) := by
  have f16 : InstrSpec (π.pc code 16) [0xF3, 0x48, 0xAB] (RepPre (π.pc code 16) (RepStosqPre (π.pc code 16))) (repStosqEffect (π.pc code 16))
      [.gpr 0, .gpr 7, .gpr 1, .df] [] [.reg 7, .reg 1, .rip] :=
    ((repStosqEffect_footprint (π.pc code 16)).toInstrSpecOfRuns (rep_stosq_runs hstride (π.pc code 16) 0x48 (by kernel_decide)) (RepStosOk.of_stateOf RepStosqPre.iff (by lift_reads) (by lift_reads) (by lift_reads)))
  refine InstrStepOn.ofInside (n := 87) (InstrInsideOn.out (n := 87) f16.facts (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 88) (ρ' := rmap%[(0, 63), (2, 57), (3, 3), (4, 4), (5, 5), (6, 79), (7, 87), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 17) f16.facts (InstrSpec.runsEffect f16 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_17 (π : Placement) : Ops (OpOn Ram) 89 91 :=
  .letOp (n := 89) (.out (π.pc code 17) (movR64R64Effect (π.pc code 17) 1 8) (EffectPart.reads (.reg (.gpr 1)) [.gpr 8] []) (.reg (.gpr 1))) #v[81]
    (.letOp (n := 90) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (movR64R64Effect (π.pc code 17) 1 8) (Reg.operands [.gpr 8] [])) #v[81]
    (.nil))

theorem instr_b0_17 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 89) bareMachine cm blockCode rmap%[(0, 63), (2, 57), (3, 3), (4, 4), (5, 5), (6, 79), (7, 87), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 17)
      [0x4C, 0x89, 0xC1] (o_b0_17 π)
      rmap%[(0, 63), (1, 89), (2, 57), (3, 3), (4, 4), (5, 5), (6, 79), (7, 87), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 18) := by
  have f17 : InstrSpec (π.pc code 17) [0x4C, 0x89, 0xC1] (fun s => s.RIP = (π.pc code 17)) (movR64R64Effect (π.pc code 17) 1 8)
      [.gpr 8] [] [.reg 1, .rip] :=
    ((movR64R64Effect_footprint (π.pc code 17) 1 8).toInstrSpec (mov_r64_r64_effect_step (π.pc code 17) 0x4c 0xc1 (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 89) (InstrInsideOn.out (n := 89) f17.facts (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 90) (ρ' := rmap%[(0, 63), (1, 89), (2, 57), (3, 3), (4, 4), (5, 5), (6, 79), (7, 87), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 18) f17.facts (InstrSpec.runsEffect f17 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_18 (π : Placement) : Ops (OpOn Ram) 91 94 :=
  .letOp (n := 91) (.out (π.pc code 18) (repStosbEffect (π.pc code 18)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 7))) #v[63, 87, 89, 22]
    (.letOp (n := 92) (.out (π.pc code 18) (repStosbEffect (π.pc code 18)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 1))) #v[63, 87, 89, 22]
    (.letOp (n := 93) (.exec (π.pc code 18) (RepPre (π.pc code 18) (RepStosbPre (π.pc code 18))) (repStosbEffect (π.pc code 18)) (Reg.operands [.gpr 0, .gpr 7, .gpr 1, .df] [])) #v[63, 87, 89, 22]
    (.nil)))

theorem instr_b0_18 [inst : Bindings] (hstride : Prelude.UnitStringStride inst) (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 91) bareMachine cm blockCode rmap%[(0, 63), (1, 89), (2, 57), (3, 3), (4, 4), (5, 5), (6, 79), (7, 87), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 18)
      [0xF3, 0xAA] (o_b0_18 π)
      rmap%[(0, 63), (1, 92), (2, 57), (3, 3), (4, 4), (5, 5), (6, 79), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 19) := by
  have f18 := spec_F3AA hstride (π.pc code 18)
  refine InstrStepOn.ofInside (n := 91) (InstrInsideOn.out (n := 91) f18.facts (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 92) f18.facts (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 93) (ρ' := rmap%[(0, 63), (1, 92), (2, 57), (3, 3), (4, 4), (5, 5), (6, 79), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 19) f18.facts (InstrSpec.runsEffect f18 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_19 (π : Placement) : Ops (OpOn Ram) 94 96 :=
  .letOp (n := 94) (.out (π.pc code 19) (movR64R64Effect (π.pc code 19) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 95) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (movR64R64Effect (π.pc code 19) 0 2) (Reg.operands [.gpr 2] [])) #v[57]
    (.nil))

theorem instr_b0_19 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 94) bareMachine cm blockCode rmap%[(0, 63), (1, 92), (2, 57), (3, 3), (4, 4), (5, 5), (6, 79), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 19)
      [0x48, 0x89, 0xD0] (o_b0_19 π)
      rmap%[(0, 94), (1, 92), (2, 57), (3, 3), (4, 4), (5, 5), (6, 79), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 20) := by
  have f19 : InstrSpec (π.pc code 19) [0x48, 0x89, 0xD0] (fun s => s.RIP = (π.pc code 19)) (movR64R64Effect (π.pc code 19) 0 2)
      [.gpr 2] [] [.reg 0, .rip] :=
    ((movR64R64Effect_footprint (π.pc code 19) 0 2).toInstrSpec (mov_r64_r64_effect_step (π.pc code 19) 0x48 0xd0 (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 94) (InstrInsideOn.out (n := 94) f19.facts (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 95) (ρ' := rmap%[(0, 94), (1, 92), (2, 57), (3, 3), (4, 4), (5, 5), (6, 79), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 20) f19.facts (InstrSpec.runsEffect f19 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b0 (π : Placement) : Body Ram 96 :=
  .letOp (n := 96) (.out (π.pc code 20) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 97) (.out (π.pc code 20) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 98) (.exec (π.pc code 20) (RetPre (π.pc code 20)) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 94), (1, 92), (2, 57), (3, 3), (4, 97), (5, 5), (6, 79), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 99) (some ⟨96, by decide⟩)))))

theorem last_b0 [Bindings] (π : Placement) (ctx : FnCtx) (cm blockCode : CodeMap) :
    InstrLast (n := 96) bareMachine cm blockCode (ReachedV bareMachine cm code π ctx (ir π)) rmap%[(0, 94), (1, 92), (2, 57), (3, 3), (4, 4), (5, 5), (6, 79), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 20)
      [0xC3] (t_b0 π) := by
  have f20 : InstrSpec (π.pc code 20) [0xC3] (RetPre (π.pc code 20)) (retEffect)
      [.gpr 4] [] [.reg 4, .rip] :=
    ((retEffect_footprint (π.pc code 20)).toInstrSpec (ret_effect_step (π.pc code 20)) (RetPre.of_stateOf (by lift_reads)))
  refine InstrLast.ofInside (n := 96) (InstrLastInside.out (n := 96) f20.facts (.target) trivial (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrLastInside.out (n := 97) f20.facts (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact VM.InstrLastInside.ret (n := 98) (ρ' := rmap%[(0, 94), (1, 92), (2, 57), (3, 3), (4, 97), (5, 5), (6, 79), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) f20.facts (InstrSpec.runsEffect f20 _) (by kernel_decide) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def instrs_b0_1 (π : Placement) : InstrsOn Ram Target Target.sig 96 :=
  .last rmap%[(0, 94), (1, 92), (2, 57), (3, 3), (4, 4), (5, 5), (6, 79), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 20) [0xC3] 1 (t_b0 π)

theorem instrs_b0_1_lockstep [Bindings] (π : Placement) (ctx : FnCtx) (cm blockCode : CodeMap) :
    VM.BlockLockstep bareMachine cm (ReachedV bareMachine cm code π ctx (ir π)) blockCode (instrs_b0_1 π) :=
  .last (last_b0 π ctx cm blockCode) (List.cons_ne_nil _ _)

theorem instrs_b0_1_counts (π : Placement) : (instrs_b0_1 π).counts = counts_b0_1 := rfl

theorem instrs_b0_1_block (π : Placement) : (instrs_b0_1 π).block = b0_1 π := rfl

theorem instrs_b0_1_pcs (π : Placement) : (instrs_b0_1 π).addresses =
    (List.range counts_b0_1.length).map fun i => π.pc code (20 + i) :=
  rfl

noncomputable def instrs_b0 (π : Placement) : InstrsOn Ram Target Target.sig Reg.count :=
  .cons (entryMap (live 0)) (π.pc code 0) [0x49, 0x89, 0xD0] (o_b0_0 π)
    (.cons rmap%[(2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1) [0x48, 0x89, 0xFA] (o_b0_1 π)
    (.cons rmap%[(2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 2) [0x40, 0x0F, 0xB6, 0xCE] (o_b0_2 π)
    (.cons rmap%[(1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 3) [0x48, 0xB8, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01] (o_b0_3 π)
    (.cons rmap%[(0, 61), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 4) [0x48, 0x0F, 0xAF, 0xC1] (o_b0_4 π)
    (.cons rmap%[(0, 63), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 5) [0x89, 0xD1] (o_b0_5 π)
    (.cons rmap%[(0, 63), (1, 65), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 6) [0xF7, 0xD9] (o_b0_6 π)
    (.cons rmap%[(0, 63), (1, 67), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 7) [0x83, 0xE1, 0x07] (o_b0_7 π)
    (.cons rmap%[(0, 63), (1, 69), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 8) [0x49, 0x39, 0xC8] (o_b0_8 π)
    (.cons rmap%[(0, 63), (1, 69), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 9) [0x49, 0x0F, 0x42, 0xC8] (o_b0_9 π)
    (.cons rmap%[(0, 63), (1, 73), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 10) [0x49, 0x29, 0xC8] (o_b0_10 π)
    (.cons rmap%[(0, 63), (1, 73), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 75), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 11) [0x4C, 0x89, 0xC6] (o_b0_11 π)
    (.cons rmap%[(0, 63), (1, 73), (2, 57), (3, 3), (4, 4), (5, 5), (6, 77), (7, 7), (8, 75), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 12) [0x48, 0xC1, 0xEE, 0x03] (o_b0_12 π)
    (.cons rmap%[(0, 63), (1, 73), (2, 57), (3, 3), (4, 4), (5, 5), (6, 79), (7, 7), (8, 75), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 13) [0x41, 0x83, 0xE0, 0x07] (o_b0_13 π)
    (.cons rmap%[(0, 63), (1, 73), (2, 57), (3, 3), (4, 4), (5, 5), (6, 79), (7, 7), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 14) [0xF3, 0xAA] (o_b0_14 π)
    (.cons rmap%[(0, 63), (2, 57), (3, 3), (4, 4), (5, 5), (6, 79), (7, 83), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 15) [0x48, 0x89, 0xF1] (o_b0_15 π)
    (.cons rmap%[(0, 63), (1, 85), (2, 57), (3, 3), (4, 4), (5, 5), (6, 79), (7, 83), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 16) [0xF3, 0x48, 0xAB] (o_b0_16 π)
    (.cons rmap%[(0, 63), (2, 57), (3, 3), (4, 4), (5, 5), (6, 79), (7, 87), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 17) [0x4C, 0x89, 0xC1] (o_b0_17 π)
    (.cons rmap%[(0, 63), (1, 89), (2, 57), (3, 3), (4, 4), (5, 5), (6, 79), (7, 87), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 18) [0xF3, 0xAA] (o_b0_18 π)
    (.cons rmap%[(0, 63), (1, 92), (2, 57), (3, 3), (4, 4), (5, 5), (6, 79), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 19) [0x48, 0x89, 0xD0] (o_b0_19 π)
    (instrs_b0_1 π))))))))))))))))))))

theorem instrs_b0_lockstep [inst : Bindings] (hstride : Prelude.UnitStringStride inst) (π : Placement) (ctx : FnCtx) (cm blockCode : CodeMap) :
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
    (.cons (instr_b0_14 hstride π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_15 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_16 hstride π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_17 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_18 hstride π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_19 π cm blockCode) (List.cons_ne_nil _ _)
    (instrs_b0_1_lockstep π ctx cm blockCode))))))))))))))))))))

theorem instrs_b0_counts (π : Placement) : (instrs_b0 π).counts = counts_b0 := by
  rw [show (instrs_b0 π).counts = [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2] ++ (instrs_b0_1 π).counts from rfl, instrs_b0_1_counts]
  rfl

theorem instrs_b0_block (π : Placement) : (instrs_b0 π).block = b0 π := by
  rw [show (instrs_b0 π).block = (o_b0_0 π).append ((o_b0_1 π).append ((o_b0_2 π).append ((o_b0_3 π).append ((o_b0_4 π).append ((o_b0_5 π).append ((o_b0_6 π).append ((o_b0_7 π).append ((o_b0_8 π).append ((o_b0_9 π).append ((o_b0_10 π).append ((o_b0_11 π).append ((o_b0_12 π).append ((o_b0_13 π).append ((o_b0_14 π).append ((o_b0_15 π).append ((o_b0_16 π).append ((o_b0_17 π).append ((o_b0_18 π).append ((o_b0_19 π).append ((instrs_b0_1 π).block)))))))))))))))))))) from rfl, instrs_b0_1_block]
  rfl

theorem instrs_b0_pcs (π : Placement) : (instrs_b0 π).addresses =
    (List.range counts_b0.length).map fun i => π.pc code (0 + i) :=
  Placement.pcs_cons (n := 20) (instrs_b0_1_pcs π) rfl rfl rfl

theorem code_b0 (π : Placement) (cm : CodeMap) (hplaced : code.Placed π cm) :
    ∀ x ∈ codeRange (π.blockAddr code 0) (instrs_b0 π).code, x ∈ cm :=
  hplaced.block_bytes (by kernel_rfl)

theorem block_b0 [inst : Bindings] (hstride : Prelude.UnitStringStride inst) (π : Placement) (ctx : FnCtx) (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.BlockInstrs bareMachine cm code π ctx (ir π) 0 (b0 π) (instrs_b0 π) :=
  ⟨instrs_b0_block π, instrs_b0_counts π, (by kernel_rfl),
    Placement.pcs_counts (instrs_b0_counts π) (instrs_b0_pcs π),
  instrs_b0_lockstep hstride π ctx cm _, code_b0 π cm hplaced⟩

noncomputable def instrs_from0 (π : Placement) : List (InstrsOn Ram Target Target.sig Reg.count) :=
  [instrs_b0 π]

theorem blocks_from0 [inst : Bindings] (hstride : Prelude.UnitStringStride inst) (π : Placement) (ctx : FnCtx) (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.FuncInstrs.Blocks bareMachine cm code π ctx (ir π) 0 (instrs_from0 π) :=
  .cons (by kernel_rfl) (block_b0 hstride π ctx cm hplaced) (.nil (blocks_past π))

noncomputable def funcInstrs [inst : Bindings] (hstride : Prelude.UnitStringStride inst) (π : Placement) (ctx : FnCtx) (_hbelow : π.Below code)
    (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.FuncInstrs bareMachine cm code π ctx (ir π) :=
  .ofBlocks (blocks_from0 hstride π ctx cm hplaced) (by kernel_decide)

end X86Proofs.UserProofs.Memset.Lifted.Fn.memset
