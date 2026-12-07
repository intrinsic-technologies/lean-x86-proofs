/- Frozen by tools/userproofs/userproofs.py from tools/lift/lift.py's lift (lean-x86-proofs ecb9714ca128); not regenerated. -/

import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Lift.BareMachine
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
import X86Proofs.UserProofs.Memcpy.Lifted.Fn.memcpy
import X86Proofs.VM.Blocks
import X86Proofs.VM.Instrs
import X86Proofs.VM.Placed

namespace X86Proofs.UserProofs.Memcpy.Lifted.Fn.memcpy

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM

private theorem spec_F3A4 [inst : Bindings] (hstride : Prelude.UnitStringStride inst) (p : BitVec 64) :
    InstrSpec p [0xF3, 0xA4] (RepPre p (RepMovsbPre p)) (repMovsbEffect p)
      [.gpr 6, .gpr 7, .gpr 1, .df] [] [.reg 6, .reg 7, .reg 1, .rip] :=
  ((repMovsbEffect_footprint p).toInstrSpecOfRuns (rep_movsb_runs hstride p) (RepMovsOk.of_stateOf RepMovsbPre.iff (by lift_reads) (by lift_reads) (by lift_reads) (by lift_reads)))

private theorem spec_4889D1 [Bindings] (p : BitVec 64) :
    InstrSpec p [0x48, 0x89, 0xD1] (fun s => s.RIP = p) (movR64R64Effect p 1 2)
      [.gpr 2] [] [.reg 1, .rip] :=
  ((movR64R64Effect_footprint p 1 2).toInstrSpec (mov_r64_r64_effect_step p 0x48 0xd1 (by kernel_decide) (by kernel_decide)) pre_rip)

noncomputable def o_b0_0 (π : Placement) : Ops (OpOn Ram) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 0) (movR64R64Effect (π.pc code 0) 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (movR64R64Effect (π.pc code 0) 0 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b0_0 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) bareMachine cm blockCode (entryMap (live 0)) (π.pc code 0)
      [0x48, 0x89, 0xF8] (o_b0_0 π)
      rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1) := by
  have f0 : InstrSpec (π.pc code 0) [0x48, 0x89, 0xF8] (fun s => s.RIP = (π.pc code 0)) (movR64R64Effect (π.pc code 0) 0 7)
      [.gpr 7] [] [.reg 0, .rip] :=
    ((movR64R64Effect_footprint (π.pc code 0) 0 7).toInstrSpec (mov_r64_r64_effect_step (π.pc code 0) 0x48 0xf8 (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0.facts (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 1) f0.facts (InstrSpec.runsEffect f0 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_1 (π : Placement) : Ops (OpOn Ram) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1) (movR32R32Effect (π.pc code 1) 3 8 0) (EffectPart.reads (.reg (.gpr 8)) [.gpr 0] []) (.reg (.gpr 8))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR32R32Effect (π.pc code 1) 3 8 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b0_1 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) bareMachine cm blockCode rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1)
      [0x41, 0x89, 0xC0] (o_b0_1 π)
      rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 2) := by
  have f1 : InstrSpec (π.pc code 1) [0x41, 0x89, 0xC0] (fun s => s.RIP = (π.pc code 1)) (movR32R32Effect (π.pc code 1) 3 8 0)
      [.gpr 0] [] [.reg 8, .rip] :=
    ((movR32R32Effect_footprint (π.pc code 1) 3 8 0).toInstrSpec (mov_r32_r32_rex_effect_step (π.pc code 1) 0x41 0xc0 (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1.facts (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 2) f1.facts (InstrSpec.runsEffect f1 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_2 (π : Placement) : Ops (OpOn Ram) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 2) (negR32Effect (π.pc code 2) 3 8) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (negR32Effect (π.pc code 2) 3 8) (Reg.operands [.gpr 8] [])) #v[57]
    (.nil))

theorem instr_b0_2 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) bareMachine cm blockCode rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 2)
      [0x41, 0xF7, 0xD8] (o_b0_2 π)
      rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 3) := by
  have f2 : InstrSpec (π.pc code 2) [0x41, 0xF7, 0xD8] (fun s => s.RIP = (π.pc code 2)) (negR32Effect (π.pc code 2) 3 8)
      [.gpr 8] [] [.reg 8, .flags, .rip] :=
    ((negR32Effect_footprint (π.pc code 2) 3 8).toInstrSpec (neg_r32_rex_effect_step (π.pc code 2) 0x41 0xd8 (by kernel_decide) (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2.facts (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 3) f2.facts (InstrSpec.runsEffect f2 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_3 (π : Placement) : Ops (OpOn Ram) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 3) (andR32Imm8Effect (π.pc code 3) 4 8 0x7) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (andR32Imm8Effect (π.pc code 3) 4 8 0x7) (Reg.operands [.gpr 8] [])) #v[59]
    (.nil))

theorem instr_b0_3 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) bareMachine cm blockCode rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 3)
      [0x41, 0x83, 0xE0, 0x07] (o_b0_3 π)
      rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 4) := by
  have f3 : InstrSpec (π.pc code 3) [0x41, 0x83, 0xE0, 0x07] (fun s => s.RIP = (π.pc code 3)) (andR32Imm8Effect (π.pc code 3) 4 8 0x7)
      [.gpr 8] [] [.reg 8, .flags, .rip] :=
    ((andR32Imm8Effect_footprint (π.pc code 3) 4 8 0x7).toInstrSpec (and_r32_imm8_rex_effect_step (π.pc code 3) 0x41 0xe0 0x7 (by kernel_decide) (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3.facts (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 4) f3.facts (InstrSpec.runsEffect f3 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_4 (π : Placement) : Ops (OpOn Ram) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 4) (cmpR64R64Effect (π.pc code 4) 2 8) (EffectPart.reads (.flag .CF) [.gpr 2, .gpr 8] []) (.flag .CF)) #v[2, 61]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (cmpR64R64Effect (π.pc code 4) 2 8) (Reg.operands [.gpr 2, .gpr 8] [])) #v[2, 61]
    (.nil))

theorem instr_b0_4 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) bareMachine cm blockCode rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 4)
      [0x4C, 0x39, 0xC2] (o_b0_4 π)
      rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 5) := by
  have f4 : InstrSpec (π.pc code 4) [0x4C, 0x39, 0xC2] (fun s => s.RIP = (π.pc code 4)) (cmpR64R64Effect (π.pc code 4) 2 8)
      [.gpr 2, .gpr 8] [] [.flags, .rip] :=
    ((cmpR64R64Effect_footprint (π.pc code 4) 2 8).toInstrSpec (cmp_r64_r64_effect_step (π.pc code 4) 0x4c 0xc2 (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4.facts (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 5) f4.facts (InstrSpec.runsEffect f4 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_5 (π : Placement) : Ops (OpOn Ram) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 5) (atFlags (condHolds 2) (cmovR64R64Effect (π.pc code 5) 4 8 2)) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF]) (.reg (.gpr 8))) #v[61, 2, 63]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (atFlags (condHolds 2) (cmovR64R64Effect (π.pc code 5) 4 8 2)) (Reg.operands [.gpr 8, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF])) #v[61, 2, 63]
    (.nil))

theorem instr_b0_5 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) bareMachine cm blockCode rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 5)
      [0x4C, 0x0F, 0x42, 0xC2] (o_b0_5 π)
      rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 6) := by
  have f5 : InstrSpec (π.pc code 5) [0x4C, 0x0F, 0x42, 0xC2] (fun s => s.RIP = (π.pc code 5)) (atFlags (condHolds 2) (cmovR64R64Effect (π.pc code 5) 4 8 2))
      [.gpr 8, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF] [.reg 8, .rip] :=
    ((cmovR64R64Effect_footprint (π.pc code 5) 4 8 2 2).toInstrSpec (StepEffect.atFlags fun c => (cmov_r64_r64_effect_step (π.pc code 5) 2 0x4c (by kernel_decide) 0xc2 (by kernel_decide) c)) pre_rip)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5.facts (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 6) f5.facts (InstrSpec.runsEffect f5 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_6 (π : Placement) : Ops (OpOn Ram) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 6) (movR64R64Effect (π.pc code 6) 1 8) (EffectPart.reads (.reg (.gpr 1)) [.gpr 8] []) (.reg (.gpr 1))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR64R64Effect (π.pc code 6) 1 8) (Reg.operands [.gpr 8] [])) #v[65]
    (.nil))

theorem instr_b0_6 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) bareMachine cm blockCode rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 6)
      [0x4C, 0x89, 0xC1] (o_b0_6 π)
      rmap%[(0, 55), (1, 67), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 7) := by
  have f6 : InstrSpec (π.pc code 6) [0x4C, 0x89, 0xC1] (fun s => s.RIP = (π.pc code 6)) (movR64R64Effect (π.pc code 6) 1 8)
      [.gpr 8] [] [.reg 1, .rip] :=
    ((movR64R64Effect_footprint (π.pc code 6) 1 8).toInstrSpec (mov_r64_r64_effect_step (π.pc code 6) 0x4c 0xc1 (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6.facts (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 55), (1, 67), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 7) f6.facts (InstrSpec.runsEffect f6 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_7 (π : Placement) : Ops (OpOn Ram) 69 72 :=
  .letOp (n := 69) (.out (π.pc code 7) (repMovsbEffect (π.pc code 7)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 6))) #v[6, 7, 67, 22]
    (.letOp (n := 70) (.out (π.pc code 7) (repMovsbEffect (π.pc code 7)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 6, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 7))) #v[6, 7, 67, 22]
    (.letOp (n := 71) (.exec (π.pc code 7) (RepPre (π.pc code 7) (RepMovsbPre (π.pc code 7))) (repMovsbEffect (π.pc code 7)) (Reg.operands [.gpr 6, .gpr 7, .gpr 1, .df] [])) #v[6, 7, 67, 22]
    (.nil)))

theorem instr_b0_7 [inst : Bindings] (hstride : Prelude.UnitStringStride inst) (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) bareMachine cm blockCode rmap%[(0, 55), (1, 67), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 7)
      [0xF3, 0xA4] (o_b0_7 π)
      rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 69), (7, 70), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 8) := by
  have f7 := spec_F3A4 hstride (π.pc code 7)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7.facts (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 70) f7.facts (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 71) (ρ' := rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 69), (7, 70), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 8) f7.facts (InstrSpec.runsEffect f7 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_8 (π : Placement) : Ops (OpOn Ram) 72 74 :=
  .letOp (n := 72) (.out (π.pc code 8) (subR64R64Effect (π.pc code 8) 2 8) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 8] []) (.reg (.gpr 2))) #v[2, 65]
    (.letOp (n := 73) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (subR64R64Effect (π.pc code 8) 2 8) (Reg.operands [.gpr 2, .gpr 8] [])) #v[2, 65]
    (.nil))

theorem instr_b0_8 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 72) bareMachine cm blockCode rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 69), (7, 70), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 8)
      [0x4C, 0x29, 0xC2] (o_b0_8 π)
      rmap%[(0, 55), (2, 72), (3, 3), (4, 4), (5, 5), (6, 69), (7, 70), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 9) := by
  have f8 : InstrSpec (π.pc code 8) [0x4C, 0x29, 0xC2] (fun s => s.RIP = (π.pc code 8)) (subR64R64Effect (π.pc code 8) 2 8)
      [.gpr 2, .gpr 8] [] [.reg 2, .flags, .rip] :=
    ((subR64R64Effect_footprint (π.pc code 8) 2 8).toInstrSpec (sub_r64_r64_effect_step (π.pc code 8) 0x4c 0xc2 (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 72) (InstrInsideOn.out (n := 72) f8.facts (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 73) (ρ' := rmap%[(0, 55), (2, 72), (3, 3), (4, 4), (5, 5), (6, 69), (7, 70), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 9) f8.facts (InstrSpec.runsEffect f8 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_9 (π : Placement) : Ops (OpOn Ram) 74 76 :=
  .letOp (n := 74) (.out (π.pc code 9) (movR64R64Effect (π.pc code 9) 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[72]
    (.letOp (n := 75) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (movR64R64Effect (π.pc code 9) 1 2) (Reg.operands [.gpr 2] [])) #v[72]
    (.nil))

theorem instr_b0_9 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 74) bareMachine cm blockCode rmap%[(0, 55), (2, 72), (3, 3), (4, 4), (5, 5), (6, 69), (7, 70), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 9)
      [0x48, 0x89, 0xD1] (o_b0_9 π)
      rmap%[(0, 55), (1, 74), (2, 72), (3, 3), (4, 4), (5, 5), (6, 69), (7, 70), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 10) := by
  have f9 := spec_4889D1 (π.pc code 9)
  refine InstrStepOn.ofInside (n := 74) (InstrInsideOn.out (n := 74) f9.facts (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 75) (ρ' := rmap%[(0, 55), (1, 74), (2, 72), (3, 3), (4, 4), (5, 5), (6, 69), (7, 70), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 10) f9.facts (InstrSpec.runsEffect f9 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_10 (π : Placement) : Ops (OpOn Ram) 76 78 :=
  .letOp (n := 76) (.out (π.pc code 10) (shrR64Effect (π.pc code 10) 4 1 3) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 1))) #v[74]
    (.letOp (n := 77) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (shrR64Effect (π.pc code 10) 4 1 3) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[74]
    (.nil))

theorem instr_b0_10 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 76) bareMachine cm blockCode rmap%[(0, 55), (1, 74), (2, 72), (3, 3), (4, 4), (5, 5), (6, 69), (7, 70), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 10)
      [0x48, 0xC1, 0xE9, 0x03] (o_b0_10 π)
      rmap%[(0, 55), (1, 76), (2, 72), (3, 3), (4, 4), (5, 5), (6, 69), (7, 70), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 11) := by
  have f10 : InstrSpec (π.pc code 10) [0x48, 0xC1, 0xE9, 0x03] (fun s => s.RIP = (π.pc code 10)) (shrR64Effect (π.pc code 10) 4 1 3)
      [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 1, .flags, .rip] :=
    ((shrR64Effect_footprint (π.pc code 10) 4 1 3).toInstrSpec (shr_r64_imm8_effect_step (π.pc code 10) 0x48 0xe9 0x3 (by kernel_decide) (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 76) (InstrInsideOn.out (n := 76) f10.facts (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 77) (ρ' := rmap%[(0, 55), (1, 76), (2, 72), (3, 3), (4, 4), (5, 5), (6, 69), (7, 70), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 11) f10.facts (InstrSpec.runsEffect f10 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_11 (π : Placement) : Ops (OpOn Ram) 78 81 :=
  .letOp (n := 78) (.out (π.pc code 11) (repMovsqEffect (π.pc code 11)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 6))) #v[69, 70, 76, 22]
    (.letOp (n := 79) (.out (π.pc code 11) (repMovsqEffect (π.pc code 11)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 6, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 7))) #v[69, 70, 76, 22]
    (.letOp (n := 80) (.exec (π.pc code 11) (RepPre (π.pc code 11) (RepMovsqPre (π.pc code 11))) (repMovsqEffect (π.pc code 11)) (Reg.operands [.gpr 6, .gpr 7, .gpr 1, .df] [])) #v[69, 70, 76, 22]
    (.nil)))

theorem instr_b0_11 [inst : Bindings] (hstride : Prelude.UnitStringStride inst) (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 78) bareMachine cm blockCode rmap%[(0, 55), (1, 76), (2, 72), (3, 3), (4, 4), (5, 5), (6, 69), (7, 70), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 11)
      [0xF3, 0x48, 0xA5] (o_b0_11 π)
      rmap%[(0, 55), (2, 72), (3, 3), (4, 4), (5, 5), (6, 78), (7, 79), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 12) := by
  have f11 : InstrSpec (π.pc code 11) [0xF3, 0x48, 0xA5] (RepPre (π.pc code 11) (RepMovsqPre (π.pc code 11))) (repMovsqEffect (π.pc code 11))
      [.gpr 6, .gpr 7, .gpr 1, .df] [] [.reg 6, .reg 7, .reg 1, .rip] :=
    ((repMovsqEffect_footprint (π.pc code 11)).toInstrSpecOfRuns (rep_movsq_runs hstride (π.pc code 11) 0x48 (by kernel_decide)) (RepMovsOk.of_stateOf RepMovsqPre.iff (by lift_reads) (by lift_reads) (by lift_reads) (by lift_reads)))
  refine InstrStepOn.ofInside (n := 78) (InstrInsideOn.out (n := 78) f11.facts (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 79) f11.facts (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 80) (ρ' := rmap%[(0, 55), (2, 72), (3, 3), (4, 4), (5, 5), (6, 78), (7, 79), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 12) f11.facts (InstrSpec.runsEffect f11 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_12 (π : Placement) : Ops (OpOn Ram) 81 83 :=
  .letOp (n := 81) (.out (π.pc code 12) (andR32Imm8Effect (π.pc code 12) 3 2 0x7) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[72]
    (.letOp (n := 82) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (andR32Imm8Effect (π.pc code 12) 3 2 0x7) (Reg.operands [.gpr 2] [])) #v[72]
    (.nil))

theorem instr_b0_12 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 81) bareMachine cm blockCode rmap%[(0, 55), (2, 72), (3, 3), (4, 4), (5, 5), (6, 78), (7, 79), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 12)
      [0x83, 0xE2, 0x07] (o_b0_12 π)
      rmap%[(0, 55), (2, 81), (3, 3), (4, 4), (5, 5), (6, 78), (7, 79), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 13) := by
  have f12 : InstrSpec (π.pc code 12) [0x83, 0xE2, 0x07] (fun s => s.RIP = (π.pc code 12)) (andR32Imm8Effect (π.pc code 12) 3 2 0x7)
      [.gpr 2] [] [.reg 2, .flags, .rip] :=
    ((andR32Imm8Effect_footprint (π.pc code 12) 3 2 0x7).toInstrSpec (and_r32_imm8_effect_step (π.pc code 12) 0xe2 0x7 (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 81) (InstrInsideOn.out (n := 81) f12.facts (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 82) (ρ' := rmap%[(0, 55), (2, 81), (3, 3), (4, 4), (5, 5), (6, 78), (7, 79), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 13) f12.facts (InstrSpec.runsEffect f12 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_13 (π : Placement) : Ops (OpOn Ram) 83 85 :=
  .letOp (n := 83) (.out (π.pc code 13) (movR64R64Effect (π.pc code 13) 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[81]
    (.letOp (n := 84) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (movR64R64Effect (π.pc code 13) 1 2) (Reg.operands [.gpr 2] [])) #v[81]
    (.nil))

theorem instr_b0_13 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 83) bareMachine cm blockCode rmap%[(0, 55), (2, 81), (3, 3), (4, 4), (5, 5), (6, 78), (7, 79), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 13)
      [0x48, 0x89, 0xD1] (o_b0_13 π)
      rmap%[(0, 55), (1, 83), (2, 81), (3, 3), (4, 4), (5, 5), (6, 78), (7, 79), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 14) := by
  have f13 := spec_4889D1 (π.pc code 13)
  refine InstrStepOn.ofInside (n := 83) (InstrInsideOn.out (n := 83) f13.facts (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 84) (ρ' := rmap%[(0, 55), (1, 83), (2, 81), (3, 3), (4, 4), (5, 5), (6, 78), (7, 79), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 14) f13.facts (InstrSpec.runsEffect f13 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_14 (π : Placement) : Ops (OpOn Ram) 85 89 :=
  .letOp (n := 85) (.out (π.pc code 14) (repMovsbEffect (π.pc code 14)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 6))) #v[78, 79, 83, 22]
    (.letOp (n := 86) (.out (π.pc code 14) (repMovsbEffect (π.pc code 14)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 6, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 7))) #v[78, 79, 83, 22]
    (.letOp (n := 87) (.out (π.pc code 14) (repMovsbEffect (π.pc code 14)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 1))) #v[78, 79, 83, 22]
    (.letOp (n := 88) (.exec (π.pc code 14) (RepPre (π.pc code 14) (RepMovsbPre (π.pc code 14))) (repMovsbEffect (π.pc code 14)) (Reg.operands [.gpr 6, .gpr 7, .gpr 1, .df] [])) #v[78, 79, 83, 22]
    (.nil))))

theorem instr_b0_14 [inst : Bindings] (hstride : Prelude.UnitStringStride inst) (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 85) bareMachine cm blockCode rmap%[(0, 55), (1, 83), (2, 81), (3, 3), (4, 4), (5, 5), (6, 78), (7, 79), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 14)
      [0xF3, 0xA4] (o_b0_14 π)
      rmap%[(0, 55), (1, 87), (2, 81), (3, 3), (4, 4), (5, 5), (6, 85), (7, 86), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 15) := by
  have f14 := spec_F3A4 hstride (π.pc code 14)
  refine InstrStepOn.ofInside (n := 85) (InstrInsideOn.out (n := 85) f14.facts (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 86) f14.facts (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 87) f14.facts (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 88) (ρ' := rmap%[(0, 55), (1, 87), (2, 81), (3, 3), (4, 4), (5, 5), (6, 85), (7, 86), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 15) f14.facts (InstrSpec.runsEffect f14 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b0 (π : Placement) : Body Ram 89 :=
  .letOp (n := 89) (.out (π.pc code 15) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 90) (.out (π.pc code 15) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 91) (.exec (π.pc code 15) (RetPre (π.pc code 15)) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 87), (2, 81), (3, 3), (4, 90), (5, 5), (6, 85), (7, 86), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 92) (some ⟨89, by decide⟩)))))

theorem last_b0 [Bindings] (π : Placement) (ctx : FnCtx) (cm blockCode : CodeMap) :
    InstrLast (n := 89) bareMachine cm blockCode (ReachedV bareMachine cm code π ctx (ir π)) rmap%[(0, 55), (1, 87), (2, 81), (3, 3), (4, 4), (5, 5), (6, 85), (7, 86), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 15)
      [0xC3] (t_b0 π) := by
  have f15 : InstrSpec (π.pc code 15) [0xC3] (RetPre (π.pc code 15)) (retEffect)
      [.gpr 4] [] [.reg 4, .rip] :=
    ((retEffect_footprint (π.pc code 15)).toInstrSpec (ret_effect_step (π.pc code 15)) (RetPre.of_stateOf (by lift_reads)))
  refine InstrLast.ofInside (n := 89) (InstrLastInside.out (n := 89) f15.facts (.target) trivial (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrLastInside.out (n := 90) f15.facts (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact VM.InstrLastInside.ret (n := 91) (ρ' := rmap%[(0, 55), (1, 87), (2, 81), (3, 3), (4, 90), (5, 5), (6, 85), (7, 86), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) f15.facts (InstrSpec.runsEffect f15 _) (by kernel_decide) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def instrs_b0 (π : Placement) : InstrsOn Ram Target Target.sig Reg.count :=
  .cons (entryMap (live 0)) (π.pc code 0) [0x48, 0x89, 0xF8] (o_b0_0 π)
    (.cons rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1) [0x41, 0x89, 0xC0] (o_b0_1 π)
    (.cons rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 2) [0x41, 0xF7, 0xD8] (o_b0_2 π)
    (.cons rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 3) [0x41, 0x83, 0xE0, 0x07] (o_b0_3 π)
    (.cons rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 4) [0x4C, 0x39, 0xC2] (o_b0_4 π)
    (.cons rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 5) [0x4C, 0x0F, 0x42, 0xC2] (o_b0_5 π)
    (.cons rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 6) [0x4C, 0x89, 0xC1] (o_b0_6 π)
    (.cons rmap%[(0, 55), (1, 67), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 7) [0xF3, 0xA4] (o_b0_7 π)
    (.cons rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 69), (7, 70), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 8) [0x4C, 0x29, 0xC2] (o_b0_8 π)
    (.cons rmap%[(0, 55), (2, 72), (3, 3), (4, 4), (5, 5), (6, 69), (7, 70), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 9) [0x48, 0x89, 0xD1] (o_b0_9 π)
    (.cons rmap%[(0, 55), (1, 74), (2, 72), (3, 3), (4, 4), (5, 5), (6, 69), (7, 70), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 10) [0x48, 0xC1, 0xE9, 0x03] (o_b0_10 π)
    (.cons rmap%[(0, 55), (1, 76), (2, 72), (3, 3), (4, 4), (5, 5), (6, 69), (7, 70), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 11) [0xF3, 0x48, 0xA5] (o_b0_11 π)
    (.cons rmap%[(0, 55), (2, 72), (3, 3), (4, 4), (5, 5), (6, 78), (7, 79), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 12) [0x83, 0xE2, 0x07] (o_b0_12 π)
    (.cons rmap%[(0, 55), (2, 81), (3, 3), (4, 4), (5, 5), (6, 78), (7, 79), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 13) [0x48, 0x89, 0xD1] (o_b0_13 π)
    (.cons rmap%[(0, 55), (1, 83), (2, 81), (3, 3), (4, 4), (5, 5), (6, 78), (7, 79), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 14) [0xF3, 0xA4] (o_b0_14 π)
    (.last rmap%[(0, 55), (1, 87), (2, 81), (3, 3), (4, 4), (5, 5), (6, 85), (7, 86), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 15) [0xC3] 1 (t_b0 π))))))))))))))))

theorem instrs_b0_lockstep [inst : Bindings] (hstride : Prelude.UnitStringStride inst) (π : Placement) (ctx : FnCtx) (cm blockCode : CodeMap) :
    VM.BlockLockstep bareMachine cm (ReachedV bareMachine cm code π ctx (ir π)) blockCode (instrs_b0 π) :=
  .cons (instr_b0_0 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_1 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_2 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_3 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_4 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_5 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_6 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_7 hstride π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_8 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_9 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_10 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_11 hstride π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_12 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_13 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_14 hstride π cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b0 π ctx cm blockCode) (List.cons_ne_nil _ _))))))))))))))))

theorem code_b0 (π : Placement) (cm : CodeMap) (hplaced : code.Placed π cm) :
    ∀ x ∈ codeRange (π.blockAddr code 0) (instrs_b0 π).code, x ∈ cm :=
  hplaced.block_bytes (by kernel_rfl)

theorem block_b0 [inst : Bindings] (hstride : Prelude.UnitStringStride inst) (π : Placement) (ctx : FnCtx) (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.BlockInstrs bareMachine cm code π ctx (ir π) 0 (b0 π) (instrs_b0 π) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b0_lockstep hstride π ctx cm _, code_b0 π cm hplaced⟩

noncomputable def instrs_from0 (π : Placement) : List (InstrsOn Ram Target Target.sig Reg.count) :=
  [instrs_b0 π]

theorem blocks_from0 [inst : Bindings] (hstride : Prelude.UnitStringStride inst) (π : Placement) (ctx : FnCtx) (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.FuncInstrs.Blocks bareMachine cm code π ctx (ir π) 0 (instrs_from0 π) :=
  .cons (by kernel_rfl) (block_b0 hstride π ctx cm hplaced) (.nil (blocks_past π))

noncomputable def funcInstrs [inst : Bindings] (hstride : Prelude.UnitStringStride inst) (π : Placement) (ctx : FnCtx) (_hbelow : π.Below code)
    (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.FuncInstrs bareMachine cm code π ctx (ir π) :=
  .ofBlocks (blocks_from0 hstride π ctx cm hplaced) (by kernel_decide)

end X86Proofs.UserProofs.Memcpy.Lifted.Fn.memcpy
