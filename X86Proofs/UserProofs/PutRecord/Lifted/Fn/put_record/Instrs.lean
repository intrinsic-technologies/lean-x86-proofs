/- Frozen by tools/userproofs/userproofs.py from tools/lift/lift.py's lift (lean-x86-proofs 9f826d776ba8); not regenerated. -/

import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Lift.BareMachine
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Jmp
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.UserProofs.PutRecord.Lifted.Fn.put_record
import X86Proofs.UserProofs.PutRecord.Lifted.Fn.put_record.Env
import X86Proofs.VM.Blocks
import X86Proofs.VM.Instrs
import X86Proofs.VM.Pcrel
import X86Proofs.VM.Placed

namespace X86Proofs.UserProofs.PutRecord.Lifted.Fn.put_record

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM

noncomputable def o_b0_0 (π : Placement) : Ops (OpOn Ram) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 0) (StorePre (π.pc code 0) 3 (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 0) + BitVec.ofNat 64 3)) 8) (movM64R64Effect (π.pc code 0) 2 (.base 7 .none)) (Reg.operands [.gpr 2, .gpr 7] [])) #v[2, 7]
    (.nil)

theorem instr_b0_0 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) bareMachine cm blockCode (entryMap (live 0)) (π.pc code 0)
      [0x48, 0x89, 0x17] (o_b0_0 π)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1) := by
  have f0 : InstrSpec (π.pc code 0) [0x48, 0x89, 0x17] (StorePre (π.pc code 0) 3 (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 0) + BitVec.ofNat 64 3)) 8) (movM64R64Effect (π.pc code 0) 2 (.base 7 .none))
      [.gpr 2, .gpr 7] [] [.rip] :=
    ((movM64R64Effect_footprint (π.pc code 0) 2 (.base 7 .none)).toInstrSpec (mov_m64_r64_effect_step (π.pc code 0) 0x48 (by kernel_decide) 2 (.base 7 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (StorePre.of_addr rfl))
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 1) f0.facts (InstrSpec.runsEffect f0 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b0_1 (π : Placement) : Ops (OpOn Ram) 56 58 :=
  .letOp (n := 56) (.out (π.pc code 1) (addR64Imm8Effect (π.pc code 1) 7 0x8) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 57) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (addR64Imm8Effect (π.pc code 1) 7 0x8) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b0_1 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) bareMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1)
      [0x48, 0x83, 0xC7, 0x08] (o_b0_1 π)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 56), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 2) := by
  have f1 : InstrSpec (π.pc code 1) [0x48, 0x83, 0xC7, 0x08] (fun s => s.RIP = (π.pc code 1)) (addR64Imm8Effect (π.pc code 1) 7 0x8)
      [.gpr 7] [] [.reg 7, .flags, .rip] :=
    ((addR64Imm8Effect_footprint (π.pc code 1) 7 0x8).toInstrSpec (add_r64_imm8_effect_step (π.pc code 1) 0x48 0xc7 0x8 (by kernel_decide) (by kernel_decide) (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 56) (InstrInsideOn.out (n := 56) f1.facts (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 56), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 2) f1.facts (InstrSpec.runsEffect f1 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b0 (π : Placement) : Body Ram 58 :=
  .letOp (n := 58) (.exec (π.pc code 2) (GoesTo (JmpMemPre (π.pc code 2) 6 (.rip (π.rel32 code 0))) (jmpM64Effect (π.pc code 2) 6 (.rip (π.rel32 code 0))) (π.sym "memcpy")) (jmpM64Effect (π.pc code 2) 6 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.fn "memcpy", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 56), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩))

theorem last_b0 [Bindings] (π : Placement) (ctx : FnCtx) (hsigs : env.Sigs ctx) (cm blockCode : CodeMap) :
    InstrLast (n := 58) bareMachine cm blockCode (ReachedV bareMachine cm code π ctx (ir π)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 56), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 2)
      (0xFF :: 0x25 :: immBytes 32 (π.rel32 code 0)) (t_b0 π) := by
  have hsig : ctx.sigOf "memcpy" = ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩ := hsigs.1
  have f2 : InstrSpec (π.pc code 2) (0xFF :: 0x25 :: immBytes 32 (π.rel32 code 0)) (GoesTo (JmpMemPre (π.pc code 2) 6 (.rip (π.rel32 code 0))) (jmpM64Effect (π.pc code 2) 6 (.rip (π.rel32 code 0))) (π.sym "memcpy")) (jmpM64Effect (π.pc code 2) 6 (.rip (π.rel32 code 0)))
      [] [] [.rip] :=
    (VM.InstrSpec.ofBytes (InstrSpec.goesTo ((jmpM64Effect_footprint (π.pc code 2) 6 (.rip (π.rel32 code 0))).toInstrSpec (jmp_m64_effect_step (π.pc code 2) (.rip (π.rel32 code 0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) (JmpMemPre.of_addr rfl)) (π.sym "memcpy")) (by kernel_rfl))
  exact InstrLast.ofInside (n := 58) (VM.InstrLastInside.jmpVia (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 56), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) f2.facts (InstrSpec.runsEffect f2 _) (by kernel_rfl) (by kernel_rfl) (by rw [hsig]; kernel_decide) (by rw [hsig]; kernel_decide))

noncomputable def instrs_b0 (π : Placement) : InstrsOn Ram Target Target.sig Reg.count :=
  .cons (entryMap (live 0)) (π.pc code 0) [0x48, 0x89, 0x17] (o_b0_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1) [0x48, 0x83, 0xC7, 0x08] (o_b0_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 56), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 2) (0xFF :: 0x25 :: immBytes 32 (π.rel32 code 0)) 1 (t_b0 π)))

theorem instrs_b0_lockstep [Bindings] (π : Placement) (ctx : FnCtx) (hsigs : env.Sigs ctx) (cm blockCode : CodeMap) :
    VM.BlockLockstep bareMachine cm (ReachedV bareMachine cm code π ctx (ir π)) blockCode (instrs_b0 π) :=
  .cons (instr_b0_0 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_1 π cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b0 π ctx hsigs cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b0 (π : Placement) (cm : CodeMap) (hplaced : code.Placed π cm) :
    ∀ x ∈ codeRange (π.blockAddr code 0) (instrs_b0 π).code, x ∈ cm :=
  hplaced.block_bytes_rel32 (by kernel_decide) (by kernel_rfl)

theorem block_b0 [Bindings] (π : Placement) (ctx : FnCtx) (hsigs : env.Sigs ctx) (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.BlockInstrs bareMachine cm code π ctx (ir π) 0 (b0 π) (instrs_b0 π) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b0_lockstep π ctx hsigs cm _, code_b0 π cm hplaced⟩

noncomputable def instrs_from0 (π : Placement) : List (InstrsOn Ram Target Target.sig Reg.count) :=
  [instrs_b0 π]

theorem blocks_from0 [Bindings] (π : Placement) (ctx : FnCtx) (hsigs : env.Sigs ctx) (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.FuncInstrs.Blocks bareMachine cm code π ctx (ir π) 0 (instrs_from0 π) :=
  .cons (by kernel_rfl) (block_b0 π ctx hsigs cm hplaced) (.nil (blocks_past π))

noncomputable def funcInstrs [Bindings] (π : Placement) (ctx : FnCtx) (_hbelow : π.Below code)
    (hsigs : env.Sigs ctx) (_hcallees : env.CalleesBelow π)
    (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.FuncInstrs bareMachine cm code π ctx (ir π) :=
  .ofBlocks (blocks_from0 π ctx hsigs cm hplaced) (by kernel_decide)

end X86Proofs.UserProofs.PutRecord.Lifted.Fn.put_record
