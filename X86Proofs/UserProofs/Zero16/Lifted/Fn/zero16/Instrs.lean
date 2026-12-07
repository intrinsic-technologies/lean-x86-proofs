/- Frozen by tools/userproofs/userproofs.py from tools/lift/lift.py's lift (lean-x86-proofs 9f826d776ba8); not regenerated. -/

import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Lift.BareMachine
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.UserProofs.Zero16.Lifted.Fn.zero16
import X86Proofs.UserProofs.Zero16.Lifted.Fn.zero16.Env
import X86Proofs.VM.Blocks
import X86Proofs.VM.Instrs
import X86Proofs.VM.Pcrel
import X86Proofs.VM.Placed

namespace X86Proofs.UserProofs.Zero16.Lifted.Fn.zero16

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM

noncomputable def o_b0_0 (π : Placement) : Ops (OpOn Ram) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 0) (xorR32R32Effect (π.pc code 0) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (xorR32R32Effect (π.pc code 0) 2 6 6) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b0_0 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) bareMachine cm blockCode (entryMap (live 0)) (π.pc code 0)
      [0x31, 0xF6] (o_b0_0 π)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1) := by
  have f0 : InstrSpec (π.pc code 0) [0x31, 0xF6] (fun s => s.RIP = (π.pc code 0)) (xorR32R32Effect (π.pc code 0) 2 6 6)
      [] [] [.reg 6, .flags, .rip] :=
    ((xorR32R32Effect_self_footprint (π.pc code 0) 2 6).toInstrSpec (xor_r32_r32_effect_step (π.pc code 0) 0xf6 (by kernel_decide)) pre_rip)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0.facts (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 1) f0.facts (InstrSpec.runsEffect f0 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_1 (π : Placement) : Ops (OpOn Ram) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1) (movR32Imm32Effect (π.pc code 1) 5 2 0x10) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR32Imm32Effect (π.pc code 1) 5 2 0x10) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b0_1 [Bindings] (π : Placement) (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) bareMachine cm blockCode rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1)
      [0xBA, 0x10, 0x00, 0x00, 0x00] (o_b0_1 π)
      rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 2) := by
  have f1 : InstrSpec (π.pc code 1) [0xBA, 0x10, 0x00, 0x00, 0x00] (fun s => s.RIP = (π.pc code 1)) (movR32Imm32Effect (π.pc code 1) 5 2 0x10)
      [] [] [.reg 2, .rip] :=
    ((movR32Imm32Effect_footprint (π.pc code 1) 5 2 0x10).toInstrSpec (mov_r32_imm32_effect_step (π.pc code 1) 0xba (by kernel_decide) 0x10) pre_rip)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1.facts (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := π.pc code 2) f1.facts (InstrSpec.runsEffect f1 _) (fun _ _ => VM.Placement.add_eq_pc _ _ (by kernel_decide))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b0 (_π : Placement) : Body Ram 59 :=
  .terminate (.br ⟨.fn "memset", RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)

theorem last_b0 [Bindings] (π : Placement) (ctx : FnCtx) (hsigs : env.Sigs ctx) (hcallees : env.CalleesBelow π) (cm blockCode : CodeMap) (hplaced : code.Placed π cm) :
    InstrLast (n := 59) bareMachine cm blockCode (ReachedV bareMachine cm code π ctx (ir π)) rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 2)
      (0xE9 :: immBytes 32 (π.rel32 code 0)) (t_b0 π) := by
  have hsig : ctx.sigOf "memset" = ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩ := hsigs.1
  have htgt : branchTarget (π.pc code 2) 5 ((π.rel32 code 0).signExtend 64) = π.sym "memset" :=
    hplaced.branchTarget_eq_sym (r := 0) rfl (.inr rfl) (by kernel_decide)
  have hlow : (π.sym "memset").toNat < 2 ^ 32 := hcallees.1
  exact VM.InstrLast.jmpFn (n := 59) (RunsEffect.machine (StepEffect.runs (jmp_rel32_effect_step (π.pc code 2) (π.rel32 code 0) (htgt ▸ hlow))) (fun _ _ h => nomatch h) []) (fun _ h => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => htgt)
    (target := π.sym "memset") (by kernel_rfl) (by rw [hsig]; kernel_decide) (by rw [hsig]; kernel_decide)

noncomputable def instrs_b0 (π : Placement) : InstrsOn Ram Target Target.sig Reg.count :=
  .cons (entryMap (live 0)) (π.pc code 0) [0x31, 0xF6] (o_b0_0 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1) [0xBA, 0x10, 0x00, 0x00, 0x00] (o_b0_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 2) (0xE9 :: immBytes 32 (π.rel32 code 0)) 1 (t_b0 π)))

theorem instrs_b0_lockstep [Bindings] (π : Placement) (ctx : FnCtx) (hsigs : env.Sigs ctx) (hcallees : env.CalleesBelow π) (cm blockCode : CodeMap) (hplaced : code.Placed π cm) :
    VM.BlockLockstep bareMachine cm (ReachedV bareMachine cm code π ctx (ir π)) blockCode (instrs_b0 π) :=
  .cons (instr_b0_0 π cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_1 π cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b0 π ctx hsigs hcallees cm blockCode hplaced) (List.cons_ne_nil _ _)))

theorem code_b0 (π : Placement) (cm : CodeMap) (hplaced : code.Placed π cm) :
    ∀ x ∈ codeRange (π.blockAddr code 0) (instrs_b0 π).code, x ∈ cm :=
  hplaced.block_bytes_rel32 (by kernel_decide) (by kernel_rfl)

theorem block_b0 [Bindings] (π : Placement) (ctx : FnCtx) (hsigs : env.Sigs ctx) (hcallees : env.CalleesBelow π) (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.BlockInstrs bareMachine cm code π ctx (ir π) 0 (b0 π) (instrs_b0 π) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b0_lockstep π ctx hsigs hcallees cm _ hplaced, code_b0 π cm hplaced⟩

noncomputable def instrs_from0 (π : Placement) : List (InstrsOn Ram Target Target.sig Reg.count) :=
  [instrs_b0 π]

theorem blocks_from0 [Bindings] (π : Placement) (ctx : FnCtx) (hsigs : env.Sigs ctx) (hcallees : env.CalleesBelow π) (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.FuncInstrs.Blocks bareMachine cm code π ctx (ir π) 0 (instrs_from0 π) :=
  .cons (by kernel_rfl) (block_b0 π ctx hsigs hcallees cm hplaced) (.nil (blocks_past π))

noncomputable def funcInstrs [Bindings] (π : Placement) (ctx : FnCtx) (_hbelow : π.Below code)
    (hsigs : env.Sigs ctx) (hcallees : env.CalleesBelow π)
    (cm : CodeMap) (hplaced : code.Placed π cm) :
    VM.FuncInstrs bareMachine cm code π ctx (ir π) :=
  .ofBlocks (blocks_from0 π ctx hsigs hcallees cm hplaced) (by kernel_decide)

end X86Proofs.UserProofs.Zero16.Lifted.Fn.zero16
