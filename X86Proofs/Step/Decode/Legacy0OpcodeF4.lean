import X86Proofs.Step.Decode

/-!
# Opcode `F4`: `HLT`

The one place that looks inside lean-x86's opcode-`F4` decoder (`Decode_Legacy_0_Opcode_F4`) and
its form selection (`Select_Legacy_0_Opcode_F4`), architecture rule 5. `F4` has no ModRM byte; in
64-bit mode the selection always picks `HLT`, which the decoder runs at `ip + 1`. The dispatch to
this decoder is `decodeLegacy0_run_of_opcodeF4` (`Step/Decode/Legacy0.lean`); a LinuxUser
process's `hlt` step is `LinuxUserProofs/Instructions/Hlt.lean`.
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type}

/-- In 64-bit mode opcode F4's form selection picks form 1, `HLT`. -/
theorem selectLegacy0OpcodeF4_run_of_hlt (context : Instruction_Context) :
    Select_Legacy_0_Opcode_F4 context true 0 = .ok 1 := by
  simp [Select_Legacy_0_Opcode_F4]
  rfl

/-- The opcode-`F4` decoder runs `HLT` with `Next_IP = ip + 1`. -/
theorem decodeLegacy0OpcodeF4_run_of_hlt [Bindings] [VM_Exit.Binding σ]
    [VM_Exec_Controls1.Binding σ] (s : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context) (hmode : In64BitMode s) (hf : DecoderFeatures s) :
    (Decode_Legacy_0_Opcode_F4 ip context).run s =
      (X86.Instructions.HLT (BitVec.add ip 1#64) context).run s := by
  unfold Decode_Legacy_0_Opcode_F4
  decoder_select s hmode hf [] (selectLegacy0OpcodeF4_run_of_hlt context)
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := s) rfl).trans ?_
  exact specM_bind_pure_unit_run _ s

end X86Proofs
