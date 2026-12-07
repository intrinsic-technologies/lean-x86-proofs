import X86Proofs.Step.Decode

/-!
# Opcode `0F A2`: `CPUID`

The one place that looks inside lean-x86's opcode-`A2` decoder (`Decode_Legacy_1_Opcode_A2`) and
its form selection (`Select_Legacy_1_Opcode_A2`), architecture rule 5. `A2` has no ModRM byte; in
64-bit mode the selection always picks `CPUID` (`Instructions/Cpuid`), which the decoder runs at
`ip + 1`. The dispatch to this decoder is `decodeLegacy1_run_of_opcodeA2` (`Step/Escape.lean`).
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ] [Translate_Linear_To_Physical.Semantics σ]

/-- In 64-bit mode opcode A2's form selection picks form 1, `CPUID`. -/
theorem selectLegacy1OpcodeA2_run_of_cpuid (context : Instruction_Context) :
    Select_Legacy_1_Opcode_A2 context true 0 = .ok 1 := by
  simp [Select_Legacy_1_Opcode_A2]
  rfl

omit [PhysicalMemory σ] [Translate_Linear_To_Physical.Semantics σ] in
/-- The opcode-`A2` decoder runs `CPUID` with `Next_IP = ip + 1`. -/
theorem decodeLegacy1OpcodeA2_run_of_cpuid [Bindings] (s : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context) (hmode : In64BitMode s) (hf : DecoderFeatures s) :
    (Decode_Legacy_1_Opcode_A2 ip context).run s =
      (X86.Instructions.CPUID (BitVec.add ip 1#64) context).run s := by
  unfold Decode_Legacy_1_Opcode_A2
  decoder_select s hmode hf [] (selectLegacy1OpcodeA2_run_of_cpuid context)
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := s) rfl).trans ?_
  exact specM_bind_pure_unit_run _ s

end X86Proofs
