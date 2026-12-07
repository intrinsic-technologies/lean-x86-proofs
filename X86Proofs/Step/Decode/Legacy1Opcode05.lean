import X86Proofs.Step.Decode

/-!
# Opcode `0F 05`: `SYSCALL`

The one place that looks inside lean-x86's opcode-`05` decoder (`Decode_Legacy_1_Opcode_05`) and
its form selection (`Select_Legacy_1_Opcode_05`), architecture rule 5. `05` has no ModRM byte; in
64-bit mode the selection always picks `SYSCALL`, which the decoder runs at `ip + 1`. The dispatch
to this decoder is `decodeLegacy1_run_of_opcode05` (`Step/Escape.lean`); a LinuxUser process's
`syscall` step is `LinuxUserProofs/Instructions/Syscall.lean`.
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type}

/-- In 64-bit mode opcode 05's form selection picks form 1, `SYSCALL`. -/
theorem selectLegacy1Opcode05_run_of_syscall (context : Instruction_Context) :
    Select_Legacy_1_Opcode_05 context true 0 = .ok 1 := by
  simp [Select_Legacy_1_Opcode_05]
  rfl

/-- The opcode-`05` decoder runs `SYSCALL` with `Next_IP = ip + 1`. -/
theorem decodeLegacy1Opcode05_run_of_syscall [Bindings] [X86.Helpers.FRED.Event_Delivery.Binding σ]
    (s : X86.State σ) (ip : BitVec 64) (context : Instruction_Context) (hmode : In64BitMode s)
    (hf : DecoderFeatures s) :
    (Decode_Legacy_1_Opcode_05 ip context).run s =
      (X86.Instructions.SYSCALL (BitVec.add ip 1#64) context).run s := by
  unfold Decode_Legacy_1_Opcode_05
  decoder_select s hmode hf [] (selectLegacy1Opcode05_run_of_syscall context)
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := s) rfl).trans ?_
  exact specM_bind_pure_unit_run _ s

end X86Proofs
