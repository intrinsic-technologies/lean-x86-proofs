import X86Proofs.Step.Sse

/-!
# Opcode `0F 50`: `MOVMSKPS`, `MOVMSKPD`

The one place that looks inside lean-x86's opcode-`50` decoder (`Decode_Legacy_1_Opcode_50`) and its
form selection (`Select_Legacy_1_Opcode_50`), architecture rule 5. In 64-bit mode the selection
picks `MOVMSKPS_GPR32_XMMps` without `66` (with SSE) and `MOVMSKPD_GPR32_XMMpd` after `66` (with
SSE2), for `mod = 3` (`Instructions/Movmskps/Generated/RX`, `Instructions/Movmskpd/Generated/RX`).
For each, a `selectLegacy1Opcode50_run_of_…` lemma gives the form the selection picks, and a
`decodeLegacy1Opcode50_run_of_…` lemma runs the decoder (from the ModRM fetch at `ip + 1`, `ip` the
second opcode byte's address) to the call of that form at `ip + 2`.

The dispatch to this decoder is `decodeLegacy1_run_of_opcode50` (`Step/Escape.lean`).
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ] [Translate_Linear_To_Physical.Semantics σ]

/-- With `mod = 3` and no `66` prefix in 64-bit mode, with SSE: form 1, `MOVMSKPS_GPR32_XMMps`. -/
theorem selectLegacy1Opcode50_run_of_register (context : Instruction_Context)
    (hosz : context.osz_prefix_present = false)
    (d : Bool) (modrm : BitVec 8)
    (hmod : modrm.extractLsb' 6 2 = 3#2) :
    Select_Legacy_1_Opcode_50 context true true d modrm = .ok 1 := by
  simp [Select_Legacy_1_Opcode_50, x86_runtime, pure,
    Except.pure, hmod, hosz, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-50 decoder with no `66` prefix and a register ModRM (`mod = 3`), with SSE reported,
runs `MOVMSKPS_GPR32_XMMps` from the state after the ModRM fetch, at `ip + 2`, with the ModRM
fields. -/
theorem decodeLegacy1Opcode50_run_of_register [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context) (hosz : context.osz_prefix_present = false)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2) (hmode : In64BitMode t)
    (hf : DecoderFeatures t)
    (hsse : Prelude.ReportsCPUFeature Bindings.processor t CPUID_SSE_Encoding true)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_1_Opcode_50 ip context).run s =
      (X86.Instructions.MOVMSKPS_GPR32_XMMps (BitVec.add ip 2#64) context
        (modrm.extractLsb' 6 2) (modrm.extractLsb' 3 3) (modrm.extractLsb' 0 3)).run t := by
  unfold Decode_Legacy_1_Opcode_50
  decode_modrm_form_sse s t ip hfetch hmode hf hsse
    (fun d => selectLegacy1Opcode50_run_of_register context hosz d
      modrm hmod)

/-- With `mod = 3` and a `66` prefix in 64-bit mode, with SSE2: form 2, `MOVMSKPD_GPR32_XMMpd`. -/
theorem selectLegacy1Opcode50_run_of_66_register (context : Instruction_Context)
    (hosz : context.osz_prefix_present = true)
    (c : Bool) (modrm : BitVec 8)
    (hmod : modrm.extractLsb' 6 2 = 3#2) :
    Select_Legacy_1_Opcode_50 context true c true modrm = .ok 2 := by
  simp [Select_Legacy_1_Opcode_50, x86_runtime, pure,
    Except.pure, hmod, hosz, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-50 decoder with a `66` prefix and a register ModRM (`mod = 3`), with SSE2 reported,
runs `MOVMSKPD_GPR32_XMMpd` from the state after the ModRM fetch, at `ip + 2`, with the ModRM
fields. -/
theorem decodeLegacy1Opcode50_run_of_66_register [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context) (hosz : context.osz_prefix_present = true)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2) (hmode : In64BitMode t)
    (hf : DecoderFeatures t)
    (hsse2 : Prelude.ReportsCPUFeature Bindings.processor t CPUID_SSE2_Encoding true)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_1_Opcode_50 ip context).run s =
      (X86.Instructions.MOVMSKPD_GPR32_XMMpd (BitVec.add ip 2#64) context
        (modrm.extractLsb' 6 2) (modrm.extractLsb' 3 3) (modrm.extractLsb' 0 3)).run t := by
  unfold Decode_Legacy_1_Opcode_50
  decode_modrm_form_sse2 s t ip hfetch hmode hf hsse2
    (fun c => selectLegacy1Opcode50_run_of_66_register context hosz c
      modrm hmod)

end X86Proofs
