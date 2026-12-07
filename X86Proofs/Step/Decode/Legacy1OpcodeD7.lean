import X86Proofs.Step.Mmx

/-!
# Opcode `0F D7`: `PMOVMSKB`

The one place that looks inside lean-x86's opcode-`D7` decoder (`Decode_Legacy_1_Opcode_D7`) and its
form selection (`Select_Legacy_1_Opcode_D7`), architecture rule 5. In 64-bit mode the selection
picks `PMOVMSKB_GPR32_XMMdq` after `66`, for `mod = 3`, with SSE2
(`Instructions/Pmovmskb/Generated/RX`). Without `66`, with SSE, it picks the MMX form
`PMOVMSKB_GPR32_MMXq` (`Instructions/Pmovmskb/Generated/RM`). For each, a
`selectLegacy1OpcodeD7_run_of_…` lemma gives the form the selection picks, and a
`decodeLegacy1OpcodeD7_run_of_…` lemma runs the decoder (from the ModRM fetch at `ip + 1`, `ip` the
second opcode byte's address) to the call of that form at `ip + 2`.

The dispatch to this decoder is `decodeLegacy1_run_of_opcodeD7` (`Step/Escape.lean`).
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ] [Translate_Linear_To_Physical.Semantics σ]

/-- With `mod = 3` and a `66` prefix in 64-bit mode, with SSE2: form 2, `PMOVMSKB_GPR32_XMMdq`. -/
theorem selectLegacy1OpcodeD7_run_of_66_register (context : Instruction_Context)
    (hosz : context.osz_prefix_present = true)
    (c : Bool) (modrm : BitVec 8)
    (hmod : modrm.extractLsb' 6 2 = 3#2) :
    Select_Legacy_1_Opcode_D7 context true c true modrm = .ok 2 := by
  simp [Select_Legacy_1_Opcode_D7, x86_runtime, pure,
    Except.pure, hmod, hosz, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-D7 decoder with a `66` prefix and a register ModRM (`mod = 3`), with SSE2 reported,
runs `PMOVMSKB_GPR32_XMMdq` from the state after the ModRM fetch, at `ip + 2`, with the ModRM
fields. -/
theorem decodeLegacy1OpcodeD7_run_of_66_register [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context) (hosz : context.osz_prefix_present = true)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2) (hmode : In64BitMode t)
    (hf : DecoderFeatures t)
    (hsse2 : Prelude.ReportsCPUFeature Bindings.processor t CPUID_SSE2_Encoding true)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_1_Opcode_D7 ip context).run s =
      (X86.Instructions.PMOVMSKB_GPR32_XMMdq (BitVec.add ip 2#64) context
        (modrm.extractLsb' 6 2) (modrm.extractLsb' 3 3) (modrm.extractLsb' 0 3)).run t := by
  unfold Decode_Legacy_1_Opcode_D7
  decode_modrm_form_sse2 s t ip hfetch hmode hf hsse2
    (fun c => selectLegacy1OpcodeD7_run_of_66_register context hosz c
      modrm hmod)

/-- With `mod = 3` and no `66` prefix in 64-bit mode, with SSE: form 1, `PMOVMSKB_GPR32_MMXq`. -/
theorem selectLegacy1OpcodeD7_run_of_mmx_register (context : Instruction_Context)
    (hosz : context.osz_prefix_present = false)
    (d : Bool) (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2) :
    Select_Legacy_1_Opcode_D7 context true true d modrm = .ok 1 := by
  simp [Select_Legacy_1_Opcode_D7, x86_runtime, pure,
    Except.pure, hmod, hosz, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-D7 decoder with no `66` prefix and a register ModRM (`mod = 3`), with SSE reported,
runs `PMOVMSKB_GPR32_MMXq` from the state after the ModRM fetch, at `ip + 2`, with the ModRM fields.
-/
theorem decodeLegacy1OpcodeD7_run_of_mmx_register [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context) (hosz : context.osz_prefix_present = false)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2) (hmode : In64BitMode t)
    (hf : DecoderFeatures t)
    (hsse : Prelude.ReportsCPUFeature Bindings.processor t CPUID_SSE_Encoding true)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_1_Opcode_D7 ip context).run s =
      (X86.Instructions.PMOVMSKB_GPR32_MMXq (BitVec.add ip 2#64) context (modrm.extractLsb' 3 3)
        (modrm.extractLsb' 0 3)).run t := by
  unfold Decode_Legacy_1_Opcode_D7
  decode_modrm_form_sse s t ip hfetch hmode hf hsse
    (fun d =>
      selectLegacy1OpcodeD7_run_of_mmx_register context hosz d modrm hmod)

end X86Proofs
