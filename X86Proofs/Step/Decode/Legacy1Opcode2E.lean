import X86Proofs.Step.Sse

/-!
# Opcode `0F 2E`: `UCOMISS`, `UCOMISD`

The one place that looks inside lean-x86's opcode-`2E` decoder (`Decode_Legacy_1_Opcode_2E`) and
its form selection (`Select_Legacy_1_Opcode_2E`), architecture rule 5. For each form the library
uses, a `selectLegacy1Opcode2E_run_of_…` lemma gives the form the selection picks (by the `66` and
REP prefixes, `mod`, and the CPUID feature it requires), and a `decodeLegacy1Opcode2E_run_of_…`
lemma runs the decoder (from the ModRM fetch at `ip + 1`, `ip` the second opcode byte's address)
to the call of that form at `ip + 2`.

The dispatch to this decoder is `decodeLegacy1_run_of_opcode2E` (`Step/Escape.lean`).
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ] [Translate_Linear_To_Physical.Semantics σ]

/-- With `mod ≠ 3`, no `66` or REP prefix, in 64-bit mode with SSE: form 1,
`UCOMISS_XMMss_MEMss`. -/
theorem selectLegacy1Opcode2E_run_of_memory (context : Instruction_Context)
    (hosz : context.osz_prefix_present = false)
    (d : Bool) (modrm : BitVec 8)
    (hmod : modrm.extractLsb' 6 2 ≠ 3#2) :
    Select_Legacy_1_Opcode_2E context true true d modrm = .ok 1 := by
  simp [Select_Legacy_1_Opcode_2E, x86_runtime, pure,
    Except.pure, hmod, hosz, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-`2E` decoder with no `66` or REP prefix and a memory ModRM (`mod ≠ 3`),
with SSE reported, runs `UCOMISS_XMMss_MEMss` from the state after the ModRM fetch, at `ip + 2`,
with the ModRM fields. -/
theorem decodeLegacy1Opcode2E_run_of_memory [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context)
    (hosz : context.osz_prefix_present = false)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 ≠ 3#2) (hmode : In64BitMode t)
    (hf : DecoderFeatures t)
    (hsse : Prelude.ReportsCPUFeature Bindings.processor t CPUID_SSE_Encoding true)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_1_Opcode_2E ip context).run s =
      (X86.Instructions.UCOMISS_XMMss_MEMss (BitVec.add ip 2#64) context (modrm.extractLsb' 6 2)
        (modrm.extractLsb' 3 3) (modrm.extractLsb' 0 3)).run t := by
  unfold Decode_Legacy_1_Opcode_2E
  decode_modrm_form_sse s t ip hfetch hmode hf hsse
    (fun d => selectLegacy1Opcode2E_run_of_memory context hosz d
      modrm hmod)

/-- With `mod = 3`, no `66` or REP prefix, in 64-bit mode with SSE: form 2,
`UCOMISS_XMMss_XMMss`. -/
theorem selectLegacy1Opcode2E_run_of_register (context : Instruction_Context)
    (hosz : context.osz_prefix_present = false)
    (d : Bool) (modrm : BitVec 8)
    (hmod : modrm.extractLsb' 6 2 = 3#2) :
    Select_Legacy_1_Opcode_2E context true true d modrm = .ok 2 := by
  simp [Select_Legacy_1_Opcode_2E, x86_runtime, pure,
    Except.pure, hmod, hosz, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-`2E` decoder with no `66` or REP prefix and a register ModRM (`mod = 3`),
with SSE reported, runs `UCOMISS_XMMss_XMMss` from the state after the ModRM fetch, at `ip + 2`,
with the ModRM fields. -/
theorem decodeLegacy1Opcode2E_run_of_register [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context)
    (hosz : context.osz_prefix_present = false)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2) (hmode : In64BitMode t)
    (hf : DecoderFeatures t)
    (hsse : Prelude.ReportsCPUFeature Bindings.processor t CPUID_SSE_Encoding true)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_1_Opcode_2E ip context).run s =
      (X86.Instructions.UCOMISS_XMMss_XMMss (BitVec.add ip 2#64) context (modrm.extractLsb' 6 2)
        (modrm.extractLsb' 3 3) (modrm.extractLsb' 0 3)).run t := by
  unfold Decode_Legacy_1_Opcode_2E
  decode_modrm_form_sse s t ip hfetch hmode hf hsse
    (fun d => selectLegacy1Opcode2E_run_of_register context hosz d
      modrm hmod)

/-- With `mod ≠ 3`, a `66` prefix and no REP prefix, in 64-bit mode with SSE2: form 3,
`UCOMISD_XMMsd_MEMsd`. -/
theorem selectLegacy1Opcode2E_run_of_66_memory (context : Instruction_Context)
    (hosz : context.osz_prefix_present = true)
    (c : Bool) (modrm : BitVec 8)
    (hmod : modrm.extractLsb' 6 2 ≠ 3#2) :
    Select_Legacy_1_Opcode_2E context true c true modrm = .ok 3 := by
  simp [Select_Legacy_1_Opcode_2E, x86_runtime, pure,
    Except.pure, hmod, hosz, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-`2E` decoder with a `66` prefix and no REP prefix and a memory ModRM (`mod ≠ 3`),
with SSE2 reported, runs `UCOMISD_XMMsd_MEMsd` from the state after the ModRM fetch, at `ip + 2`,
with the ModRM fields. -/
theorem decodeLegacy1Opcode2E_run_of_66_memory [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context)
    (hosz : context.osz_prefix_present = true)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 ≠ 3#2) (hmode : In64BitMode t)
    (hf : DecoderFeatures t)
    (hsse2 : Prelude.ReportsCPUFeature Bindings.processor t CPUID_SSE2_Encoding true)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_1_Opcode_2E ip context).run s =
      (X86.Instructions.UCOMISD_XMMsd_MEMsd (BitVec.add ip 2#64) context (modrm.extractLsb' 6 2)
        (modrm.extractLsb' 3 3) (modrm.extractLsb' 0 3)).run t := by
  unfold Decode_Legacy_1_Opcode_2E
  decode_modrm_form_sse2 s t ip hfetch hmode hf hsse2
    (fun c => selectLegacy1Opcode2E_run_of_66_memory context hosz c
      modrm hmod)

/-- With `mod = 3`, a `66` prefix and no REP prefix, in 64-bit mode with SSE2: form 4,
`UCOMISD_XMMsd_XMMsd`. -/
theorem selectLegacy1Opcode2E_run_of_66_register (context : Instruction_Context)
    (hosz : context.osz_prefix_present = true)
    (c : Bool) (modrm : BitVec 8)
    (hmod : modrm.extractLsb' 6 2 = 3#2) :
    Select_Legacy_1_Opcode_2E context true c true modrm = .ok 4 := by
  simp [Select_Legacy_1_Opcode_2E, x86_runtime, pure,
    Except.pure, hmod, hosz, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-`2E` decoder with a `66` prefix and no REP prefix and a register ModRM (`mod = 3`),
with SSE2 reported, runs `UCOMISD_XMMsd_XMMsd` from the state after the ModRM fetch, at `ip + 2`,
with the ModRM fields. -/
theorem decodeLegacy1Opcode2E_run_of_66_register [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context)
    (hosz : context.osz_prefix_present = true)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2) (hmode : In64BitMode t)
    (hf : DecoderFeatures t)
    (hsse2 : Prelude.ReportsCPUFeature Bindings.processor t CPUID_SSE2_Encoding true)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_1_Opcode_2E ip context).run s =
      (X86.Instructions.UCOMISD_XMMsd_XMMsd (BitVec.add ip 2#64) context (modrm.extractLsb' 6 2)
        (modrm.extractLsb' 3 3) (modrm.extractLsb' 0 3)).run t := by
  unfold Decode_Legacy_1_Opcode_2E
  decode_modrm_form_sse2 s t ip hfetch hmode hf hsse2
    (fun c => selectLegacy1Opcode2E_run_of_66_register context hosz c
      modrm hmod)

end X86Proofs
