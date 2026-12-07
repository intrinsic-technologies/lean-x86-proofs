import X86Proofs.Step.Sse

/-!
# Decoding the MMX forms

The legacy MMX forms (`NP 0F …` on MMX registers: PADDB `mm, mm/m64`, MOVQ, PSLLW, …) share their
opcodes with the `66` SSE2 forms; each opcode's form selection picks the MMX form when there is no
`66` prefix and CPUID reports MMX (MMX and SSE2 for PADDQ, PSUBQ and PMULUDQ on MMX registers).

- `decode_modrm_form_mmx`, `decode_modrm_form_mmx_sse2`: `decode_modrm_form` for a selector that
  picks the form only when MMX (and SSE2) is reported (`decoder_select` with that answer);
- `decode_modrm_form_mmx_partial`: the same for the decoders
  that may diverge (`PartialSpecM`: `0F 70`, `C4`, `C5`, whose MMX forms are PSHUFW, PINSRW and
  PEXTRW).
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

/-- `decode_modrm_form` for an MMX opcode form (`decoder_select` with MMX reported), given the MMX feature
`hmmx` at the state after the ModRM fetch. -/
macro "decode_modrm_form_mmx" s:term:max t:term:max ip:term:max hfetch:term:max hmode:term:max
    hf:term:max hmmx:term:max hsel:term:max : tactic => `(tactic| (
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) $ip 1)) _ (s := $s) rfl).trans ?_
  refine (specM_bind_run _ _ $hfetch).trans ?_
  decoder_select $t $hmode $hf [$hmmx] $hsel
  try simp only [Int.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  first
    | (refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) $ip 2)) _ (s := $t) rfl).trans ?_
       exact specM_bind_pure_unit_run _ $t)
    | exact specM_bind_pure_unit_run _ $t))

/-- `decode_modrm_form_mmx` for an MMX form that also needs SSE2 (`decoder_select` with MMX and SSE2 reported). -/
macro "decode_modrm_form_mmx_sse2" s:term:max t:term:max ip:term:max hfetch:term:max
    hmode:term:max hf:term:max hmmx:term:max hsse2:term:max hsel:term:max : tactic => `(tactic| (
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) $ip 1)) _ (s := $s) rfl).trans ?_
  refine (specM_bind_run _ _ $hfetch).trans ?_
  decoder_select $t $hmode $hf [$hmmx, $hsse2] $hsel
  try simp only [Int.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) $ip 2)) _ (s := $t) rfl).trans ?_
  exact specM_bind_pure_unit_run _ $t))

/-- `decode_modrm_form_mmx` for a decoder that may diverge (`decoder_select_partial`). -/
macro "decode_modrm_form_mmx_partial" s:term:max t:term:max ip:term:max hfetch:term:max
    hmode:term:max hf:term:max hmmx:term:max hsel:term:max : tactic => `(tactic| (
  refine (partialSpecM_bind_run (liftM (Std.Bits.Add_int (n := 64) $ip 1)) _ (s := $s) rfl).trans ?_
  refine (partialSpecM_liftTotal_bind_run _ _ $hfetch).trans ?_
  decoder_select_partial $t $hmode $hf [$hmmx] $hsel
  try simp only [Int.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine (partialSpecM_bind_run (liftM (Std.Bits.Add_int (n := 64) $ip 2)) _ (s := $t) rfl).trans ?_
  first
    | exact partialSpecM_liftTotal_bind_pure_unit_run _ $t
    | exact partialSpecM_bind_pure_unit_run _ $t))

end X86Proofs
