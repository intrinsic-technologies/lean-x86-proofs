import X86Proofs.Core.ReadOnly
import X86Proofs.Core.Mode

/-!
# Walking lean-x86's generated decoder

Generic pieces for symbolic decode lemmas: lemmas that run lean-x86's generated decoder on a fixed
opcode byte with the operand bits (ModRM, REX) left symbolic. The decoder levels each have one
owner: `Decode_Legacy_0`'s dispatch on the opcode byte is `Step/Decode/Legacy0.lean`'s,
`Decode_Legacy_1`'s (the `0F` map) `Step/Escape.lean`'s; an opcode decoder `Decode_Legacy_0_Opcode_XX`
that several instruction folders use is `Step/Decode/Legacy0OpcodeXX.lean`'s (likewise
`Legacy1Opcode1F`), and one only a single folder uses is that folder's (e.g.
`Instructions/Add/Generated/RR/Decode.lean` for `01`). These are the steps every such lemma takes:

- `decoder_select`: each opcode's decoder reads 64-bit mode and the CPUID features its generated
  `Select_…` function takes (only the ones that function reads; none for the
  one-byte opcodes), then that function picks the form from them and the ModRM byte. If the
  selection does not depend on the features, their values do not matter, only that they are read
  without failing (`DecoderFeatures`).
- `decode_modrm_form`: the whole run of a ModRM opcode decoder to one form, given its selection
  (`_lzcnt`, `_cetSS`, `_cmpxchg16b`: a selection that depends on that CPUID feature's answer).

Ported from the `feat/instruction-decompilation` branch (`Decomp/Helpers/Decode.lean`), adapted
to lean-x86 a9e7ed0, where the decoder reads the CPUID features through the CPUID binding
instead of from state fields.
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

/-- The ModRM `mod` field (bits 7–6): 3 means both operands are registers. -/
def modrmMod (modrm : UInt8) : BitVec 2 := modrm.toBitVec.extractLsb' 6 2

/-- The ModRM `reg` field (bits 5–3): a register operand, or an opcode extension. -/
def modrmReg (modrm : UInt8) : BitVec 3 := modrm.toBitVec.extractLsb' 3 3

/-- The ModRM `rm` field (bits 2–0): a register operand if `mod = 3`, else the address form. -/
def modrmRm (modrm : UInt8) : BitVec 3 := modrm.toBitVec.extractLsb' 0 3

/-- The ModRM byte of two register operands (`mod = 3`): `reg` field `reg`, `rm` field `rm`. -/
def modrmRegs (reg rm : BitVec 3) : UInt8 := UInt8.ofNat (0xC0 + 8 * reg.toNat + rm.toNat)

/-- `modrmRegs` has `mod = 3`. -/
theorem modrmMod_modrmRegs : ∀ reg rm : BitVec 3, modrmMod (modrmRegs reg rm) = 3 := by decide

/-- The `reg` field of `modrmRegs reg rm` is `reg`. -/
theorem modrmReg_modrmRegs : ∀ reg rm : BitVec 3, modrmReg (modrmRegs reg rm) = reg := by decide

/-- The `rm` field of `modrmRegs reg rm` is `rm`. -/
theorem modrmRm_modrmRegs : ∀ reg rm : BitVec 3, modrmRm (modrmRegs reg rm) = rm := by decide

/--
The six CPUID features lean-x86's generated decoders read before choosing a form are answered by
the processor's CPUID binding (with any value). The binding may fail on queries it doesn't
support, which would make the decoder fail.
-/
structure DecoderFeatures [Bindings] {σ : Type} (s : X86.State σ) : Prop where
  lzcnt : ∃ b, Prelude.ReportsCPUFeature Bindings.processor s CPUID_LZCNT_Encoding b
  mmx : ∃ b, Prelude.ReportsCPUFeature Bindings.processor s CPUID_MMX_Encoding b
  sse : ∃ b, Prelude.ReportsCPUFeature Bindings.processor s CPUID_SSE_Encoding b
  sse2 : ∃ b, Prelude.ReportsCPUFeature Bindings.processor s CPUID_SSE2_Encoding b
  cetSS : ∃ b, Prelude.ReportsCPUFeature Bindings.processor s CPUID_CET_SS_Encoding b
  cmpxchg16b : ∃ b, Prelude.ReportsCPUFeature Bindings.processor s CPUID_CMPXCHG16B_Encoding b

theorem DecoderFeatures.of_sameControls [Bindings] {σ : Type} {s t : X86.State σ}
    (hst : SameControls s t) (h : DecoderFeatures s) : DecoderFeatures t :=
  ⟨h.lzcnt.imp fun _ => reportsCPUFeature_of_sameControls hst,
    h.mmx.imp fun _ => reportsCPUFeature_of_sameControls hst,
    h.sse.imp fun _ => reportsCPUFeature_of_sameControls hst,
    h.sse2.imp fun _ => reportsCPUFeature_of_sameControls hst,
    h.cetSS.imp fun _ => reportsCPUFeature_of_sameControls hst,
    h.cmpxchg16b.imp fun _ => reportsCPUFeature_of_sameControls hst⟩

/-- The last component of a name, as a string (`""` for a numeric or anonymous one). -/
def nameLastString : Lean.Name → String
  | .str _ s => s
  | _ => ""

open Lean Meta Elab Tactic in
/-- The CPUID feature (`"LZCNT"`, `"MMX"`, …) the first bind of the main goal's run reads, if it is
a decoder's feature read (`CPUID_LZCNT`, …, possibly under `liftTotal`). -/
def decoderFeatureRead? : TacticM (Option String) := withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let some (_, lhs, _) := tgt.eq? | return none
  let some b := lhs.find? (fun e => e.isAppOfArity ``Bind.bind 6) | return none
  let mut act := b.getAppArgs[4]!
  if act.isAppOf ``X86.Runtime.liftTotal then act := act.appArg!
  let some n := act.getAppFn.constName? | return none
  let c := nameLastString n
  return if c.startsWith "CPUID_" then some (c.drop 6).toString else none

open Lean Meta Elab Tactic in
/-- Runs `decoder_select` (`isPartial := false`) or `decoder_select_partial` (`isPartial := true`). -/
def decoderSelectTac (isPartial : Bool) (t hmode hf : Term) (hs : Array Term) (hsel : Term) :
    TacticM Unit := do
  let feats : List (String × Name) := [("LZCNT", `lzcnt), ("MMX", `mmx), ("SSE", `sse),
    ("SSE2", `sse2), ("CET_SS", `cetSS), ("CMPXCHG16B", `cmpxchg16b)]
  -- `hf` is needed only by the feature reads; use it anyway, so that the lemma of a decoder whose
  -- selector reads no feature still uses it.
  evalTactic (← `(tactic| have _ := $hf))
  let step (h : Term) : TacticM Unit := do
    if isPartial then
      evalTactic (← `(tactic| refine (partialSpecM_liftTotal_bind_run _ _ $h).trans ?_))
    else
      evalTactic (← `(tactic| refine (specM_bind_run _ _ $h).trans ?_))
  step hmode
  -- Each feature read is answered by the first of `hs` about that feature, else by `hf`.
  repeat
    let some c ← decoderFeatureRead? | break
    let some (_, field) := feats.find? (·.1 == c) | break
    let enc := s!"CPUID_{c}_Encoding"
    let mut answer ← `(Classical.choose_spec ($(mkIdent (`X86Proofs.DecoderFeatures ++ field)) $hf))
    for h in hs do
      let ty ← withMainContext do instantiateMVars (← inferType (← Term.elabTerm h none))
      if (ty.find? fun e => e.constName?.any (nameLastString · == enc)).isSome then
        answer := h
        break
    step (← `(readCPUIDFeature_run $answer))
  if isPartial then
    evalTactic (← `(tactic|
      try refine (partialSpecM_bind_run (Std.Bits.Zero 8) _ (s := $t) (value := 0) rfl).trans ?_))
    evalTactic (← `(tactic|
      refine (partialSpecM_bind_run _ _ (s := $t) (t := $t) (by first | (rw [$hsel:term]; rfl) | rfl)).trans ?_))
  else
    evalTactic (← `(tactic|
      try refine (specM_bind_run (Std.Bits.Zero 8) _ (s := $t) (value := 0) rfl).trans ?_))
    evalTactic (← `(tactic|
      refine (specM_bind_run _ _ (s := $t) (t := $t) (by first | (rw [$hsel:term]; rfl) | rfl)).trans ?_))

/--
`decoder_select t hmode hf [h₁, …] hsel`: the form selection every opcode decoder does, from
state `t`. The decoder reads 64-bit mode (`hmode : In64BitMode t`), then the CPUID features its
`Select_…` function takes (only those it reads), then (for an opcode without a
ModRM byte) a zero byte in place of ModRM, and selects the form. Each feature read is answered by
the first `hᵢ : Prelude.ReportsCPUFeature Bindings.processor t CPUID_…_Encoding v` that fits (a
selection that depends on that feature's answer), else by `hf : DecoderFeatures t` (with any
value). `hsel` gives the selection's result: `∀ x y …, Select… context true x y … modrm = .ok k`,
over the features `hf` answers (or any term, if the selection's result is found by `rfl`). The goal is left at the decoder's continuation for form `k`.
-/
syntax (name := decoderSelectStx) "decoder_select " term:max ppSpace term:max ppSpace term:max
  " [" term,* "] " term:max : tactic

/-- `decoder_select` for a decoder that may diverge (`PartialSpecM`): the reads are lifted with
`liftTotal`. -/
syntax (name := decoderSelectPartialStx) "decoder_select_partial " term:max ppSpace term:max
  ppSpace term:max " [" term,* "] " term:max : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| decoder_select $t $hmode $hf [$hs,*] $hsel) =>
    decoderSelectTac false t hmode hf hs.getElems hsel
  | `(tactic| decoder_select_partial $t $hmode $hf [$hs,*] $hsel) =>
    decoderSelectTac true t hmode hf hs.getElems hsel

/-! ### Per-form lemmas of a ModRM opcode decoder

Every one-byte opcode decoder with a ModRM byte has the same shape: fetch the ModRM byte at
`ip + 1`, slice its `mod`, (`reg`,) `rm` fields, select the form (`decoder_select`), and call the
chosen form with `ip + 2` and fields of the ModRM byte. -/

/--
Proof of a per-form lemma for a ModRM opcode decoder, after unfolding the decoder: given the
ModRM fetch `hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)`, 64-bit mode and
the decoder features at `t`, and the selection `hsel : ∀ x …, Select… context true x … modrm = .ok k`
(over the features the selection takes, if any), the decoder runs the form `k` from `t`.
-/
macro "decode_modrm_form" s:term:max t:term:max ip:term:max hfetch:term:max hmode:term:max
    hf:term:max hsel:term:max : tactic => `(tactic| (
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) $ip 1)) _ (s := $s) rfl).trans ?_
  refine (specM_bind_run _ _ $hfetch).trans ?_
  decoder_select $t $hmode $hf [] $hsel
  try simp only [Int.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) $ip 2)) _ (s := $t) rfl).trans ?_
  exact specM_bind_pure_unit_run _ $t))

/-- `decode_modrm_form` for a selection that depends on the CPUID LZCNT feature
(`F3 0F BD`): `hl` gives its answer `lz`, `hsel : Select… context true lz modrm = .ok k`. -/
macro "decode_modrm_form_lzcnt" s:term:max t:term:max ip:term:max hfetch:term:max hmode:term:max
    hf:term:max hl:term:max hsel:term:max : tactic => `(tactic| (
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) $ip 1)) _ (s := $s) rfl).trans ?_
  refine (specM_bind_run _ _ $hfetch).trans ?_
  decoder_select $t $hmode $hf [$hl] $hsel
  try simp only [Int.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) $ip 2)) _ (s := $t) rfl).trans ?_
  exact specM_bind_pure_unit_run _ $t))

/-- `decode_modrm_form` for a decoder that may diverge (`decoder_select_partial`; the x87
opcode `D9`): the chosen form is a total form run through `liftTotal`, or a `PartialSpecM` form. -/
macro "decode_modrm_form_partial" s:term:max t:term:max ip:term:max hfetch:term:max
    hmode:term:max hf:term:max hsel:term:max : tactic => `(tactic| (
  refine (partialSpecM_bind_run (liftM (Std.Bits.Add_int (n := 64) $ip 1)) _ (s := $s) rfl).trans ?_
  refine (partialSpecM_liftTotal_bind_run _ _ $hfetch).trans ?_
  decoder_select_partial $t $hmode $hf [] $hsel
  try simp only [Int.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine (partialSpecM_bind_run (liftM (Std.Bits.Add_int (n := 64) $ip 2)) _ (s := $t) rfl).trans ?_
  first
    | exact partialSpecM_liftTotal_bind_pure_unit_run _ $t
    | exact partialSpecM_bind_pure_unit_run _ $t))

/-- `decode_modrm_form` for a selection that depends on the CPUID CET_SS feature
(`0F 1E`): `hc` gives its answer `cet`, `hsel : Select… context true cet modrm = .ok k`. -/
macro "decode_modrm_form_cetSS" s:term:max t:term:max ip:term:max hfetch:term:max
    hmode:term:max hf:term:max hc:term:max hsel:term:max : tactic => `(tactic| (
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) $ip 1)) _ (s := $s) rfl).trans ?_
  refine (specM_bind_run _ _ $hfetch).trans ?_
  decoder_select $t $hmode $hf [$hc] $hsel
  try simp only [Int.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) $ip 2)) _ (s := $t) rfl).trans ?_
  exact specM_bind_pure_unit_run _ $t))

/-- `decode_modrm_form` for a selection that depends on the CPUID CMPXCHG16B feature
(`0F C7`): `hc` gives its answer `cx`, `hsel : Select… context true cx modrm = .ok k`. -/
macro "decode_modrm_form_cmpxchg16b" s:term:max t:term:max ip:term:max hfetch:term:max
    hmode:term:max hf:term:max hc:term:max hsel:term:max : tactic => `(tactic| (
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) $ip 1)) _ (s := $s) rfl).trans ?_
  refine (specM_bind_run _ _ $hfetch).trans ?_
  decoder_select $t $hmode $hf [$hc] $hsel
  try simp only [Int.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) $ip 2)) _ (s := $t) rfl).trans ?_
  exact specM_bind_pure_unit_run _ $t))

end X86Proofs
