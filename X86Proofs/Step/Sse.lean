import X86Proofs.Step.Decode
import X86Proofs.Program.Agrees

/-!
# SSE preconditions

The legacy SSE forms (MOVUPS, MOVAPS, XORPS, …) check, besides the prefixes, three control-register
bits before they touch any state: `CR4.OSFXSR = 1` (else #UD), `CR0.EM = 0` (else #UD) and
`CR0.TS = 0` (else #NM). Their opcode decoders also select the form only if CPUID reports SSE.
`ReadyToStep` (the integer configuration) says nothing about these, so the SSE triples take
`Prelude.SupportedSSE Bindings.processor s` as a precondition: SSE reported by CPUID, `CR0.EM` and
`CR0.TS` clear, `CR4.OSFXSR` and `CR4.OSXMMEXCPT` set. It is the `sse` field of `Prelude`'s
`SupportedIntegerMachineState` (which `ReadyToStep.of_supported` drops), so a program proof gets
it from the same place as `ReadyToStep`. It depends only on the control registers and the CPUID
configuration, so every step keeps it (`SupportedSSE.of_sameControls`, `SupportedSSE.of_agreesExcept`).

- `cr4OSFXSR_run`, `cr0EM_run`, `cr0TS_run`: the three checks read the expected bits
  (`cr0EM_run_of_cr0`, `cr0TS_run_of_cr0` from the CR0 bits alone, for the MMX forms).
- `decode_modrm_form_sse`, `decode_modrm_form_sse2`: `decode_modrm_form` for a selector that picks
  the form only when SSE is reported, or SSE2 (the `66`, `F2` and `F3` forms of the SSE2 opcodes)
  (`decoder_select` with that answer; as `decode_modrm_form`, for a decoder that reads the ModRM `reg` field or not: group opcodes
  such as `0F 71`–`73` select the form from it without binding it).
- `decode_modrm_form_sse2_partial` (and the SSE `decode_modrm_form_sse_partial`): the same for the decoders
  that may diverge (`PartialSpecM`: `0F 70`, `C4`, `C5`, `C6`).
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type}

theorem SupportedSSE.of_sameControls [Bindings] {s t : X86.State σ} (hst : SameControls s t)
    (h : Prelude.SupportedSSE Bindings.processor s) : Prelude.SupportedSSE Bindings.processor t :=
  ⟨reportsCPUFeature_of_sameControls hst h.feature, hst.cr0 ▸ h.cr0, hst.cr4 ▸ h.cr4⟩

/-- SSE support survives any change `AgreesExcept` allows (in particular every triple's
`Effect.post`). -/
theorem SupportedSSE.of_agreesExcept [Bindings] {cs : List Component} {s t : RamState}
    (h : AgreesExcept cs s t) (hs : Prelude.SupportedSSE Bindings.processor s) :
    Prelude.SupportedSSE Bindings.processor t :=
  SupportedSSE.of_sameControls (SameControls.of_fixedPart h.rest) hs

theorem cr4OSFXSR_run [Bindings] {s : X86.State σ} (h : Prelude.SupportedSSE Bindings.processor s) :
    (X86.CR4.OSFXSR : X86.Runtime.SpecM X86.Exception (X86.State σ) _).run s = (.ok 1, s) := by
  have := h.cr4.osfxsr
  simp only [X86.CR4_Type.OSFXSR] at this
  simp [X86.CR4.OSFXSR, x86_runtime, get, getThe, MonadStateOf.get, bind, pure, ExceptT.bind,
    ExceptT.run, ExceptT.mk, StateT.bind, ExceptT.bindCont, liftM, monadLift, MonadLift.monadLift,
    ExceptT.pure, StateT.pure, StateT.get, ExceptT.lift, Functor.map, StateT.map, this]

theorem cr0EM_run [Bindings] {s : X86.State σ} (h : Prelude.SupportedSSE Bindings.processor s) :
    (X86.CR0.EM : X86.Runtime.SpecM X86.Exception (X86.State σ) _).run s = (.ok 0, s) := by
  have := h.cr0.em
  simp only [X86.CR0_Type.EM] at this
  simp [X86.CR0.EM, x86_runtime, get, getThe, MonadStateOf.get, bind, pure, ExceptT.bind,
    ExceptT.run, ExceptT.mk, StateT.bind, ExceptT.bindCont, liftM, monadLift, MonadLift.monadLift,
    ExceptT.pure, StateT.pure, StateT.get, ExceptT.lift, Functor.map, StateT.map, this]

theorem cr0TS_run [Bindings] {s : X86.State σ} (h : Prelude.SupportedSSE Bindings.processor s) :
    (X86.CR0.TS : X86.Runtime.SpecM X86.Exception (X86.State σ) _).run s = (.ok 0, s) := by
  have := h.cr0.ts
  simp only [X86.CR0_Type.TS] at this
  simp [X86.CR0.TS, x86_runtime, get, getThe, MonadStateOf.get, bind, pure, ExceptT.bind,
    ExceptT.run, ExceptT.mk, StateT.bind, ExceptT.bindCont, liftM, monadLift, MonadLift.monadLift,
    ExceptT.pure, StateT.pure, StateT.get, ExceptT.lift, Functor.map, StateT.map, this]

/-- `CR0.EM` reads 0 when it is clear (the MMX forms, whose precondition has only the CR0 part of
`Prelude.SupportedSSE`). -/
theorem cr0EM_run_of_cr0 {s : X86.State σ} (h : Prelude.CR0.SSEEnabled s.CR0) :
    (X86.CR0.EM : X86.Runtime.SpecM X86.Exception (X86.State σ) _).run s = (.ok 0, s) := by
  have := h.em
  simp only [X86.CR0_Type.EM] at this
  simp [X86.CR0.EM, x86_runtime, get, getThe, MonadStateOf.get, bind, pure, ExceptT.bind,
    ExceptT.run, ExceptT.mk, StateT.bind, ExceptT.bindCont, liftM, monadLift, MonadLift.monadLift,
    ExceptT.pure, StateT.pure, StateT.get, ExceptT.lift, Functor.map, StateT.map, this]

/-- `CR0.TS` reads 0 when it is clear. -/
theorem cr0TS_run_of_cr0 {s : X86.State σ} (h : Prelude.CR0.SSEEnabled s.CR0) :
    (X86.CR0.TS : X86.Runtime.SpecM X86.Exception (X86.State σ) _).run s = (.ok 0, s) := by
  have := h.ts
  simp only [X86.CR0_Type.TS] at this
  simp [X86.CR0.TS, x86_runtime, get, getThe, MonadStateOf.get, bind, pure, ExceptT.bind,
    ExceptT.run, ExceptT.mk, StateT.bind, ExceptT.bindCont, liftM, monadLift, MonadLift.monadLift,
    ExceptT.pure, StateT.pure, StateT.get, ExceptT.lift, Functor.map, StateT.map, this]

/-- `decode_modrm_form` for an SSE opcode form (`decoder_select` with SSE reported), given the SSE feature
`hsse` at the state after the ModRM fetch. -/
macro "decode_modrm_form_sse" s:term:max t:term:max ip:term:max hfetch:term:max hmode:term:max
    hf:term:max hsse:term:max hsel:term:max : tactic => `(tactic| (
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) $ip 1)) _ (s := $s) rfl).trans ?_
  refine (specM_bind_run _ _ $hfetch).trans ?_
  decoder_select $t $hmode $hf [$hsse] $hsel
  try simp only [Int.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) $ip 2)) _ (s := $t) rfl).trans ?_
  exact specM_bind_pure_unit_run _ $t))

/-- `decode_modrm_form` for an SSE2 opcode form (`decoder_select` with SSE2 reported), given the SSE2
feature `hsse2` at the state after the ModRM fetch. -/
macro "decode_modrm_form_sse2" s:term:max t:term:max ip:term:max hfetch:term:max hmode:term:max
    hf:term:max hsse2:term:max hsel:term:max : tactic => `(tactic| (
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) $ip 1)) _ (s := $s) rfl).trans ?_
  refine (specM_bind_run _ _ $hfetch).trans ?_
  decoder_select $t $hmode $hf [$hsse2] $hsel
  try simp only [Int.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) $ip 2)) _ (s := $t) rfl).trans ?_
  exact specM_bind_pure_unit_run _ $t))

/-- `decode_modrm_form_sse2` for a decoder that may diverge (`decoder_select_partial`): the
chosen form is run as it is (a `PartialSpecM` form) or through `liftTotal` (a total form, whose run
is then wrapped in `some`). -/
macro "decode_modrm_form_sse2_partial" s:term:max t:term:max ip:term:max hfetch:term:max
    hmode:term:max hf:term:max hsse2:term:max hsel:term:max : tactic => `(tactic| (
  refine (partialSpecM_bind_run (liftM (Std.Bits.Add_int (n := 64) $ip 1)) _ (s := $s) rfl).trans ?_
  refine (partialSpecM_liftTotal_bind_run _ _ $hfetch).trans ?_
  decoder_select_partial $t $hmode $hf [$hsse2] $hsel
  try simp only [Int.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine (partialSpecM_bind_run (liftM (Std.Bits.Add_int (n := 64) $ip 2)) _ (s := $t) rfl).trans ?_
  first
    | exact partialSpecM_liftTotal_bind_pure_unit_run _ $t
    | exact partialSpecM_bind_pure_unit_run _ $t))

/-- `decode_modrm_form_sse2_partial` for an SSE (`NP`) form (`decoder_select_partial`). -/
macro "decode_modrm_form_sse_partial" s:term:max t:term:max ip:term:max hfetch:term:max
    hmode:term:max hf:term:max hsse:term:max hsel:term:max : tactic => `(tactic| (
  refine (partialSpecM_bind_run (liftM (Std.Bits.Add_int (n := 64) $ip 1)) _ (s := $s) rfl).trans ?_
  refine (partialSpecM_liftTotal_bind_run _ _ $hfetch).trans ?_
  decoder_select_partial $t $hmode $hf [$hsse] $hsel
  try simp only [Int.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine (partialSpecM_bind_run (liftM (Std.Bits.Add_int (n := 64) $ip 2)) _ (s := $t) rfl).trans ?_
  first
    | exact partialSpecM_liftTotal_bind_pure_unit_run _ $t
    | exact partialSpecM_bind_pure_unit_run _ $t))

end X86Proofs
