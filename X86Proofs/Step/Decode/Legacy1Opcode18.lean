import X86Proofs.Step.Decode

/-!
# Opcode `0F 18`: group 16 (prefetches and reserved hint NOPs)

The one place that looks inside lean-x86's opcode-`0F 18` decoder (`Decode_Legacy_1_Opcode_18`) and
its form selection (`Select_Legacy_1_Opcode_18`). For each ModRM case the
library uses (`mod = 3` with `reg = 0`–`7`, the reserved NOPs `NOP_GPRv_0F18r<k>`, and a memory
operand with `reg = 4`–`7`, `NOP_MEMv_0F18r<k>`; `Instructions/Nop/Generated`; a memory operand
with `reg = 0`–`3`, the prefetches `PREFETCHNTA`, `PREFETCHT0`–`T2` by their hint, `PrefetchHint`,
which call the machine's cache binding, `Instructions/Prefetch`), a `selectLegacy1Opcode18_run_of_…`
lemma gives the form the selection picks, and a `decodeLegacy1Opcode18_run_of_…` lemma runs the
decoder (from the ModRM fetch at `ip + 1`, `ip` the second opcode byte's address) to the call of
that form at `ip + 2`.

`Decode_Legacy_1`'s dispatch to this decoder is `decodeLegacy1_run_of_opcode18`
(`Step/Escape.lean`).
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ] [Translate_Linear_To_Physical.Semantics σ]

/-- With `mod = 3` and `reg = 0` in 64-bit mode, opcode `0F 18`'s form selection picks form 5,
`NOP_GPRv_0F18r0`. -/
theorem selectLegacy1Opcode18_run_of_r0_register (context : Instruction_Context)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2) (hreg : modrm.extractLsb' 3 3 = 0#3) :
    Select_Legacy_1_Opcode_18 context true modrm = .ok 5 := by
  simp [Select_Legacy_1_Opcode_18, x86_runtime, pure,
    Except.pure, hmod, hreg, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-`0F 18` decoder with `mod = 3` and `reg = 0` runs `NOP_GPRv_0F18r0` from the state
`t` after the ModRM fetch (in 64-bit mode, decoder features answered), with `Next_IP` `ip + 2`. -/
theorem decodeLegacy1Opcode18_run_of_r0_register [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context) (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2)
    (hreg : modrm.extractLsb' 3 3 = 0#3)
    (hmode : In64BitMode t) (hf : DecoderFeatures t)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_1_Opcode_18 ip context).run s =
      (X86.Instructions.NOP_GPRv_0F18r0 (BitVec.add ip 2#64) context).run t := by
  unfold Decode_Legacy_1_Opcode_18
  decode_modrm_form s t ip hfetch hmode hf
    (selectLegacy1Opcode18_run_of_r0_register context modrm hmod hreg)

/-- With `mod = 3` and `reg = 1` in 64-bit mode, opcode `0F 18`'s form selection picks form 6,
`NOP_GPRv_0F18r1`. -/
theorem selectLegacy1Opcode18_run_of_r1_register (context : Instruction_Context)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2) (hreg : modrm.extractLsb' 3 3 = 1#3) :
    Select_Legacy_1_Opcode_18 context true modrm = .ok 6 := by
  simp [Select_Legacy_1_Opcode_18, x86_runtime, pure,
    Except.pure, hmod, hreg, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-`0F 18` decoder with `mod = 3` and `reg = 1` runs `NOP_GPRv_0F18r1` from the state
`t` after the ModRM fetch (in 64-bit mode, decoder features answered), with `Next_IP` `ip + 2`. -/
theorem decodeLegacy1Opcode18_run_of_r1_register [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context) (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2)
    (hreg : modrm.extractLsb' 3 3 = 1#3)
    (hmode : In64BitMode t) (hf : DecoderFeatures t)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_1_Opcode_18 ip context).run s =
      (X86.Instructions.NOP_GPRv_0F18r1 (BitVec.add ip 2#64) context).run t := by
  unfold Decode_Legacy_1_Opcode_18
  decode_modrm_form s t ip hfetch hmode hf
    (selectLegacy1Opcode18_run_of_r1_register context modrm hmod hreg)

/-- With `mod = 3` and `reg = 2` in 64-bit mode, opcode `0F 18`'s form selection picks form 7,
`NOP_GPRv_0F18r2`. -/
theorem selectLegacy1Opcode18_run_of_r2_register (context : Instruction_Context)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2) (hreg : modrm.extractLsb' 3 3 = 2#3) :
    Select_Legacy_1_Opcode_18 context true modrm = .ok 7 := by
  simp [Select_Legacy_1_Opcode_18, x86_runtime, pure,
    Except.pure, hmod, hreg, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-`0F 18` decoder with `mod = 3` and `reg = 2` runs `NOP_GPRv_0F18r2` from the state
`t` after the ModRM fetch (in 64-bit mode, decoder features answered), with `Next_IP` `ip + 2`. -/
theorem decodeLegacy1Opcode18_run_of_r2_register [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context) (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2)
    (hreg : modrm.extractLsb' 3 3 = 2#3)
    (hmode : In64BitMode t) (hf : DecoderFeatures t)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_1_Opcode_18 ip context).run s =
      (X86.Instructions.NOP_GPRv_0F18r2 (BitVec.add ip 2#64) context).run t := by
  unfold Decode_Legacy_1_Opcode_18
  decode_modrm_form s t ip hfetch hmode hf
    (selectLegacy1Opcode18_run_of_r2_register context modrm hmod hreg)

/-- With `mod = 3` and `reg = 3` in 64-bit mode, opcode `0F 18`'s form selection picks form 8,
`NOP_GPRv_0F18r3`. -/
theorem selectLegacy1Opcode18_run_of_r3_register (context : Instruction_Context)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2) (hreg : modrm.extractLsb' 3 3 = 3#3) :
    Select_Legacy_1_Opcode_18 context true modrm = .ok 8 := by
  simp [Select_Legacy_1_Opcode_18, x86_runtime, pure,
    Except.pure, hmod, hreg, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-`0F 18` decoder with `mod = 3` and `reg = 3` runs `NOP_GPRv_0F18r3` from the state
`t` after the ModRM fetch (in 64-bit mode, decoder features answered), with `Next_IP` `ip + 2`. -/
theorem decodeLegacy1Opcode18_run_of_r3_register [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context) (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2)
    (hreg : modrm.extractLsb' 3 3 = 3#3)
    (hmode : In64BitMode t) (hf : DecoderFeatures t)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_1_Opcode_18 ip context).run s =
      (X86.Instructions.NOP_GPRv_0F18r3 (BitVec.add ip 2#64) context).run t := by
  unfold Decode_Legacy_1_Opcode_18
  decode_modrm_form s t ip hfetch hmode hf
    (selectLegacy1Opcode18_run_of_r3_register context modrm hmod hreg)

/-- With `mod = 3` and `reg = 4` in 64-bit mode, opcode `0F 18`'s form selection picks form 9,
`NOP_GPRv_0F18r4`. -/
theorem selectLegacy1Opcode18_run_of_r4_register (context : Instruction_Context)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2) (hreg : modrm.extractLsb' 3 3 = 4#3) :
    Select_Legacy_1_Opcode_18 context true modrm = .ok 9 := by
  simp [Select_Legacy_1_Opcode_18, x86_runtime, pure,
    Except.pure, hmod, hreg, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-`0F 18` decoder with `mod = 3` and `reg = 4` runs `NOP_GPRv_0F18r4` from the state
`t` after the ModRM fetch (in 64-bit mode, decoder features answered), with `Next_IP` `ip + 2`. -/
theorem decodeLegacy1Opcode18_run_of_r4_register [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context) (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2)
    (hreg : modrm.extractLsb' 3 3 = 4#3)
    (hmode : In64BitMode t) (hf : DecoderFeatures t)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_1_Opcode_18 ip context).run s =
      (X86.Instructions.NOP_GPRv_0F18r4 (BitVec.add ip 2#64) context).run t := by
  unfold Decode_Legacy_1_Opcode_18
  decode_modrm_form s t ip hfetch hmode hf
    (selectLegacy1Opcode18_run_of_r4_register context modrm hmod hreg)

/-- With `mod = 3` and `reg = 5` in 64-bit mode, opcode `0F 18`'s form selection picks form 10,
`NOP_GPRv_0F18r5`. -/
theorem selectLegacy1Opcode18_run_of_r5_register (context : Instruction_Context)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2) (hreg : modrm.extractLsb' 3 3 = 5#3) :
    Select_Legacy_1_Opcode_18 context true modrm = .ok 10 := by
  simp [Select_Legacy_1_Opcode_18, x86_runtime, pure,
    Except.pure, hmod, hreg, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-`0F 18` decoder with `mod = 3` and `reg = 5` runs `NOP_GPRv_0F18r5` from the state
`t` after the ModRM fetch (in 64-bit mode, decoder features answered), with `Next_IP` `ip + 2`. -/
theorem decodeLegacy1Opcode18_run_of_r5_register [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context) (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2)
    (hreg : modrm.extractLsb' 3 3 = 5#3)
    (hmode : In64BitMode t) (hf : DecoderFeatures t)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_1_Opcode_18 ip context).run s =
      (X86.Instructions.NOP_GPRv_0F18r5 (BitVec.add ip 2#64) context).run t := by
  unfold Decode_Legacy_1_Opcode_18
  decode_modrm_form s t ip hfetch hmode hf
    (selectLegacy1Opcode18_run_of_r5_register context modrm hmod hreg)

/-- With `mod = 3` and `reg = 6` in 64-bit mode, opcode `0F 18`'s form selection picks form 11,
`NOP_GPRv_0F18r6`. -/
theorem selectLegacy1Opcode18_run_of_r6_register (context : Instruction_Context)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2) (hreg : modrm.extractLsb' 3 3 = 6#3) :
    Select_Legacy_1_Opcode_18 context true modrm = .ok 11 := by
  simp [Select_Legacy_1_Opcode_18, x86_runtime, pure,
    Except.pure, hmod, hreg, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-`0F 18` decoder with `mod = 3` and `reg = 6` runs `NOP_GPRv_0F18r6` from the state
`t` after the ModRM fetch (in 64-bit mode, decoder features answered), with `Next_IP` `ip + 2`. -/
theorem decodeLegacy1Opcode18_run_of_r6_register [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context) (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2)
    (hreg : modrm.extractLsb' 3 3 = 6#3)
    (hmode : In64BitMode t) (hf : DecoderFeatures t)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_1_Opcode_18 ip context).run s =
      (X86.Instructions.NOP_GPRv_0F18r6 (BitVec.add ip 2#64) context).run t := by
  unfold Decode_Legacy_1_Opcode_18
  decode_modrm_form s t ip hfetch hmode hf
    (selectLegacy1Opcode18_run_of_r6_register context modrm hmod hreg)

/-- With `mod = 3` and `reg = 7` in 64-bit mode, opcode `0F 18`'s form selection picks form 12,
`NOP_GPRv_0F18r7`. -/
theorem selectLegacy1Opcode18_run_of_r7_register (context : Instruction_Context)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2) (hreg : modrm.extractLsb' 3 3 = 7#3) :
    Select_Legacy_1_Opcode_18 context true modrm = .ok 12 := by
  simp [Select_Legacy_1_Opcode_18, x86_runtime, pure,
    Except.pure, hmod, hreg, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-`0F 18` decoder with `mod = 3` and `reg = 7` runs `NOP_GPRv_0F18r7` from the state
`t` after the ModRM fetch (in 64-bit mode, decoder features answered), with `Next_IP` `ip + 2`. -/
theorem decodeLegacy1Opcode18_run_of_r7_register [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context) (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2)
    (hreg : modrm.extractLsb' 3 3 = 7#3)
    (hmode : In64BitMode t) (hf : DecoderFeatures t)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_1_Opcode_18 ip context).run s =
      (X86.Instructions.NOP_GPRv_0F18r7 (BitVec.add ip 2#64) context).run t := by
  unfold Decode_Legacy_1_Opcode_18
  decode_modrm_form s t ip hfetch hmode hf
    (selectLegacy1Opcode18_run_of_r7_register context modrm hmod hreg)

/-- The prefetches of opcode `0F 18` with a memory operand, by their ModRM `reg` field 0–3. -/
inductive PrefetchHint where
  | nta
  | t0
  | t1
  | t2

/-- The hint's ModRM `reg` field. -/
def PrefetchHint.reg : PrefetchHint → BitVec 3
  | .nta => 0
  | .t0 => 1
  | .t1 => 2
  | .t2 => 3

/-- The form opcode `0F 18`'s selection picks for the hint. -/
def PrefetchHint.index : PrefetchHint → Int
  | .nta => 1
  | .t0 => 2
  | .t1 => 3
  | .t2 => 4

/-- lean-x86's form of the hint: `PREFETCHNTA_MEMmprefetch`, `PREFETCHT0_MEMmprefetch`, … -/
noncomputable def PrefetchHint.form [Bindings] (hint : PrefetchHint) (ip : BitVec 64)
    (context : Instruction_Context) (mod : BitVec 2) (rm : BitVec 3) :=
  match hint with
  | .nta => X86.Instructions.PREFETCHNTA_MEMmprefetch (σ := σ) ip context mod rm
  | .t0 => X86.Instructions.PREFETCHT0_MEMmprefetch (σ := σ) ip context mod rm
  | .t1 => X86.Instructions.PREFETCHT1_MEMmprefetch (σ := σ) ip context mod rm
  | .t2 => X86.Instructions.PREFETCHT2_MEMmprefetch (σ := σ) ip context mod rm

/-- With `mod ≠ 3` and `reg` a prefetch's hint in 64-bit mode, opcode `0F 18`'s form selection
picks the hint's form (`PrefetchHint.index`). -/
theorem selectLegacy1Opcode18_run_of_prefetch (hint : PrefetchHint)
    (context : Instruction_Context) (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 ≠ 3#2)
    (hreg : modrm.extractLsb' 3 3 = hint.reg) :
    Select_Legacy_1_Opcode_18 context true modrm = .ok hint.index := by
  cases hint <;> simp [Select_Legacy_1_Opcode_18, x86_runtime, pure, Except.pure, hmod, hreg,
    PrefetchHint.reg, PrefetchHint.index, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-`0F 18` decoder with `mod ≠ 3` and `reg` a prefetch's hint runs the hint's form
(`PrefetchHint.form`) from the state `t` after the ModRM fetch (in 64-bit mode, decoder features
answered), at `ip + 2` (the address after the ModRM byte) with the ModRM `mod` and `rm` fields. -/
theorem decodeLegacy1Opcode18_run_of_prefetch [Bindings] (hint : PrefetchHint) (s t : X86.State σ)
    (ip : BitVec 64) (context : Instruction_Context) (modrm : BitVec 8)
    (hmod : modrm.extractLsb' 6 2 ≠ 3#2) (hreg : modrm.extractLsb' 3 3 = hint.reg)
    (hmode : In64BitMode t) (hf : DecoderFeatures t)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_1_Opcode_18 ip context).run s =
      (hint.form (BitVec.add ip 2#64) context (modrm.extractLsb' 6 2)
        (modrm.extractLsb' 0 3)).run t := by
  have hsel := selectLegacy1Opcode18_run_of_prefetch hint context modrm hmod hreg
  unfold Decode_Legacy_1_Opcode_18
  cases hint <;> simp only [PrefetchHint.index] at hsel <;> simp only [PrefetchHint.form] <;>
    decode_modrm_form s t ip hfetch hmode hf hsel

/-- With `mod ≠ 3` and `reg = 4` in 64-bit mode, opcode `0F 18`'s form selection picks form 13,
`NOP_MEMv_0F18r4`. -/
theorem selectLegacy1Opcode18_run_of_r4_memory (context : Instruction_Context)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 ≠ 3#2) (hreg : modrm.extractLsb' 3 3 = 4#3) :
    Select_Legacy_1_Opcode_18 context true modrm = .ok 13 := by
  simp [Select_Legacy_1_Opcode_18, x86_runtime, pure,
    Except.pure, hmod, hreg, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-`0F 18` decoder with `mod ≠ 3` and `reg = 4` runs `NOP_MEMv_0F18r4` from the state
`t` after the ModRM fetch (in 64-bit mode, decoder features answered), at `ip + 2` (the address
after the ModRM byte) with the ModRM `mod` and `rm` fields. -/
theorem decodeLegacy1Opcode18_run_of_r4_memory [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context) (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 ≠ 3#2)
    (hreg : modrm.extractLsb' 3 3 = 4#3)
    (hmode : In64BitMode t) (hf : DecoderFeatures t)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_1_Opcode_18 ip context).run s =
      (X86.Instructions.NOP_MEMv_0F18r4 (BitVec.add ip 2#64) context (modrm.extractLsb' 6 2)
        (modrm.extractLsb' 0 3)).run t := by
  unfold Decode_Legacy_1_Opcode_18
  decode_modrm_form s t ip hfetch hmode hf
    (selectLegacy1Opcode18_run_of_r4_memory context modrm hmod hreg)

/-- With `mod ≠ 3` and `reg = 5` in 64-bit mode, opcode `0F 18`'s form selection picks form 14,
`NOP_MEMv_0F18r5`. -/
theorem selectLegacy1Opcode18_run_of_r5_memory (context : Instruction_Context)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 ≠ 3#2) (hreg : modrm.extractLsb' 3 3 = 5#3) :
    Select_Legacy_1_Opcode_18 context true modrm = .ok 14 := by
  simp [Select_Legacy_1_Opcode_18, x86_runtime, pure,
    Except.pure, hmod, hreg, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-`0F 18` decoder with `mod ≠ 3` and `reg = 5` runs `NOP_MEMv_0F18r5` from the state
`t` after the ModRM fetch (in 64-bit mode, decoder features answered), at `ip + 2` (the address
after the ModRM byte) with the ModRM `mod` and `rm` fields. -/
theorem decodeLegacy1Opcode18_run_of_r5_memory [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context) (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 ≠ 3#2)
    (hreg : modrm.extractLsb' 3 3 = 5#3)
    (hmode : In64BitMode t) (hf : DecoderFeatures t)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_1_Opcode_18 ip context).run s =
      (X86.Instructions.NOP_MEMv_0F18r5 (BitVec.add ip 2#64) context (modrm.extractLsb' 6 2)
        (modrm.extractLsb' 0 3)).run t := by
  unfold Decode_Legacy_1_Opcode_18
  decode_modrm_form s t ip hfetch hmode hf
    (selectLegacy1Opcode18_run_of_r5_memory context modrm hmod hreg)

/-- With `mod ≠ 3` and `reg = 6` in 64-bit mode, opcode `0F 18`'s form selection picks form 15,
`NOP_MEMv_0F18r6`. -/
theorem selectLegacy1Opcode18_run_of_r6_memory (context : Instruction_Context)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 ≠ 3#2) (hreg : modrm.extractLsb' 3 3 = 6#3) :
    Select_Legacy_1_Opcode_18 context true modrm = .ok 15 := by
  simp [Select_Legacy_1_Opcode_18, x86_runtime, pure,
    Except.pure, hmod, hreg, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-`0F 18` decoder with `mod ≠ 3` and `reg = 6` runs `NOP_MEMv_0F18r6` from the state
`t` after the ModRM fetch (in 64-bit mode, decoder features answered), at `ip + 2` (the address
after the ModRM byte) with the ModRM `mod` and `rm` fields. -/
theorem decodeLegacy1Opcode18_run_of_r6_memory [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context) (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 ≠ 3#2)
    (hreg : modrm.extractLsb' 3 3 = 6#3)
    (hmode : In64BitMode t) (hf : DecoderFeatures t)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_1_Opcode_18 ip context).run s =
      (X86.Instructions.NOP_MEMv_0F18r6 (BitVec.add ip 2#64) context (modrm.extractLsb' 6 2)
        (modrm.extractLsb' 0 3)).run t := by
  unfold Decode_Legacy_1_Opcode_18
  decode_modrm_form s t ip hfetch hmode hf
    (selectLegacy1Opcode18_run_of_r6_memory context modrm hmod hreg)

/-- With `mod ≠ 3` and `reg = 7` in 64-bit mode, opcode `0F 18`'s form selection picks form 16,
`NOP_MEMv_0F18r7`. -/
theorem selectLegacy1Opcode18_run_of_r7_memory (context : Instruction_Context)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 ≠ 3#2) (hreg : modrm.extractLsb' 3 3 = 7#3) :
    Select_Legacy_1_Opcode_18 context true modrm = .ok 16 := by
  simp [Select_Legacy_1_Opcode_18, x86_runtime, pure,
    Except.pure, hmod, hreg, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-`0F 18` decoder with `mod ≠ 3` and `reg = 7` runs `NOP_MEMv_0F18r7` from the state
`t` after the ModRM fetch (in 64-bit mode, decoder features answered), at `ip + 2` (the address
after the ModRM byte) with the ModRM `mod` and `rm` fields. -/
theorem decodeLegacy1Opcode18_run_of_r7_memory [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context) (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 ≠ 3#2)
    (hreg : modrm.extractLsb' 3 3 = 7#3)
    (hmode : In64BitMode t) (hf : DecoderFeatures t)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_1_Opcode_18 ip context).run s =
      (X86.Instructions.NOP_MEMv_0F18r7 (BitVec.add ip 2#64) context (modrm.extractLsb' 6 2)
        (modrm.extractLsb' 0 3)).run t := by
  unfold Decode_Legacy_1_Opcode_18
  decode_modrm_form s t ip hfetch hmode hf
    (selectLegacy1Opcode18_run_of_r7_memory context modrm hmod hreg)

end X86Proofs
