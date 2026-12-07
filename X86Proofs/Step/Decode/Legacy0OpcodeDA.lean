import X86Proofs.Step.Decode

/-!
# Opcode `DA`: x87 `m32int` arithmetic, FCMOVB/E/BE/U, FUCOMPP

The one place that looks inside lean-x86's opcode-`DA` decoder (`Decode_Legacy_0_Opcode_DA`) and its
form selection (`Select_Legacy_0_Opcode_DA`), architecture rule 5. The decoder is total (`SpecM`)
and passes the opcode byte to the x87 forms (for FOP). For each register form
(`mod = 3`) the library uses, a `selectLegacy0OpcodeDA_run_of_r<reg>[_rm<rm>]_register` lemma gives
the form the selection picks, and a `decodeLegacy0OpcodeDA_run_of_…` lemma runs the decoder (from
the ModRM fetch at `ip + 1`) to the call of that form at `ip + 2` (`decode_modrm_form`). Register
forms with an ST(i) operand are chosen by `mod` and `reg`; the others also by `rm`. Memory forms
(`mod ≠ 3`) are chosen by `reg` alone: `selectLegacy0OpcodeDA_run_of_r<reg>_memory` and
`decodeLegacy0OpcodeDA_run_of_r<reg>_memory`.
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ] [Translate_Linear_To_Physical.Semantics σ]

/-- With `mod = 3`, `reg = 0` in 64-bit mode, opcode DA's form selection picks form
4, `FCMOVB_ST0_X87`. -/
theorem selectLegacy0OpcodeDA_run_of_r0_register (context : Instruction_Context)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2)
    (hreg : modrm.extractLsb' 3 3 = 0#3) :
    Select_Legacy_0_Opcode_DA context true modrm = .ok 4 := by
  simp [Select_Legacy_0_Opcode_DA, x86_runtime,
    pure, Except.pure, hmod, hreg, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-DA decoder on a ModRM byte selecting `FCMOVB_ST0_X87` runs that form from the state
after
the ModRM fetch, at `ip + 2`. -/
theorem decodeLegacy0OpcodeDA_run_of_r0_register [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context) (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2)
    (hreg : modrm.extractLsb' 3 3 = 0#3)
    (hmode : In64BitMode t) (hf : DecoderFeatures t)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_0_Opcode_DA ip context 0xDA).run s =
      (X86.Instructions.FCMOVB_ST0_X87 (BitVec.add ip 2#64) context (modrm.extractLsb' 6 2)
        (modrm.extractLsb' 3 3) (modrm.extractLsb' 0 3) 0xDA).run t := by
  unfold Decode_Legacy_0_Opcode_DA
  decode_modrm_form s t ip hfetch hmode hf
    (selectLegacy0OpcodeDA_run_of_r0_register context modrm hmod
        hreg)

/-- With `mod = 3`, `reg = 1` in 64-bit mode, opcode DA's form selection picks form
5, `FCMOVE_ST0_X87`. -/
theorem selectLegacy0OpcodeDA_run_of_r1_register (context : Instruction_Context)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2)
    (hreg : modrm.extractLsb' 3 3 = 1#3) :
    Select_Legacy_0_Opcode_DA context true modrm = .ok 5 := by
  simp [Select_Legacy_0_Opcode_DA, x86_runtime,
    pure, Except.pure, hmod, hreg, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-DA decoder on a ModRM byte selecting `FCMOVE_ST0_X87` runs that form from the state
after
the ModRM fetch, at `ip + 2`. -/
theorem decodeLegacy0OpcodeDA_run_of_r1_register [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context) (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2)
    (hreg : modrm.extractLsb' 3 3 = 1#3)
    (hmode : In64BitMode t) (hf : DecoderFeatures t)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_0_Opcode_DA ip context 0xDA).run s =
      (X86.Instructions.FCMOVE_ST0_X87 (BitVec.add ip 2#64) context (modrm.extractLsb' 6 2)
        (modrm.extractLsb' 3 3) (modrm.extractLsb' 0 3) 0xDA).run t := by
  unfold Decode_Legacy_0_Opcode_DA
  decode_modrm_form s t ip hfetch hmode hf
    (selectLegacy0OpcodeDA_run_of_r1_register context modrm hmod
        hreg)

/-- With `mod = 3`, `reg = 2` in 64-bit mode, opcode DA's form selection picks form
6, `FCMOVBE_ST0_X87`. -/
theorem selectLegacy0OpcodeDA_run_of_r2_register (context : Instruction_Context)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2)
    (hreg : modrm.extractLsb' 3 3 = 2#3) :
    Select_Legacy_0_Opcode_DA context true modrm = .ok 6 := by
  simp [Select_Legacy_0_Opcode_DA, x86_runtime,
    pure, Except.pure, hmod, hreg, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-DA decoder on a ModRM byte selecting `FCMOVBE_ST0_X87` runs that form from the state
after
the ModRM fetch, at `ip + 2`. -/
theorem decodeLegacy0OpcodeDA_run_of_r2_register [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context) (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2)
    (hreg : modrm.extractLsb' 3 3 = 2#3)
    (hmode : In64BitMode t) (hf : DecoderFeatures t)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_0_Opcode_DA ip context 0xDA).run s =
      (X86.Instructions.FCMOVBE_ST0_X87 (BitVec.add ip 2#64) context (modrm.extractLsb' 6 2)
        (modrm.extractLsb' 3 3) (modrm.extractLsb' 0 3) 0xDA).run t := by
  unfold Decode_Legacy_0_Opcode_DA
  decode_modrm_form s t ip hfetch hmode hf
    (selectLegacy0OpcodeDA_run_of_r2_register context modrm hmod
        hreg)

/-- With `mod = 3`, `reg = 3` in 64-bit mode, opcode DA's form selection picks form
7, `FCMOVU_ST0_X87`. -/
theorem selectLegacy0OpcodeDA_run_of_r3_register (context : Instruction_Context)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2)
    (hreg : modrm.extractLsb' 3 3 = 3#3) :
    Select_Legacy_0_Opcode_DA context true modrm = .ok 7 := by
  simp [Select_Legacy_0_Opcode_DA, x86_runtime,
    pure, Except.pure, hmod, hreg, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-DA decoder on a ModRM byte selecting `FCMOVU_ST0_X87` runs that form from the state
after
the ModRM fetch, at `ip + 2`. -/
theorem decodeLegacy0OpcodeDA_run_of_r3_register [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context) (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2)
    (hreg : modrm.extractLsb' 3 3 = 3#3)
    (hmode : In64BitMode t) (hf : DecoderFeatures t)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_0_Opcode_DA ip context 0xDA).run s =
      (X86.Instructions.FCMOVU_ST0_X87 (BitVec.add ip 2#64) context (modrm.extractLsb' 6 2)
        (modrm.extractLsb' 3 3) (modrm.extractLsb' 0 3) 0xDA).run t := by
  unfold Decode_Legacy_0_Opcode_DA
  decode_modrm_form s t ip hfetch hmode hf
    (selectLegacy0OpcodeDA_run_of_r3_register context modrm hmod
        hreg)

/-- With `mod = 3`, `reg = 5`, `rm = 1` in 64-bit mode, opcode DA's form selection picks form
8, `FUCOMPP`. -/
theorem selectLegacy0OpcodeDA_run_of_r5_rm1_register (context : Instruction_Context)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2)
    (hreg : modrm.extractLsb' 3 3 = 5#3) (hrm : modrm.extractLsb' 0 3 = 1#3) :
    Select_Legacy_0_Opcode_DA context true modrm = .ok 8 := by
  simp [Select_Legacy_0_Opcode_DA, x86_runtime,
    pure, Except.pure, hmod, hreg, hrm, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-DA decoder on a ModRM byte selecting `FUCOMPP` runs that form from the state after
the ModRM fetch, at `ip + 2`. -/
theorem decodeLegacy0OpcodeDA_run_of_r5_rm1_register [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context) (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 = 3#2)
    (hreg : modrm.extractLsb' 3 3 = 5#3) (hrm : modrm.extractLsb' 0 3 = 1#3)
    (hmode : In64BitMode t) (hf : DecoderFeatures t)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_0_Opcode_DA ip context 0xDA).run s =
      (X86.Instructions.FUCOMPP (BitVec.add ip 2#64) context (modrm.extractLsb' 6 2)
        (modrm.extractLsb' 3 3) (modrm.extractLsb' 0 3) 0xDA).run t := by
  unfold Decode_Legacy_0_Opcode_DA
  decode_modrm_form s t ip hfetch hmode hf
    (selectLegacy0OpcodeDA_run_of_r5_rm1_register context modrm hmod
        hreg hrm)

/-- With `mod ≠ 3`, `reg = 0` in 64-bit mode, opcode DA's form selection picks form
1, `FIADD_ST0_MEMmem32int`. -/
theorem selectLegacy0OpcodeDA_run_of_r0_memory (context : Instruction_Context)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 ≠ 3#2)
    (hreg : modrm.extractLsb' 3 3 = 0#3) :
    Select_Legacy_0_Opcode_DA context true modrm = .ok 1 := by
  simp [Select_Legacy_0_Opcode_DA, x86_runtime,
    pure, Except.pure, hmod, hreg, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-DA decoder on a memory ModRM byte selecting `FIADD_ST0_MEMmem32int` runs that form
from the state after the ModRM fetch, at `ip + 2`. -/
theorem decodeLegacy0OpcodeDA_run_of_r0_memory [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context) (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 ≠ 3#2)
    (hreg : modrm.extractLsb' 3 3 = 0#3)
    (hmode : In64BitMode t) (hf : DecoderFeatures t)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_0_Opcode_DA ip context 0xDA).run s =
      (X86.Instructions.FIADD_ST0_MEMmem32int (BitVec.add ip 2#64) context (modrm.extractLsb' 6 2)
          (modrm.extractLsb' 3 3) (modrm.extractLsb' 0 3) 0xDA).run t := by
  unfold Decode_Legacy_0_Opcode_DA
  decode_modrm_form s t ip hfetch hmode hf
    (selectLegacy0OpcodeDA_run_of_r0_memory context modrm hmod
        hreg)

/-- With `mod ≠ 3`, `reg = 1` in 64-bit mode, opcode DA's form selection picks form
3, `FIMUL_ST0_MEMmem32int`. -/
theorem selectLegacy0OpcodeDA_run_of_r1_memory (context : Instruction_Context)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 ≠ 3#2)
    (hreg : modrm.extractLsb' 3 3 = 1#3) :
    Select_Legacy_0_Opcode_DA context true modrm = .ok 3 := by
  simp [Select_Legacy_0_Opcode_DA, x86_runtime,
    pure, Except.pure, hmod, hreg, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-DA decoder on a memory ModRM byte selecting `FIMUL_ST0_MEMmem32int` runs that form
from the state after the ModRM fetch, at `ip + 2`. -/
theorem decodeLegacy0OpcodeDA_run_of_r1_memory [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context) (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 ≠ 3#2)
    (hreg : modrm.extractLsb' 3 3 = 1#3)
    (hmode : In64BitMode t) (hf : DecoderFeatures t)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_0_Opcode_DA ip context 0xDA).run s =
      (X86.Instructions.FIMUL_ST0_MEMmem32int (BitVec.add ip 2#64) context (modrm.extractLsb' 6 2)
          (modrm.extractLsb' 3 3) (modrm.extractLsb' 0 3) 0xDA).run t := by
  unfold Decode_Legacy_0_Opcode_DA
  decode_modrm_form s t ip hfetch hmode hf
    (selectLegacy0OpcodeDA_run_of_r1_memory context modrm hmod
        hreg)

/-- With `mod ≠ 3`, `reg = 2` in 64-bit mode, opcode DA's form selection picks form
9, `FICOM_ST0_MEMmem32int`. -/
theorem selectLegacy0OpcodeDA_run_of_r2_memory (context : Instruction_Context)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 ≠ 3#2)
    (hreg : modrm.extractLsb' 3 3 = 2#3) :
    Select_Legacy_0_Opcode_DA context true modrm = .ok 9 := by
  simp [Select_Legacy_0_Opcode_DA, x86_runtime,
    pure, Except.pure, hmod, hreg, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-DA decoder on a memory ModRM byte selecting `FICOM_ST0_MEMmem32int` runs that form
from the state after the ModRM fetch, at `ip + 2`. -/
theorem decodeLegacy0OpcodeDA_run_of_r2_memory [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context) (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 ≠ 3#2)
    (hreg : modrm.extractLsb' 3 3 = 2#3)
    (hmode : In64BitMode t) (hf : DecoderFeatures t)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_0_Opcode_DA ip context 0xDA).run s =
      (X86.Instructions.FICOM_ST0_MEMmem32int (BitVec.add ip 2#64) context (modrm.extractLsb' 6 2)
          (modrm.extractLsb' 3 3) (modrm.extractLsb' 0 3) 0xDA).run t := by
  unfold Decode_Legacy_0_Opcode_DA
  decode_modrm_form s t ip hfetch hmode hf
    (selectLegacy0OpcodeDA_run_of_r2_memory context modrm hmod
        hreg)

/-- With `mod ≠ 3`, `reg = 3` in 64-bit mode, opcode DA's form selection picks form
10, `FICOMP_ST0_MEMmem32int`. -/
theorem selectLegacy0OpcodeDA_run_of_r3_memory (context : Instruction_Context)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 ≠ 3#2)
    (hreg : modrm.extractLsb' 3 3 = 3#3) :
    Select_Legacy_0_Opcode_DA context true modrm = .ok 10 := by
  simp [Select_Legacy_0_Opcode_DA, x86_runtime,
    pure, Except.pure, hmod, hreg, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-DA decoder on a memory ModRM byte selecting `FICOMP_ST0_MEMmem32int` runs that form
from the state after the ModRM fetch, at `ip + 2`. -/
theorem decodeLegacy0OpcodeDA_run_of_r3_memory [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context) (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 ≠ 3#2)
    (hreg : modrm.extractLsb' 3 3 = 3#3)
    (hmode : In64BitMode t) (hf : DecoderFeatures t)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_0_Opcode_DA ip context 0xDA).run s =
      (X86.Instructions.FICOMP_ST0_MEMmem32int (BitVec.add ip 2#64) context (modrm.extractLsb' 6 2)
          (modrm.extractLsb' 3 3) (modrm.extractLsb' 0 3) 0xDA).run t := by
  unfold Decode_Legacy_0_Opcode_DA
  decode_modrm_form s t ip hfetch hmode hf
    (selectLegacy0OpcodeDA_run_of_r3_memory context modrm hmod
        hreg)

/-- With `mod ≠ 3`, `reg = 4` in 64-bit mode, opcode DA's form selection picks form
2, `FISUB_ST0_MEMmem32int`. -/
theorem selectLegacy0OpcodeDA_run_of_r4_memory (context : Instruction_Context)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 ≠ 3#2)
    (hreg : modrm.extractLsb' 3 3 = 4#3) :
    Select_Legacy_0_Opcode_DA context true modrm = .ok 2 := by
  simp [Select_Legacy_0_Opcode_DA, x86_runtime,
    pure, Except.pure, hmod, hreg, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-DA decoder on a memory ModRM byte selecting `FISUB_ST0_MEMmem32int` runs that form
from the state after the ModRM fetch, at `ip + 2`. -/
theorem decodeLegacy0OpcodeDA_run_of_r4_memory [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context) (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 ≠ 3#2)
    (hreg : modrm.extractLsb' 3 3 = 4#3)
    (hmode : In64BitMode t) (hf : DecoderFeatures t)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_0_Opcode_DA ip context 0xDA).run s =
      (X86.Instructions.FISUB_ST0_MEMmem32int (BitVec.add ip 2#64) context (modrm.extractLsb' 6 2)
          (modrm.extractLsb' 3 3) (modrm.extractLsb' 0 3) 0xDA).run t := by
  unfold Decode_Legacy_0_Opcode_DA
  decode_modrm_form s t ip hfetch hmode hf
    (selectLegacy0OpcodeDA_run_of_r4_memory context modrm hmod
        hreg)

/-- With `mod ≠ 3`, `reg = 5` in 64-bit mode, opcode DA's form selection picks form
11, `FISUBR_ST0_MEMmem32int`. -/
theorem selectLegacy0OpcodeDA_run_of_r5_memory (context : Instruction_Context)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 ≠ 3#2)
    (hreg : modrm.extractLsb' 3 3 = 5#3) :
    Select_Legacy_0_Opcode_DA context true modrm = .ok 11 := by
  simp [Select_Legacy_0_Opcode_DA, x86_runtime,
    pure, Except.pure, hmod, hreg, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-DA decoder on a memory ModRM byte selecting `FISUBR_ST0_MEMmem32int` runs that form
from the state after the ModRM fetch, at `ip + 2`. -/
theorem decodeLegacy0OpcodeDA_run_of_r5_memory [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context) (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 ≠ 3#2)
    (hreg : modrm.extractLsb' 3 3 = 5#3)
    (hmode : In64BitMode t) (hf : DecoderFeatures t)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_0_Opcode_DA ip context 0xDA).run s =
      (X86.Instructions.FISUBR_ST0_MEMmem32int (BitVec.add ip 2#64) context (modrm.extractLsb' 6 2)
          (modrm.extractLsb' 3 3) (modrm.extractLsb' 0 3) 0xDA).run t := by
  unfold Decode_Legacy_0_Opcode_DA
  decode_modrm_form s t ip hfetch hmode hf
    (selectLegacy0OpcodeDA_run_of_r5_memory context modrm hmod
        hreg)

/-- With `mod ≠ 3`, `reg = 6` in 64-bit mode, opcode DA's form selection picks form
12, `FIDIV_ST0_MEMmem32int`. -/
theorem selectLegacy0OpcodeDA_run_of_r6_memory (context : Instruction_Context)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 ≠ 3#2)
    (hreg : modrm.extractLsb' 3 3 = 6#3) :
    Select_Legacy_0_Opcode_DA context true modrm = .ok 12 := by
  simp [Select_Legacy_0_Opcode_DA, x86_runtime,
    pure, Except.pure, hmod, hreg, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-DA decoder on a memory ModRM byte selecting `FIDIV_ST0_MEMmem32int` runs that form
from the state after the ModRM fetch, at `ip + 2`. -/
theorem decodeLegacy0OpcodeDA_run_of_r6_memory [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context) (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 ≠ 3#2)
    (hreg : modrm.extractLsb' 3 3 = 6#3)
    (hmode : In64BitMode t) (hf : DecoderFeatures t)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_0_Opcode_DA ip context 0xDA).run s =
      (X86.Instructions.FIDIV_ST0_MEMmem32int (BitVec.add ip 2#64) context (modrm.extractLsb' 6 2)
          (modrm.extractLsb' 3 3) (modrm.extractLsb' 0 3) 0xDA).run t := by
  unfold Decode_Legacy_0_Opcode_DA
  decode_modrm_form s t ip hfetch hmode hf
    (selectLegacy0OpcodeDA_run_of_r6_memory context modrm hmod
        hreg)

/-- With `mod ≠ 3`, `reg = 7` in 64-bit mode, opcode DA's form selection picks form
13, `FIDIVR_ST0_MEMmem32int`. -/
theorem selectLegacy0OpcodeDA_run_of_r7_memory (context : Instruction_Context)
    (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 ≠ 3#2)
    (hreg : modrm.extractLsb' 3 3 = 7#3) :
    Select_Legacy_0_Opcode_DA context true modrm = .ok 13 := by
  simp [Select_Legacy_0_Opcode_DA, x86_runtime,
    pure, Except.pure, hmod, hreg, HAnd.hAnd, AndOp.and, strictAnd]

/-- The opcode-DA decoder on a memory ModRM byte selecting `FIDIVR_ST0_MEMmem32int` runs that form
from the state after the ModRM fetch, at `ip + 2`. -/
theorem decodeLegacy0OpcodeDA_run_of_r7_memory [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (context : Instruction_Context) (modrm : BitVec 8) (hmod : modrm.extractLsb' 6 2 ≠ 3#2)
    (hreg : modrm.extractLsb' 3 3 = 7#3)
    (hmode : In64BitMode t) (hf : DecoderFeatures t)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_0_Opcode_DA ip context 0xDA).run s =
      (X86.Instructions.FIDIVR_ST0_MEMmem32int (BitVec.add ip 2#64) context (modrm.extractLsb' 6 2)
          (modrm.extractLsb' 3 3) (modrm.extractLsb' 0 3) 0xDA).run t := by
  unfold Decode_Legacy_0_Opcode_DA
  decode_modrm_form s t ip hfetch hmode hf
    (selectLegacy0OpcodeDA_run_of_r7_memory context modrm hmod
        hreg)

end X86Proofs
