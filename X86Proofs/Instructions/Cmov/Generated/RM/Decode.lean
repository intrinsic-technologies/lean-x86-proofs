import X86Proofs.Step.MemOperand
import X86Proofs.Step.Escape
import X86Proofs.Step.Decode.Legacy1Opcode40

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem decodeLegacy1_run_of_cmov_memory [Bindings] [MemoryModel σ] (s : X86.State σ)
    (h : ReadyToStep s)
    (bytes : List UInt8) (j : Nat) (cc : BitVec 4) (modrm : UInt8)
    (hmod : modrmMod modrm ≠ 3)
    (hcode : BytesAt s s.RIP bytes) (hlow : s.RIP.toNat + bytes.length ≤ memoryLimit σ)
    (hop : bytes[j]? = some (cmovOpcode cc)) (hm : bytes[j + 1]? = some modrm) (hj : j + 1 < 15)
    (ctx : Instruction_Context) (hrex2 : ctx.rex2_prefix_present = false) :
    (Decode_Legacy_1 (BitVec.add s.RIP (BitVec.ofNat 64 j)) ctx).run
        (afterFetches (beforeFetch s) (j + 1)) =
      some ((X86.Instructions.CMOVO_GPRv_MEMv (BitVec.add s.RIP (BitVec.ofNat 64 (j + 2))) ctx
        (modrmMod modrm) (modrmReg modrm) (modrmRm modrm)
          (cmovOpcode cc).toBitVec).run (afterFetches (beforeFetch s) (j + 3))) := by
  rw [← add_ofNat_add]
  exact decodeLegacy1_run_of_modrm_at s h bytes j (cmovOpcode cc) modrm hcode hlow hop hm hj ctx
    _ _ (fun a u hf hmode =>
      decodeLegacy1_run_of_cmovOpcode a u _ ctx hrex2 hmode _ (cmovOpcode_mem cc) hf)
    (fun a u hf hmode hfe =>
      decodeLegacy1Opcode40_run_of_memory a u _ ctx _ _ hmod hmode hfe hf)

end X86Proofs
