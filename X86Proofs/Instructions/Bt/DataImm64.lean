import X86Proofs.Step.AfterStep
import X86Proofs.Program.ReadWrite.Rmw
import X86Proofs.Instructions.Bt.Operation

set_option autoImplicit false

namespace X86Proofs

open X86 X86.Machine X86.Helpers X86.UserProcess

def bitWriteEffect (update : BitVec 64 → BitVec 64 → BitVec 64) {τ : Type} [PhysicalMemory τ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8)
    (s : X86.State τ) : Effect :=
  let a := am.addr s (p + BitVec.ofNat 64 len)
  let old := (Operand.mem a : Operand 64).read s
  let offset := imm.signExtend 64
  ⟨p + BitVec.ofNat 64 len, [⟨(Operand.mem a : Operand 64), update old offset⟩],
    some (btFlags (StatusFlags.ofRFLAGS s.RFLAGS) old offset)⟩

variable {update : BitVec 64 → BitVec 64 → BitVec 64}

theorem bitWriteEffect_components {τ : Type} [PhysicalMemory τ] (p : BitVec 64) (len : Nat) (am : AddrMode) (imm : BitVec 8)
    (s : X86.State τ) : (bitWriteEffect update p len am imm s).components = [.mem (am.addr s (p + BitVec.ofNat 64 len)) 8, .flags, .rip] := by
  simp [bitWriteEffect, Effect.components]

theorem bitWriteEffect_local {τ : Type} [PhysicalMemory τ] {p : BitVec 64} {len : Nat} {am : AddrMode} {imm : BitVec 8} :
    Effect.Local (σ:=τ) (bitWriteEffect update p len am imm) := by
  effect_local [bitWriteEffect,btFlags]

end X86Proofs
