import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Psllq.Generated.Imm8.Triple
import X86Proofs.Instructions.Psllq.Generated.XM.Triple
import X86Proofs.Instructions.Psllq.Generated.XX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem psllqXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (psllqXmmXmmEffect p len dst src) ([.xmm dst, .xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal psllqXmmXmmEffect_local, by lift_reads [psllqXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [psllqXmmXmmEffect_components]⟩

theorem psllqXmmM128Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (psllqXmmM128Effect p len dst am) (([.xmm dst] : List Reg) ++ addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal psllqXmmM128Effect_local, by lift_reads [psllqXmmM128Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [psllqXmmM128Effect_components]⟩

theorem psllqXmmImm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (psllqXmmImm8Effect p len dst imm) ([.xmm dst]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal psllqXmmImm8Effect_local, by lift_reads [psllqXmmImm8Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [psllqXmmImm8Effect_components]⟩

end X86Proofs.Lift
