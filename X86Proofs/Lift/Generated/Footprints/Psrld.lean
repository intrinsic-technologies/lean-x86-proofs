import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Psrld.Generated.Imm8.Triple
import X86Proofs.Instructions.Psrld.Generated.XM.Triple
import X86Proofs.Instructions.Psrld.Generated.XX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem psrldXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (psrldXmmXmmEffect p len dst src) ([.xmm dst, .xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal psrldXmmXmmEffect_local, by lift_reads [psrldXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [psrldXmmXmmEffect_components]⟩

theorem psrldXmmM128Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (psrldXmmM128Effect p len dst am) (([.xmm dst] : List Reg) ++ addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal psrldXmmM128Effect_local, by lift_reads [psrldXmmM128Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [psrldXmmM128Effect_components]⟩

theorem psrldXmmImm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (psrldXmmImm8Effect p len dst imm) ([.xmm dst]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal psrldXmmImm8Effect_local, by lift_reads [psrldXmmImm8Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [psrldXmmImm8Effect_components]⟩

end X86Proofs.Lift
