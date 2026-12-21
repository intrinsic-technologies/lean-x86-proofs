import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Psrlq.Generated.Imm8.Triple
import X86Proofs.Instructions.Psrlq.Generated.XM.Triple
import X86Proofs.Instructions.Psrlq.Generated.XX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem psrlqXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (psrlqXmmXmmEffect p len dst src) ([.xmm dst, .xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal psrlqXmmXmmEffect_local, by lift_reads [psrlqXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [psrlqXmmXmmEffect_components]⟩

theorem psrlqXmmM128Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (psrlqXmmM128Effect p len dst am) (([.xmm dst] : List Reg) ++ addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal psrlqXmmM128Effect_local, by lift_reads [psrlqXmmM128Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [psrlqXmmM128Effect_components]⟩

theorem psrlqXmmImm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (psrlqXmmImm8Effect p len dst imm) ([.xmm dst]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal psrlqXmmImm8Effect_local, by lift_reads [psrlqXmmImm8Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [psrlqXmmImm8Effect_components]⟩

end X86Proofs.Lift
