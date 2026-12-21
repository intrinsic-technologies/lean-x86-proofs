import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Psrlw.Generated.Imm8.Triple
import X86Proofs.Instructions.Psrlw.Generated.XM.Triple
import X86Proofs.Instructions.Psrlw.Generated.XX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem psrlwXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (psrlwXmmXmmEffect p len dst src) ([.xmm dst, .xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal psrlwXmmXmmEffect_local, by lift_reads [psrlwXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [psrlwXmmXmmEffect_components]⟩

theorem psrlwXmmM128Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (psrlwXmmM128Effect p len dst am) (([.xmm dst] : List Reg) ++ addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal psrlwXmmM128Effect_local, by lift_reads [psrlwXmmM128Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [psrlwXmmM128Effect_components]⟩

theorem psrlwXmmImm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (psrlwXmmImm8Effect p len dst imm) ([.xmm dst]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal psrlwXmmImm8Effect_local, by lift_reads [psrlwXmmImm8Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [psrlwXmmImm8Effect_components]⟩

end X86Proofs.Lift
