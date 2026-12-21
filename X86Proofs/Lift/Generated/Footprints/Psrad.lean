import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Psrad.Generated.Imm8.Triple
import X86Proofs.Instructions.Psrad.Generated.XM.Triple
import X86Proofs.Instructions.Psrad.Generated.XX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem psradXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (psradXmmXmmEffect p len dst src) ([.xmm dst, .xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal psradXmmXmmEffect_local, by lift_reads [psradXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [psradXmmXmmEffect_components]⟩

theorem psradXmmM128Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (psradXmmM128Effect p len dst am) (([.xmm dst] : List Reg) ++ addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal psradXmmM128Effect_local, by lift_reads [psradXmmM128Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [psradXmmM128Effect_components]⟩

theorem psradXmmImm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (psradXmmImm8Effect p len dst imm) ([.xmm dst]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal psradXmmImm8Effect_local, by lift_reads [psradXmmImm8Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [psradXmmImm8Effect_components]⟩

end X86Proofs.Lift
