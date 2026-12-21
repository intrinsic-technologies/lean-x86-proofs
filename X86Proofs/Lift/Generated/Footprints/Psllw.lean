import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Psllw.Generated.Imm8.Triple
import X86Proofs.Instructions.Psllw.Generated.XM.Triple
import X86Proofs.Instructions.Psllw.Generated.XX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem psllwXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (psllwXmmXmmEffect p len dst src) ([.xmm dst, .xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal psllwXmmXmmEffect_local, by lift_reads [psllwXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [psllwXmmXmmEffect_components]⟩

theorem psllwXmmM128Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (psllwXmmM128Effect p len dst am) (([.xmm dst] : List Reg) ++ addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal psllwXmmM128Effect_local, by lift_reads [psllwXmmM128Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [psllwXmmM128Effect_components]⟩

theorem psllwXmmImm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (psllwXmmImm8Effect p len dst imm) ([.xmm dst]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal psllwXmmImm8Effect_local, by lift_reads [psllwXmmImm8Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [psllwXmmImm8Effect_components]⟩

end X86Proofs.Lift
