import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Pslld.Generated.Imm8.Triple
import X86Proofs.Instructions.Pslld.Generated.XM.Triple
import X86Proofs.Instructions.Pslld.Generated.XX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem pslldXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (pslldXmmXmmEffect p len dst src) ([.xmm dst, .xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal pslldXmmXmmEffect_local, by lift_reads [pslldXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [pslldXmmXmmEffect_components]⟩

theorem pslldXmmM128Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (pslldXmmM128Effect p len dst am) (([.xmm dst] : List Reg) ++ addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal pslldXmmM128Effect_local, by lift_reads [pslldXmmM128Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [pslldXmmM128Effect_components]⟩

theorem pslldXmmImm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (pslldXmmImm8Effect p len dst imm) ([.xmm dst]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal pslldXmmImm8Effect_local, by lift_reads [pslldXmmImm8Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [pslldXmmImm8Effect_components]⟩

end X86Proofs.Lift
