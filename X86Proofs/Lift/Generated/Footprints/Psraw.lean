import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Psraw.Generated.Imm8.Triple
import X86Proofs.Instructions.Psraw.Generated.XM.Triple
import X86Proofs.Instructions.Psraw.Generated.XX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem psrawXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (psrawXmmXmmEffect p len dst src) ([.xmm dst, .xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal psrawXmmXmmEffect_local, by lift_reads [psrawXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [psrawXmmXmmEffect_components]⟩

theorem psrawXmmM128Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (psrawXmmM128Effect p len dst am) (([.xmm dst] : List Reg) ++ addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal psrawXmmM128Effect_local, by lift_reads [psrawXmmM128Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [psrawXmmM128Effect_components]⟩

theorem psrawXmmImm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (psrawXmmImm8Effect p len dst imm) ([.xmm dst]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal psrawXmmImm8Effect_local, by lift_reads [psrawXmmImm8Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [psrawXmmImm8Effect_components]⟩

end X86Proofs.Lift
