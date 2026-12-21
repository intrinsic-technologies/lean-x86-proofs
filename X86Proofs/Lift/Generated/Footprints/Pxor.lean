import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Pxor.Generated.XM.Triple
import X86Proofs.Instructions.Pxor.Generated.XX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem pxorXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (pxorXmmXmmEffect p len dst src) ([.xmm dst, .xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal pxorXmmXmmEffect_local, by lift_reads [pxorXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [pxorXmmXmmEffect_components]⟩

/-- `pxorXmmXmmEffect` with its destination its source (`xor eax, eax`, `x ^^^ x = 0`) reads nothing. -/
theorem pxorXmmXmmEffect_self_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (pxorXmmXmmEffect p len dst dst) [] []
      [.xmm dst, .rip] :=
  ⟨.ofLocal pxorXmmXmmEffect_local, by lift_reads [pxorXmmXmmEffect, Operand.read_xmm128_get, BitVec.xor_self],
    by lift_closed, by lift_params, by lift_components [pxorXmmXmmEffect_components]⟩

theorem pxorXmmM128Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (pxorXmmM128Effect p len dst am) (([.xmm dst] : List Reg) ++ addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal pxorXmmM128Effect_local, by lift_reads [pxorXmmM128Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [pxorXmmM128Effect_components]⟩

end X86Proofs.Lift
