import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Xorps.Generated.DataLoad.Triple
import X86Proofs.Instructions.Xorps.Triple
import X86Proofs.Instructions.XorpsLoad.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem xorpsXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (xorpsXmmXmmEffect p len dst src) ([.xmm dst, .xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal xorpsXmmXmmEffect_local, by lift_reads [xorpsXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [xorpsXmmXmmEffect_components]⟩

/-- `xorpsXmmXmmEffect` with its destination its source (`xor eax, eax`, `x ^^^ x = 0`) reads nothing. -/
theorem xorpsXmmXmmEffect_self_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (xorpsXmmXmmEffect p len dst dst) [] []
      [.xmm dst, .rip] :=
  ⟨.ofLocal xorpsXmmXmmEffect_local, by lift_reads [xorpsXmmXmmEffect, Operand.read_xmm128_get, BitVec.xor_self],
    by lift_closed, by lift_params, by lift_components [xorpsXmmXmmEffect_components]⟩

theorem xorpsXmmM128Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (xorpsXmmM128Effect p len dst am) (([.xmm dst] : List Reg) ++ addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal xorpsXmmM128Effect_local, by lift_reads [xorpsXmmM128Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [xorpsXmmM128Effect_components]⟩

end X86Proofs.Lift
