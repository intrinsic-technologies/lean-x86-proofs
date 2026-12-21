import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Xorpd.Generated.DataLoad.Triple
import X86Proofs.Instructions.Xorpd.Generated.XM.Triple
import X86Proofs.Instructions.Xorpd.Generated.XX.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem xorpdXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (xorpdXmmXmmEffect p len dst src) ([.xmm dst, .xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal xorpdXmmXmmEffect_local, by lift_reads [xorpdXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [xorpdXmmXmmEffect_components]⟩

/-- `xorpdXmmXmmEffect` with its destination its source (`xor eax, eax`, `x ^^^ x = 0`) reads nothing. -/
theorem xorpdXmmXmmEffect_self_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) :
    EffectFootprint (σ := σ) p (xorpdXmmXmmEffect p len dst dst) [] []
      [.xmm dst, .rip] :=
  ⟨.ofLocal xorpdXmmXmmEffect_local, by lift_reads [xorpdXmmXmmEffect, Operand.read_xmm128_get, BitVec.xor_self],
    by lift_closed, by lift_params, by lift_components [xorpdXmmXmmEffect_components]⟩

theorem xorpdXmmM128Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (xorpdXmmM128Effect p len dst am) (([.xmm dst] : List Reg) ++ addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal xorpdXmmM128Effect_local, by lift_reads [xorpdXmmM128Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [xorpdXmmM128Effect_components]⟩

end X86Proofs.Lift
