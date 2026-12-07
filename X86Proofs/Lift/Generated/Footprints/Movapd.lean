import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Movapd.Generated.MX.Triple
import X86Proofs.Instructions.Movapd.Generated.XM.Triple
import X86Proofs.Instructions.Movapd.Generated.XX.Triple
import X86Proofs.Instructions.Movapd.Generated.XXRev.Triple
import X86Proofs.Lift.Sse
import X86Proofs.Program.ReadWrite.Store

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem movapdXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movapdXmmXmmEffect p len dst src) ([.xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movapdXmmXmmEffect_local, by lift_reads [movapdXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movapdXmmXmmEffect_components]⟩

theorem movapdXmmXmmRevEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movapdXmmXmmRevEffect p len dst src) ([.xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movapdXmmXmmRevEffect_local, by lift_reads [movapdXmmXmmRevEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movapdXmmXmmRevEffect_components]⟩

theorem movapdXmmM128Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movapdXmmM128Effect p len dst am) (addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movapdXmmM128Effect_local, by lift_reads [movapdXmmM128Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movapdXmmM128Effect_components]⟩

theorem movapdM128XmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movapdM128XmmEffect p len src am) (([.xmm src] : List Reg) ++ addrRegs am) []
      [.rip] :=
  ⟨.ofLocal movapdM128XmmEffect_local, by lift_reads [movapdM128XmmEffect, storeEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movapdM128XmmEffect_components]⟩

end X86Proofs.Lift
