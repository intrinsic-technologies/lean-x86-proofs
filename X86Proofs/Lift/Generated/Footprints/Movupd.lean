import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Movupd.Generated.MX.Triple
import X86Proofs.Instructions.Movupd.Generated.XM.Triple
import X86Proofs.Instructions.Movupd.Generated.XX.Triple
import X86Proofs.Instructions.Movupd.Generated.XXRev.Triple
import X86Proofs.Lift.Sse
import X86Proofs.Program.ReadWrite.Store

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem movupdXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movupdXmmXmmEffect p len dst src) ([.xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movupdXmmXmmEffect_local, by lift_reads [movupdXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movupdXmmXmmEffect_components]⟩

theorem movupdXmmXmmRevEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movupdXmmXmmRevEffect p len dst src) ([.xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movupdXmmXmmRevEffect_local, by lift_reads [movupdXmmXmmRevEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movupdXmmXmmRevEffect_components]⟩

theorem movupdXmmM128Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movupdXmmM128Effect p len dst am) (addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movupdXmmM128Effect_local, by lift_reads [movupdXmmM128Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movupdXmmM128Effect_components]⟩

theorem movupdM128XmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movupdM128XmmEffect p len src am) (([.xmm src] : List Reg) ++ addrRegs am) []
      [.rip] :=
  ⟨.ofLocal movupdM128XmmEffect_local, by lift_reads [movupdM128XmmEffect, storeEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movupdM128XmmEffect_components]⟩

end X86Proofs.Lift
