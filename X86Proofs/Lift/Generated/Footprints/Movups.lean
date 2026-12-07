import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Movups.Generated.MX.Triple
import X86Proofs.Instructions.Movups.Generated.XM.Triple
import X86Proofs.Instructions.Movups.Generated.XX.Triple
import X86Proofs.Instructions.Movups.Generated.XXRev.Triple
import X86Proofs.Instructions.Movups.Triple
import X86Proofs.Lift.Sse
import X86Proofs.Program.ReadWrite.Store

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem movupsXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movupsXmmXmmEffect p len dst src) ([.xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movupsXmmXmmEffect_local, by lift_reads [movupsXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movupsXmmXmmEffect_components]⟩

theorem movupsXmmXmmRevEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movupsXmmXmmRevEffect p len dst src) ([.xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movupsXmmXmmRevEffect_local, by lift_reads [movupsXmmXmmRevEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movupsXmmXmmRevEffect_components]⟩

theorem movupsM128XmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movupsM128XmmEffect p len src am) (([.xmm src] : List Reg) ++ addrRegs am) []
      [.rip] :=
  ⟨.ofLocal movupsM128XmmEffect_local, by lift_reads [movupsM128XmmEffect, storeEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movupsM128XmmEffect_components]⟩

theorem movupsXmmM128Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movupsXmmM128Effect p len dst am) (addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movupsXmmM128Effect_local, by lift_reads [movupsXmmM128Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movupsXmmM128Effect_components]⟩

end X86Proofs.Lift
