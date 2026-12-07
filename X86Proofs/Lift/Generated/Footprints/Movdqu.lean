import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Movdqu.Generated.MX.Triple
import X86Proofs.Instructions.Movdqu.Generated.XM.Triple
import X86Proofs.Instructions.Movdqu.Generated.XX.Triple
import X86Proofs.Instructions.Movdqu.Generated.XXRev.Triple
import X86Proofs.Lift.Sse
import X86Proofs.Program.ReadWrite.Store

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem movdquXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movdquXmmXmmEffect p len dst src) ([.xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movdquXmmXmmEffect_local, by lift_reads [movdquXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movdquXmmXmmEffect_components]⟩

theorem movdquXmmXmmRevEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movdquXmmXmmRevEffect p len dst src) ([.xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movdquXmmXmmRevEffect_local, by lift_reads [movdquXmmXmmRevEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movdquXmmXmmRevEffect_components]⟩

theorem movdquXmmM128Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movdquXmmM128Effect p len dst am) (addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movdquXmmM128Effect_local, by lift_reads [movdquXmmM128Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movdquXmmM128Effect_components]⟩

theorem movdquM128XmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movdquM128XmmEffect p len src am) (([.xmm src] : List Reg) ++ addrRegs am) []
      [.rip] :=
  ⟨.ofLocal movdquM128XmmEffect_local, by lift_reads [movdquM128XmmEffect, storeEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movdquM128XmmEffect_components]⟩

end X86Proofs.Lift
