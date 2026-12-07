import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Movdqa.Generated.MX.Triple
import X86Proofs.Instructions.Movdqa.Generated.XM.Triple
import X86Proofs.Instructions.Movdqa.Generated.XX.Triple
import X86Proofs.Instructions.Movdqa.Generated.XXRev.Triple
import X86Proofs.Lift.Sse
import X86Proofs.Program.ReadWrite.Store

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem movdqaXmmXmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movdqaXmmXmmEffect p len dst src) ([.xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movdqaXmmXmmEffect_local, by lift_reads [movdqaXmmXmmEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movdqaXmmXmmEffect_components]⟩

theorem movdqaXmmXmmRevEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) :
    EffectFootprint (σ := σ) p (movdqaXmmXmmRevEffect p len dst src) ([.xmm src]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movdqaXmmXmmRevEffect_local, by lift_reads [movdqaXmmXmmRevEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movdqaXmmXmmRevEffect_components]⟩

theorem movdqaXmmM128Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movdqaXmmM128Effect p len dst am) (addrRegs am) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal movdqaXmmM128Effect_local, by lift_reads [movdqaXmmM128Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movdqaXmmM128Effect_components]⟩

theorem movdqaM128XmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movdqaM128XmmEffect p len src am) (([.xmm src] : List Reg) ++ addrRegs am) []
      [.rip] :=
  ⟨.ofLocal movdqaM128XmmEffect_local, by lift_reads [movdqaM128XmmEffect, storeEffect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movdqaM128XmmEffect_components]⟩

end X86Proofs.Lift
