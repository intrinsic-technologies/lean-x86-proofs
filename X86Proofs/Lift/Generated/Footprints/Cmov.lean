import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Cmov.Generated.RM.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Lift.IR
import X86Proofs.Lift.Lemma.Lockstep

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem cmovR16R16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (cc : BitVec 4) :
    EffectFootprint (σ := σ) p (atFlags (condHolds cc) (cmovR16R16Effect p len dst src)) ([.gpr dst, .gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) (condFlags cc)
      [.reg dst, .rip] :=
  ⟨LocalWith.atFlags (condHolds_congr cc) fun _ => cmovR16R16Effect_local, by lift_reads [cmovR16R16Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, cmovR16R16Effect_components]⟩

theorem cmovR32R32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (cc : BitVec 4) :
    EffectFootprint (σ := σ) p (atFlags (condHolds cc) (cmovR32R32Effect p len dst src)) ([.gpr dst, .gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) (condFlags cc)
      [.reg dst, .rip] :=
  ⟨LocalWith.atFlags (condHolds_congr cc) fun _ => cmovR32R32Effect_local, by lift_reads [cmovR32R32Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, cmovR32R32Effect_components]⟩

theorem cmovR64R64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (src : BitVec 5) (cc : BitVec 4) :
    EffectFootprint (σ := σ) p (atFlags (condHolds cc) (cmovR64R64Effect p len dst src)) ([.gpr dst, .gpr src, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) (condFlags cc)
      [.reg dst, .rip] :=
  ⟨LocalWith.atFlags (condHolds_congr cc) fun _ => cmovR64R64Effect_local, by lift_reads [cmovR64R64Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, cmovR64R64Effect_components]⟩

theorem cmovR16M16Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (cc : BitVec 4) :
    EffectFootprint (σ := σ) p (atFlags (condHolds cc) (cmovR16M16Effect p len dst am)) (([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) (condFlags cc)
      [.reg dst, .rip] :=
  ⟨LocalWith.atFlags (condHolds_congr cc) fun _ => cmovR16M16Effect_local, by lift_reads [cmovR16M16Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, cmovR16M16Effect_components]⟩

theorem cmovR32M32Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (cc : BitVec 4) :
    EffectFootprint (σ := σ) p (atFlags (condHolds cc) (cmovR32M32Effect p len dst am)) (([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) (condFlags cc)
      [.reg dst, .rip] :=
  ⟨LocalWith.atFlags (condHolds_congr cc) fun _ => cmovR32M32Effect_local, by lift_reads [cmovR32M32Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, cmovR32M32Effect_components]⟩

theorem cmovR64M64Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (am : AddrMode) (cc : BitVec 4) :
    EffectFootprint (σ := σ) p (atFlags (condHolds cc) (cmovR64M64Effect p len dst am)) (([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) (condFlags cc)
      [.reg dst, .rip] :=
  ⟨LocalWith.atFlags (condHolds_congr cc) fun _ => cmovR64M64Effect_local, by lift_reads [cmovR64M64Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, cmovR64M64Effect_components]⟩

end X86Proofs.Lift
