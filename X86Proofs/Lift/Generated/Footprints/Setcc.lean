import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Setcc.Generated.M8.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Lift.IR
import X86Proofs.Lift.Lemma.Lockstep
import X86Proofs.Program.ReadWrite.Store

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem setccR8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (cc : BitVec 4) :
    EffectFootprint (σ := σ) p (atFlags (condHolds cc) (setccR8Effect p len dst)) ([.gpr dst, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) (condFlags cc)
      [.reg dst, .rip] :=
  ⟨LocalWith.atFlags (condHolds_congr cc) fun _ => setccR8Effect_local, by lift_reads [setccR8Effect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, setccR8Effect_components]⟩

theorem setccR8NoRexEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 3) (cc : BitVec 4) :
    EffectFootprint (σ := σ) p (atFlags (condHolds cc) (setccR8NoRexEffect p len dst)) ([.gpr (byteRegGpr dst), .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]) (condFlags cc)
      [.reg (byteRegGpr dst), .rip] :=
  ⟨LocalWith.atFlags (condHolds_congr cc) fun _ => setccR8NoRexEffect_local, by lift_reads [setccR8NoRexEffect, atFlags], by lift_closed, by lift_params,
    by lift_components [atFlags, setccR8NoRexEffect_components]⟩

theorem setccM8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (am : AddrMode) (cc : BitVec 4) :
    EffectFootprint (σ := σ) p (atFlags (condHolds cc) (setccM8Effect p len am)) (([.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] : List Reg) ++ addrRegs am) (condFlags cc)
      [.rip] :=
  ⟨LocalWith.atFlags (condHolds_congr cc) fun _ => setccM8Effect_local, by lift_reads [setccM8Effect, atFlags, storeEffect], by lift_closed, by lift_params,
    by lift_components [atFlags, setccM8Effect, storeEffect_components]⟩

end X86Proofs.Lift
