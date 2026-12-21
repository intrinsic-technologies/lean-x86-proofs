import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Cld.Generated.Flags.Triple
import X86Proofs.Instructions.Cld.Operation

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem cldEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) :
    EffectFootprint (σ := σ) p (cldEffect p len) ([]) []
      [.df, .rip] :=
  ⟨.ofLocal cldEffect_local, by lift_reads [cldEffect, cldSpec], by lift_closed, by lift_params,
    by lift_components [cldEffect_components]⟩

end X86Proofs.Lift
