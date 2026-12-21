import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Std.Generated.Flags.Triple
import X86Proofs.Instructions.Std.Operation

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem stdEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) :
    EffectFootprint (σ := σ) p (stdEffect p len) ([]) []
      [.df, .rip] :=
  ⟨.ofLocal stdEffect_local, by lift_reads [stdEffect, stdSpec], by lift_closed, by lift_params,
    by lift_components [stdEffect_components]⟩

end X86Proofs.Lift
