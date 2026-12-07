import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Endbr64.Triple
import X86Proofs.Instructions.Nop.Triple
import X86Proofs.Instructions.NopMem.Triple
import X86Proofs.Program.Effect

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem nopEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) :
    EffectFootprint (σ := σ) p (fun _ => nopEffect p len) ([]) []
      [.rip] :=
  ⟨.ofLocal nopEffect_local, by lift_reads [nopEffect], by lift_closed, by lift_params,
    by lift_components [nopEffect, Effect.components]⟩

end X86Proofs.Lift
