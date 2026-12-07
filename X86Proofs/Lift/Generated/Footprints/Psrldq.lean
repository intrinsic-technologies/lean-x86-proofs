import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Psrldq.Generated.Imm8.Triple
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem psrldqXmmImm8Effect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    EffectFootprint (σ := σ) p (psrldqXmmImm8Effect p len dst imm) ([.xmm dst]) []
      [.xmm dst, .rip] :=
  ⟨.ofLocal psrldqXmmImm8Effect_local, by lift_reads [psrldqXmmImm8Effect, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [psrldqXmmImm8Effect_components]⟩

end X86Proofs.Lift
