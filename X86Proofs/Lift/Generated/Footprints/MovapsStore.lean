import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.MovapsStore.Triple
import X86Proofs.Lift.Sse
import X86Proofs.Program.ReadWrite.Store

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

theorem movapsM128XmmEffect_footprint {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) :
    EffectFootprint (σ := σ) p (movapsM128XmmEffect p len src am) (([.xmm src] : List Reg) ++ addrRegs am) []
      [.rip] :=
  ⟨.ofLocal movapsM128XmmEffect_local, by lift_reads [movapsM128XmmEffect, storeEffect, storeAddrAt, Operand.read_xmm128_get], by lift_closed, by lift_params,
    by lift_components [movapsM128XmmEffect_components]⟩

end X86Proofs.Lift
