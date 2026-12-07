import X86Proofs.Lift.Eval
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.MovapsStore.Triple
import X86Proofs.Lift.Sse
import X86Proofs.Program.ReadWrite.Store

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval ↓] theorem_by movapsM128XmmEffect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (movapsM128XmmEffect p len src am t).writes).external = _ := by lift_value [movapsM128XmmEffect, storeEffect, storeAddrAt, Operand.read_xmm128_get]

end X86Proofs.Lift
