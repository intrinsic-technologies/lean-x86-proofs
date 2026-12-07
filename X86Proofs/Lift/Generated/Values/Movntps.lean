import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Movntps.Generated.MX.Triple
import X86Proofs.Lift.Sse
import X86Proofs.Program.ReadWrite.Store

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

@[cfg_eval ↓] theorem_by movntpsM128XmmEffect_external {σ : Type} [PhysicalMemory σ] (p : BitVec 64) (len : Nat) (src : BitVec 5) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (movntpsM128XmmEffect p len src am t).writes).external = _ := by lift_value [movntpsM128XmmEffect, storeEffect, Operand.read_xmm128_get]

end X86Proofs.Lift
