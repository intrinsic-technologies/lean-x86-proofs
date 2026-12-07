import X86Proofs.VM.Thread
import X86Proofs.Core.Simulation

/-!
# Threads as levels, and the bare-machine VM

A thread stepped by the VM is a level of the refinement chain (`Semantics`,
`Core/Simulation.lean`): `Thread.sem img` steps whole blocks (`Thread.blockStep`) and
`Thread.instrSem img` single instructions (`Thread.step`). A step is an outcome that goes on, a
return an outcome that returns with no frame left; `kernel` is neither (a level with a kernel says
what happens there, as the LinuxUser VM does), so a thread that reaches the kernel is stuck in
these levels.

**The bare-machine VM**: one
routine on one processor, lean-x86's `X86.Machine.step`. A state is a thread over `Ram`, and the
VM is the thread's level: `bareVM img` by blocks, `bareVMInstr img` by instructions. There is no
kernel, so an execution of either shows that no `syscall`, trap or restorer is reached; no frame is
a `restorer` or a `signal` frame. A routine's run is a thread from the routine's entry with no
frame (`Thread.enterFn img f (argsOf s) s.external []`).
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

variable {σ : Type} [PhysicalMemory σ] [WriteGuard σ]

/-- The threads of an image as a level, a step a whole block: a block that goes on, or returns
with no frame left. -/
def Thread.sem (img : Image σ) : Semantics where
  State := Thread σ
  Output := CFG.Output Value σ Reg.count
  Step t u := t.blockStep img = .next u
  Ret t o := t.blockStep img = .done o

/-- The threads of an image as a level, a step one instruction. -/
def Thread.instrSem (img : Image σ) : Semantics where
  State := Thread σ
  Output := CFG.Output Value σ Reg.count
  Step t u := t.step img = .next u
  Ret t o := t.step img = .done o

/-- Zero or more block steps. -/
abbrev Thread.Reaches (img : Image σ) : Thread σ → Thread σ → Prop := (Thread.sem img).Reaches

/-- Zero or more instruction steps. -/
abbrev Thread.InstrReaches (img : Image σ) : Thread σ → Thread σ → Prop :=
  (Thread.instrSem img).Reaches

/-- The bare-machine VM running an image, a step a block: a thread over `Ram`. -/
abbrev bareVM (img : Image Ram) : Semantics := Thread.sem img

/-- The bare-machine VM running an image, a step an instruction. -/
abbrev bareVMInstr (img : Image Ram) : Semantics := Thread.instrSem img

variable {img : Image σ} {t u : Thread σ}

/-- One block step. -/
theorem Thread.Reaches.single (h : t.blockStep img = .next u) : Thread.Reaches img t u :=
  Semantics.Reaches.single h

/-- One instruction step. -/
theorem Thread.InstrReaches.single (h : t.step img = .next u) : Thread.InstrReaches img t u :=
  Semantics.Reaches.single h

end X86Proofs.VM
