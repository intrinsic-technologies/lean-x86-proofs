import X86Proofs.VM.Frame
import X86Proofs.VM.Compose
import X86Proofs.Core.Diverge

/-!
# The bare machine diverges where the VM does

`Image.blockSimulation` (`VM/Simulation.lean`) carries a finite execution of the VM to the machine.
This module carries an infinite one (`Semantics.Diverges`, `Core/Diverge.lean`): from the image's
certificate at the bare machine (`G : Image.Instrs bareMachine img`), with nothing more, a thread
that runs forever on the VM, by blocks or by instructions, is matched by a machine that runs
forever, every state of it at the next instruction of a thread the VM's run goes through.

- **The machine's measure.** A step of the machine as a level (`machineAnyReturn`) may be no
  machine step, so its infinite runs say nothing. `machineAt P` is the bare machine at the
  addresses `P` allows: a step is one or more machine steps (`Runs`) from a state at such an
  address, every state between them at the same address. `MachineDivergesAt boundary P s`: every
  budget of runner steps from `s` runs out (the runner never reaches the boundary, never ends,
  never fails) at an address `P` allows. It is lean-x86's `Prelude.Diverges boundary s panics` for
  every list of addresses `panics` that `P` excludes (`MachineDivergesAt.diverges`), and rules out
  a return (`MachineDivergesAt.not_returns`). An infinite run of `machineAt P` is one, when `P`
  excludes the boundary's return address (`machineAt_diverges`).
- **Where the VM's run goes.** `Thread.nextAddr img t` (`VM/Thread.lean`) is the address of a
  thread's next instruction (the LinuxUser VM's `Thread.pc`); `Thread.RunAddr img t a`: `a` is in
  the image's code and is the next instruction of a thread the VM's run from `t` reaches by
  instructions, so inside the block of a thread it reaches by blocks (`Thread.RunAddr.block`).
- **The VM.** The certificate's machine runs every instruction in one or more steps, staying at its
  address between them (`bareMachine.Step`, `RunsEffect`), and RIP at a related state is the
  thread's next instruction (`ThreadAt.nextAddr`). So an instruction step of a thread the run
  reaches is a step of `machineAt (Thread.RunAddr img t₀)` (`Image.Instrs.stepAt`;
  `Image.instrPlus`), and a block step one or more instruction steps (`Thread.instr_plus`;
  `Image.blockPlus`). With `PlusSimulation.diverges`: `Image.instrDiverges` and `Image.diverges`,
  for a thread related to the machine state (`ThreadRel`).
- **A routine that never returns.** `Image.Instrs.enterFn_diverges`: a function's thread at its
  entry, every register the machine's, that runs forever on the VM, at any return boundary outside
  the image's code. `Image.Instrs.call_diverges`: with the return slot at RSP readable and the
  return address outside the code, lean-x86's return boundary of the call exists and the runner
  diverges there: `∃ boundary, Prelude.nearReturn64Boundary initial = .ok boundary ∧
  Prelude.Diverges boundary initial panics`, a statement's divergence clause as written (P256's
  `SigningDiverges`), for any `panics` the VM's run never puts the machine at.
  `Image.Instrs.routine_diverges` takes the ABI half of a call (`FrameInfo.Pre`) instead.

- **A contract of a function that never returns** (`SatisfiesNoReturn`, `VM/Compose.lean`), with a
  kernel that allows nothing and no exit (the bare machine's, `KernelAnswer.none`), is an infinite
  run of the VM (`Thread.NeverReturns.diverges`; `Thread.neverReturns_none_iff`), so a routine
  proved never to return by its contract diverges on the machine
  (`SatisfiesNoReturn.routine_diverges`).

The VM's infinite run is the user's to prove: from an invariant that always steps
(`Semantics.Diverges.of_invariant`, or a no-return contract's, `Thread.NeverReturns.coinduct`), or
a loop's head reached again (`.of_plus_invariant`), after steps to it
(`Semantics.Reaches.diverges`), its callees' executions spliced in by their contracts
(`Thread.Exec.splice_next`, `SatisfiesNoReturn.call`). To exclude a panic loop's address, show
that no thread the run reaches by blocks is in its function's block there (`Thread.RunAddr.block`).
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

/-! ## The machine's measure of an infinite run -/

section Machine

variable [Bindings] {P Q : BitVec 64 → Prop} {boundary : ReturnBoundary} {s : RamState}

/-- The bare machine at the addresses `P` allows, as a level: a step is one or more machine steps
from a state at such an address, every state between them at the same address. It never
returns. -/
def machineAt (P : BitVec 64 → Prop) : Semantics where
  State := RamState
  Output := RamState
  Step s t := P s.RIP ∧ ∃ code k, Runs (onlyAt code s.RIP) (k + 1) s t
  Ret _ _ := False

/-- The machine runs forever from `s` at `boundary`, at the addresses `P` allows: every budget of
runner steps runs out (the runner reaches no boundary, no end and no failure) at such an
address. -/
def MachineDivergesAt (boundary : ReturnBoundary) (P : BitVec 64 → Prop) (s : RamState) : Prop :=
  ∀ fuel, ∃ t, Advances boundary fuel s t ∧ P t.RIP

/-- At addresses a weaker predicate allows. -/
theorem MachineDivergesAt.mono (h : MachineDivergesAt boundary P s) (hPQ : ∀ a, P a → Q a) :
    MachineDivergesAt boundary Q s := fun fuel =>
  let ⟨t, ht, hp⟩ := h fuel
  ⟨t, ht, hPQ _ hp⟩

/-- **lean-x86's divergence** (`Prelude.Diverges`): every budget runs out, at an address that is
none of `panics`, which `P` excludes. -/
theorem MachineDivergesAt.diverges (h : MachineDivergesAt boundary P s)
    {panics : List (BitVec 64)} (hpanics : ∀ a ∈ panics, ¬ P a) :
    Prelude.Diverges boundary s panics := fun fuel =>
  let ⟨t, ht, hp⟩ := h fuel
  ⟨t, ht, fun hm => hpanics _ hm hp⟩

/-- A machine that runs forever never returns to the boundary. -/
theorem MachineDivergesAt.not_returns (h : MachineDivergesAt boundary P s) (n : Nat)
    (t : RamState) : ¬ Returns boundary n s t := fun hret => by
  obtain ⟨u, hu, -⟩ := h n
  unfold Advances at hu
  unfold Returns at hret
  rw [hu] at hret
  exact nomatch hret

/-- **An infinite run at addresses `P` allows is the runner's**, when `P` excludes the boundary's
return address. -/
theorem machineAt_diverges (hP : ∀ a, P a → a ≠ boundary.rip) (h : (machineAt P).Diverges s) :
    MachineDivergesAt boundary P s := by
  intro fuel
  induction fuel using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    obtain ⟨s₁, ⟨hat, code, k, hrun⟩, hd⟩ := h.step
    have hat₁ : P s₁.RIP := by
      obtain ⟨_, ⟨hat₁, -⟩, -⟩ := hd.step
      exact hat₁
    have hout : ReturnOutside boundary (onlyAt code s.RIP) := fun x hx => by
      rw [(mem_onlyAt.mp hx).2]
      exact hP _ hat
    by_cases hle : fuel ≤ k + 1
    · obtain ⟨n, hn⟩ : ∃ n, k + 1 = fuel + n := ⟨k + 1 - fuel, by omega⟩
      rw [hn] at hrun
      obtain ⟨v, h₁, h₂, hmid⟩ := hrun.split
      have hv : P v.RIP := by
        rcases Nat.eq_zero_or_pos fuel with rfl | hf
        · rw [← h₁.eq_of_zero]
          exact hat
        rcases Nat.eq_zero_or_pos n with rfl | hn'
        · rw [h₂.eq_of_zero]
          exact hat₁
        · rw [(hmid (by omega) (by omega)).of_onlyAt.1]
          exact hat
      exact ⟨v, h₁.advances hout fun _ => .inl (hP _ hv), hv⟩
    · obtain ⟨m, rfl⟩ : ∃ m, fuel = k + 1 + m := ⟨fuel - (k + 1), by omega⟩
      obtain ⟨t, ht, hc⟩ := ih m (by omega) hd
      exact ⟨t, (hrun.advances hout fun _ => .inl (hP _ hat₁)).trans ht, hc⟩

end Machine

/-! ## Where the VM's run goes -/

section Where

variable {σ : Type} [PhysicalMemory σ] [WriteGuard σ] {img : Image σ} {t : Thread σ}
  {a : BitVec 64}

/-- Address `a` is where the VM's run from `t` puts the machine: in the image's code, the next
instruction of a thread the run reaches by instructions. -/
def Thread.RunAddr (img : Image σ) (t : Thread σ) (a : BitVec 64) : Prop :=
  CodeAt img.code a ∧ ∃ t', Thread.InstrReaches img t t' ∧ Thread.nextAddr img t' = some a

/-- **Within the block of a thread the run reaches.** An address where the VM's run from `t` puts
the machine is the next instruction of a thread `x` inside the block (the same function, block and
frames, `Thread.Inside`) of a thread `b` the run reaches by blocks. -/
theorem Thread.RunAddr.block (h : Thread.RunAddr img t a) :
    ∃ b x, Thread.Reaches img t b ∧ Thread.Inside img x b ∧ Thread.nextAddr img x = some a := by
  obtain ⟨-, t', hr, ha⟩ := h
  obtain ⟨b, hb, hin⟩ := (Thread.block_simulates img).reaches hr (Thread.Inside.refl t)
  exact ⟨b, t', hb, hin, ha⟩

/-- The instruction level matches each block step by one or more instruction steps (the block's
instructions, its last one's transfer). -/
theorem Thread.instr_plus (img : Image σ) :
    PlusSimulation (Thread.instrSem img) (Thread.sem img) Eq where
  step := by
    rintro x y a rfl hstep
    obtain ⟨t', hr, ht'⟩ := Thread.instr_block (img := img) x
    exact ⟨y, Semantics.Reaches.tail_plus hr (ht'.trans hstep), rfl⟩

end Where

/-! ## The VM -/

variable [Bindings] {img : Image Ram} {G : Image.Instrs bareMachine img} {base : Nat}

/-- At its boundary, RIP is the address of the thread's next instruction. -/
theorem ThreadAt.nextAddr {t : Thread Ram} {s : RamState} (h : ThreadAt G base t s) :
    Thread.nextAddr img t = some s.RIP := by
  obtain ⟨e, he, hrip⟩ := h.rip
  simp [Thread.nextAddr, he, hrip]

/-- **The bare machine runs a related thread's instruction step in one or more machine steps**,
staying at the instruction's address between them, to a related state. -/
theorem Image.Instrs.stepAt (G : Image.Instrs bareMachine img) {t t' : Thread Ram}
    {s : RamState} (h : ThreadRel G base t s) (hstep : t.step img = .next t') :
    ∃ u, (∃ code k, Runs (onlyAt code s.RIP) (k + 1) s u) ∧ ThreadRel G base t' u := by
  obtain ⟨blockCode, -, u, ⟨k, hrun⟩, -, hrel⟩ := G.step h hstep
  exact ⟨u, ⟨blockCode, k, hrun⟩, hrel⟩

/-- The bare machine, at the addresses where the VM's run from `t₀` puts it, matches each
instruction step of a related thread the run reaches by one or more of its steps. -/
theorem Image.instrPlus (G : Image.Instrs bareMachine img) (base : Nat) (t₀ : Thread Ram) :
    PlusSimulation (machineAt (Thread.RunAddr img t₀)) (bareVMInstr img)
      (fun t s => Thread.InstrReaches img t₀ t ∧ ThreadRel G base t s) where
  step := by
    rintro t t' s ⟨hr, h⟩ hstep
    obtain ⟨u, hrun, hrel⟩ := G.stepAt h hstep
    exact ⟨u, .single ⟨⟨h.boundary.codeAt, t, hr, h.boundary.nextAddr⟩, hrun⟩,
      Semantics.Reaches.tail hr hstep, hrel⟩

/-- The bare machine, at the addresses where the VM's run from `t₀` puts it, matches each block
step of a related thread the run reaches by one or more of its steps. -/
theorem Image.blockPlus (G : Image.Instrs bareMachine img) (base : Nat) (t₀ : Thread Ram) :
    PlusSimulation (machineAt (Thread.RunAddr img t₀)) (bareVM img)
      (fun t s => Thread.InstrReaches img t₀ t ∧ ThreadRel G base t s) where
  step h hstep := by
    obtain ⟨_, hp, rfl⟩ := (Thread.instr_plus img).step rfl hstep
    exact (Image.instrPlus G base t₀).plus hp h

/-- **The bare machine diverges where the VM by instructions does**: from a state related to a
thread that runs forever, at any return boundary outside the image's code, the runner runs out of
every budget at an address where the VM's run puts the machine. -/
theorem Image.instrDiverges (G : Image.Instrs bareMachine img) (base : Nat)
    {boundary : ReturnBoundary} (hout : ReturnOutside boundary img.code) {t : Thread Ram}
    {s : RamState} (hd : (bareVMInstr img).Diverges t) (h : ThreadRel G base t s) :
    MachineDivergesAt boundary (Thread.RunAddr img t) s :=
  machineAt_diverges (fun _ ha => ReturnOutside.ne hout ha.1)
    ((Image.instrPlus G base t).diverges hd ⟨.refl t, h⟩)

/-- **The bare machine diverges where the VM does**: from a state related to a thread that runs
forever by blocks, at any return boundary outside the image's code, the runner runs out of every
budget at an address where the VM's run puts the machine: in the image's code, the next instruction
of a thread the run reaches (`MachineDivergesAt`; lean-x86's `Prelude.Diverges` by
`MachineDivergesAt.diverges`). Nothing is asked of the program but its certificate. -/
theorem Image.diverges (G : Image.Instrs bareMachine img) (base : Nat)
    {boundary : ReturnBoundary} (hout : ReturnOutside boundary img.code) {t : Thread Ram}
    {s : RamState} (hd : (bareVM img).Diverges t) (h : ThreadRel G base t s) :
    MachineDivergesAt boundary (Thread.RunAddr img t) s :=
  machineAt_diverges (fun _ ha => ReturnOutside.ne hout ha.1)
    ((Image.blockPlus G base t).diverges hd ⟨.refl t, h⟩)

/-! ## A routine that never returns -/

/-- **A function that never returns, on the bare machine.** Function `f` of an image certified at
the bare machine, registered as `e`, called from a machine state `s` at its entry address with the
library's entry assumptions, whose thread at its entry (every register `s`'s, the store the
memory, no frame) runs forever on the VM: at any return boundary outside the image's code the
runner runs out of every budget at an address where the VM's run puts the machine. -/
theorem Image.Instrs.enterFn_diverges (G : Image.Instrs bareMachine img) {f : Sym}
    {e : Entry Ram} (he : img.entry f = some e) {s : RamState} (hready : EntryReady img.code s)
    (hrip : s.RIP = e.addr) {t : Thread Ram}
    (ht : Thread.enterFn img f (regsOf s) s.external [] = some t) (hd : (bareVM img).Diverges t)
    {boundary : ReturnBoundary} (hout : ReturnOutside boundary img.code) :
    MachineDivergesAt boundary (Thread.RunAddr img t) s := by
  have hrel : ThreadRel G e.fn.sig.ret t s := by
    refine ThreadRel.enterFn he ht hrip (fun i hi _ => regsOf_get s i hi) rfl
      ⟨hready.ready, hready.sse⟩ hready.code (.nil ?_)
    rw [G.fnSig f e he]
    exact maskLe_of_testBit fun _ h => h
  exact Image.diverges G _ hout hd hrel

/-- **A call that never returns, in lean-x86's terms.** Function `f` of an image certified at the
bare machine, registered as `e`, called from a machine state `initial` at its entry address with
the library's entry assumptions (`EntryReady`), its return slot at RSP readable and the return
address there outside the image's code, whose thread at its entry runs forever on the VM:
lean-x86's return boundary of the call exists and the runner diverges there, never stopping at one
of `panics`, addresses where the VM's run never puts the machine (`[]` for none). This is a
statement's divergence clause as written, such as P256's `SigningDiverges initial`. -/
theorem Image.Instrs.call_diverges (G : Image.Instrs bareMachine img) {f : Sym}
    {e : Entry Ram} (he : img.entry f = some e) {initial : RamState}
    (hready : EntryReady img.code initial) (hrip : initial.RIP = e.addr)
    (hout : ReturnOutside (returnBoundary initial) img.code)
    (hslot : MemReadable initial (stackPtr initial) 8) {t : Thread Ram}
    (ht : Thread.enterFn img f (regsOf initial) initial.external [] = some t)
    (hd : (bareVM img).Diverges t) {panics : List (BitVec 64)}
    (hpanics : ∀ a ∈ panics, ¬ Thread.RunAddr img t a) :
    ∃ boundary, Prelude.nearReturn64Boundary initial = .ok boundary ∧
      Prelude.Diverges boundary initial panics :=
  ⟨returnBoundary initial,
    nearReturn64Boundary_eq initial hready.ready.dataReady hready.ready.ram.cpu.ss hslot,
    (G.enterFn_diverges he hready hrip ht hd hout).diverges hpanics⟩

/-- **A routine that never returns, in lean-x86's terms**: `Image.Instrs.call_diverges` from the
ABI half of a call (`m.Pre`, of any frame `m` and activation `fr`, which has the return address at
RSP readable and outside the code), as `Satisfies.routine` takes it. -/
theorem Image.Instrs.routine_diverges (G : Image.Instrs bareMachine img) {f : Sym}
    {e : Entry Ram} (he : img.entry f = some e) {initial : RamState} {m : FrameInfo}
    {fr : Activation} (hready : EntryReady img.code initial) (hrip : initial.RIP = e.addr)
    (hpre : m.Pre img.code fr initial) {t : Thread Ram}
    (ht : Thread.enterFn img f (regsOf initial) initial.external [] = some t)
    (hd : (bareVM img).Diverges t) {panics : List (BitVec 64)}
    (hpanics : ∀ a ∈ panics, ¬ Thread.RunAddr img t a) :
    ∃ boundary, Prelude.nearReturn64Boundary initial = .ok boundary ∧
      Prelude.Diverges boundary initial panics :=
  G.call_diverges he hready hrip
    (fun x hx he => hpre.retOutside x hx (he.trans hpre.returnBoundary.1)) hpre.memReadable ht hd
    hpanics


/-! ## Contracts of functions that never return

A function's no-return contract (`SatisfiesNoReturn`, `VM/Compose.lean`) is an invariant of the
VM's threads; with a kernel that allows nothing and no exit (the bare machine's,
`KernelAnswer.none`), it is an infinite run of the VM, which the certificate carries to the
machine. -/

section NoReturn

omit [Bindings]

variable {σ : Type} [PhysicalMemory σ] [WriteGuard σ] {img' : Image σ} {t : Thread σ}

/-- **Never returning, with no kernel answer and no exit, is running forever.** A thread that never
returns through a kernel that allows nothing (`hK`) and with no exit (`hexit`) has an infinite run
by blocks: its invariant always steps. -/
theorem Thread.NeverReturns.diverges {K : KernelAnswer σ}
    {exit : Sym → Nat → CFG.Values Value Reg.count → σ → Prop}
    (hK : ∀ args m r t', ¬ K args m r t') (hexit : ∀ f b args m, ¬ exit f b args m)
    (h : Thread.NeverReturns img' K exit t) : (Thread.sem img').Diverges t := by
  obtain ⟨I, ht, hI⟩ := h
  refine Semantics.Diverges.of_invariant I ht fun u hu => ?_
  rcases hI u hu with ⟨v, hv, hIv⟩ | ⟨args, m, r, -, he | ⟨⟨t', ht'⟩, -⟩⟩
  · exact ⟨v, hv, hIv⟩
  · exact absurd he (hexit _ _ _ _)
  · exact absurd ht' (hK _ _ _ _)

/-- A thread that runs forever by blocks never returns, through any kernel and with any exits: it
is its own invariant. -/
theorem Thread.NeverReturns.of_diverges {K : KernelAnswer σ}
    {exit : Sym → Nat → CFG.Values Value Reg.count → σ → Prop}
    (h : (Thread.sem img').Diverges t) : Thread.NeverReturns img' K exit t :=
  ⟨(Thread.sem img').Diverges, h, fun _ hu =>
    let ⟨v, hv, hd⟩ := hu.step
    .inl ⟨v, hv, hd⟩⟩

/-- With the kernel that allows nothing and no exit, never returning is running forever. -/
theorem Thread.neverReturns_none_iff :
    Thread.NeverReturns img' KernelAnswer.none (fun _ _ _ _ => False) t ↔
      (Thread.sem img').Diverges t :=
  ⟨Thread.NeverReturns.diverges (fun _ _ _ _ h => h) (fun _ _ _ _ h => h),
    Thread.NeverReturns.of_diverges⟩

end NoReturn

/-- **A routine that never returns, from its contract, in lean-x86's terms.** A function whose
no-return contract holds through a kernel that allows nothing (`hK`, on the bare machine
`KernelAnswer.none`) and has no exit at `c` (`hexit`), called as a routine (the ABI half of a call,
`FrameInfo.Pre`, as `Satisfies.routine` takes it) with the contract's precondition at the machine's
registers and memory: lean-x86's return boundary of the call exists and the runner diverges there,
stopping at none of `panics`, the addresses the VM's run from the entry never puts the machine at
(`Image.Instrs.routine_diverges`, from `Thread.NeverReturns.diverges`). -/
theorem SatisfiesNoReturn.routine_diverges (G : Image.Instrs bareMachine img) {f : Sym}
    {K : KernelAnswer Ram} {S : NoReturnSpec Ram}
    (hg : SatisfiesNoReturn img K f S) (hK : ∀ args m r t', ¬ K args m r t') {c : S.Ctx}
    (hexit : ∀ g b args m, ¬ S.exit c g b args m) {e : Entry Ram} (he : img.entry f = some e)
    {initial : RamState} {m : FrameInfo} {fr : Activation} (hready : EntryReady img.code initial)
    (hrip : initial.RIP = e.addr) (hpre : m.Pre img.code fr initial)
    (hspec : S.pre c (regsOf initial) initial.external) {panics : List (BitVec 64)}
    (hpanics : ∀ a ∈ panics, ∀ t, Thread.enterFn img f (regsOf initial) initial.external [] =
      some t → ¬ Thread.RunAddr img t a) :
    ∃ boundary, Prelude.nearReturn64Boundary initial = .ok boundary ∧
      Prelude.Diverges boundary initial panics := by
  obtain ⟨t, ht, hnr⟩ := hg c (regsOf initial) initial.external hspec
  exact G.routine_diverges he hready hrip hpre ht (hnr.diverges hK hexit)
    fun a ha => hpanics a ha t ht

end X86Proofs.VM
