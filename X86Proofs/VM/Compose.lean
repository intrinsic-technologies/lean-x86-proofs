import X86Proofs.VM.Contract

/-!
# Composing contracts: through the kernel, and functions that never return

`Satisfies.call` (`VM/Contract.lean`) uses a callee's contract inside its caller by
`Thread.Exec.splice`: a callee's execution with no frame runs the same under the caller's frames.
This module does the same for executions through a kernel (`Thread.ExecK`, `SatisfiesK`), and adds
the contracts of functions that never return. All of it is generic in the memory `σ`, as
`VM/Contract.lean` is.

- **Frames that calls pushed** (`Frames.CallsOnly`: no restorer and no signal frame). A function's
  run from its entry with no frame has only those, until the kernel pushes another: a step keeps
  them (`Thread.blockStep_callsOnly`), and from them a kernel entry is a `syscall` or a trap, going
  on at a block of the thread's function with its frames (`Thread.blockStep_kernel_callsOnly`), the
  same under any other frames; an `rt_sigreturn` with no signal frame is stuck.
- **Kernels that resume in place** (`KernelInPlace K`): every thread `K` allows at a resumption
  `.block f b k stack` has the frames `stack`, and with other frames there `K` allows the same
  thread with them. Such a kernel answers a callee's kernel entries under its caller's frames as it
  answers them alone. `Kernel.resuming img R` is one (`KernelInPlace.resuming`): it resumes the
  continuation block with the registers and the store `R` allows, as a `syscall` that returns does
  (the LinuxUser tutorial's `writeAnswer` has this form, `writeAnswer_inPlace`). A kernel that
  allows nothing (the bare machine's, `KernelAnswer.none`) is one (`KernelInPlace.empty`,
  `KernelInPlace.none`), and so is a union of such kernels (`KernelInPlace.or`, `.any`). A kernel
  that enters a signal handler inside the callee is not: the handler's frames hold the interrupted
  thread's.
- **Backward properties** (`Thread.Backward img K R`): a property that holds of a thread whose block
  step goes on to a thread with it, and of one whose block step enters the kernel where `K` allows a
  thread and every thread it allows has it. Executions through `K` are one
  (`Thread.Backward.execK`), and so are the no-return properties below.
- **Splicing through the kernel.** `Thread.ExecK.splice`: a frameless thread's execution through an
  in-place kernel, run under frames `s`, has every backward property that holds of the threads
  whose block step returns an output of the execution into `s`. `SatisfiesK.under`,
  `SatisfiesK.call`, `SatisfiesK.callDyn`, `SatisfiesK.tail`: a callee's contract through the
  kernel at a call by name, through a pointer, or a tail call, its caller going on as any backward
  property says (`Thread.ExecK` for a caller that returns, `Thread.NeverReturns` or `Thread.Exits`
  for one that does not).
- **Kernel answers** (`KernelAnswer σ`, the type of `K`): built per syscall and combined,
  `KernelAnswer.or`, `.any`, `.none` (none, the bare machine's), `KernelAnswer.Disjoint`. A
  contract, an execution or a no-return run through one relation is one through its union with a
  disjoint one
  (`SatisfiesK.or_left`, `Thread.ExecK.or_left`, `Thread.NeverReturns.or_left`,
  `Thread.Exits.or_left`; `_right` for the first two), so each syscall's answers are proved once
  (`LinuxUserProofs/VM/Answers.lean` adds `Answers` of a union and syscall numbers).
- **Functions that never return.** `Thread.NeverReturns img K exit t`: every run from `t` (going on
  at the kernel as `K` allows) is never stuck and never returns from its outermost frame: it goes on
  forever, or ends at a kernel entry with `exit` (the kernel ends the task there: `exit_group`),
  which sees the entry's site (function and block), so it can ask for a `syscall`, not a trap. An
  invariant, so a safety property: a loop that runs forever has it (a panic handler's `loop {}`,
  `Thread.NeverReturns.coinduct`). `Thread.Exits img K exit t` is the total form: every run ends at
  an exit after finitely many block steps (`exit`, `_start`). Their contracts: a `NoReturnSpec σ`
  (a precondition, and the exits by site, registers and store), `SatisfiesNoReturn img K f S` and
  `SatisfiesExit img K f S`. A call or a tail call of such a function makes its caller one, whatever
  its continuation (`SatisfiesNoReturn.call`, `.callDyn`, `.tail`, and `SatisfiesExit`'s); a
  returning callee's contract leads into one by `SatisfiesK.call`.

What the machine does when the VM never returns is in `VM/Diverge.lean`: a no-return contract
through a kernel that allows nothing and with no exit is the VM's infinite run, which the machine
follows (`SatisfiesNoReturn.routine_diverges`); an exit reaches no machine theorem.
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

variable {σ : Type}

/-! ## Frames that calls pushed -/

/-- Frames that calls pushed: no restorer frame and no signal frame. -/
def Frames.CallsOnly (stack : List (Frame σ)) : Prop :=
  ∀ x ∈ stack, ∃ f k guard, x = Frame.call f k guard

namespace Frames.CallsOnly

theorem nil : Frames.CallsOnly ([] : List (Frame σ)) := fun _ h => nomatch h

theorem cons {f : Sym} {k : Nat} {guard : Option Value} {stack : List (Frame σ)}
    (h : Frames.CallsOnly stack) : Frames.CallsOnly (.call f k guard :: stack) := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ⟨f, k, guard, rfl⟩
  · exact h x hx

theorem tail {x : Frame σ} {stack : List (Frame σ)} (h : Frames.CallsOnly (x :: stack)) :
    Frames.CallsOnly stack :=
  fun y hy => h y (List.mem_cons_of_mem x hy)

/-- Frames that calls pushed hold no signal frame. -/
theorem innermostSignal {stack : List (Frame σ)} (h : Frames.CallsOnly stack) :
    Frame.innermostSignal stack = none := by
  induction stack with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨f, k, guard, rfl⟩ := h x List.mem_cons_self
    rw [Frame.innermostSignal_call]
    exact ih h.tail

end Frames.CallsOnly

section Transfer

variable {img : Image σ} {f : Sym} {b : Nat} {stack : List (Frame σ)}

/-- A return never enters the kernel (as `Thread.ret_ne_kernel`, `VM/Instrs.lean`, which this
module does not import). -/
private theorem ret_not_kernel (stack : List (Frame σ)) (o : CFG.Output Value σ Reg.count)
    {args : CFG.Values Value Reg.count} {m : σ} {r : Resume σ} :
    Thread.ret img stack o ≠ .kernel args m r := by
  match stack with
  | [] => simp
  | .call g k guard :: rest =>
    simp only [Thread.ret_call]
    split
    · exact Thread.Outcome.ofOption_ne_kernel
    · simp
  | .restorer :: rest =>
    simp only [Thread.ret_restorer]
    split
    · exact Thread.Outcome.ofOption_ne_kernel
    · simp
  | .signal _ :: _ => simp

/-- The frames after a transfer that goes on: the same, a call frame of `f` pushed on them, or
the top one popped. -/
theorem Thread.transfer_next_stack {tr : CFG.Transfer Value σ Target Target.sig Reg.count}
    {u : Thread σ} (h : Thread.transfer img f b stack tr = .next u) :
    u.stack = stack ∨ (∃ k guard, u.stack = .call f k guard :: stack) ∨
      ∃ x, stack = x :: u.stack := by
  match tr, h with
  | .jump ⟨.local b', args, m⟩, h =>
    rw [Thread.transfer_jump_local, Thread.Outcome.ofOption_eq_next] at h
    exact .inl (Thread.enter_stack_eq h)
  | .jump ⟨.fn g, args, m⟩, h =>
    rw [Thread.transfer_jump_fn, Thread.Outcome.ofOption_eq_next] at h
    exact .inl (Thread.enterFn_stack_eq h)
  | .jump ⟨.dyn, args, m⟩, h =>
    rw [Thread.transfer_jump_dyn, Thread.Outcome.ofOption_eq_next] at h
    exact .inl (Thread.enterAt_stack_eq h)
  | .jump ⟨.sys, args, m⟩, h => exact nomatch h
  | .jump ⟨.trap, args, m⟩, h => exact nomatch h
  | .jump ⟨.sigreturn, args, m⟩, h =>
    have h' := (Thread.transfer_jump_sigreturn img f b stack args m).symm.trans h
    split at h' <;> exact nomatch h'
  | .call ⟨label, args, m⟩ ⟨target, kept, arity, guard⟩, h =>
    cases target with
    | «local» k =>
      cases label with
      | «local» b' =>
        rw [Thread.transfer_call_local, Thread.Outcome.ofOption_eq_next] at h
        exact .inr (.inl ⟨k, guard, Thread.enter_stack_eq h⟩)
      | fn g =>
        rw [Thread.transfer_call_fn, Thread.Outcome.ofOption_eq_next] at h
        exact .inr (.inl ⟨k, guard, Thread.enterFn_stack_eq h⟩)
      | dyn =>
        rw [Thread.transfer_call_dyn, Thread.Outcome.ofOption_eq_next] at h
        exact .inr (.inl ⟨k, guard, Thread.enterAt_stack_eq h⟩)
      | sys => exact nomatch h
      | trap => exact nomatch h
      | sigreturn => exact nomatch h
    | _ => cases label <;> exact nomatch h
  | .returned o, h =>
    simp only [Thread.transfer_returned] at h
    match stack, h with
    | [], h => exact nomatch h
    | .call g k guard :: rest, h =>
      simp only [Thread.ret_call] at h
      split at h
      · rw [Thread.Outcome.ofOption_eq_next] at h
        exact .inr (.inr ⟨_, by rw [Thread.enter_stack_eq h]⟩)
      · exact nomatch h
    | .restorer :: rest, h =>
      simp only [Thread.ret_restorer] at h
      split at h
      · rw [Thread.Outcome.ofOption_eq_next] at h
        exact .inr (.inr ⟨_, by rw [Thread.enterAt_stack_eq h]⟩)
      · exact nomatch h
    | .signal _ :: rest, h => exact nomatch h
  | .stuck, h => exact nomatch h

/-- A transfer that enters the kernel from frames that calls pushed: a `syscall` or a trap, going
on at a block of `f` with those frames, and with any other frames the same transfer goes on at the
same block with them. -/
theorem Thread.transfer_kernel_callsOnly {tr : CFG.Transfer Value σ Target Target.sig Reg.count}
    {args : CFG.Values Value Reg.count} {m : σ} {r : Resume σ}
    (h : Thread.transfer img f b stack tr = .kernel args m r) (hc : Frames.CallsOnly stack) :
    ∃ k, r = .block f b k stack ∧
      ∀ stack', Thread.transfer img f b stack' tr = .kernel args m (.block f b k stack') := by
  match tr, h with
  | .jump ⟨.local b', args', m'⟩, h => exact absurd h Thread.Outcome.ofOption_ne_kernel
  | .jump ⟨.fn g, args', m'⟩, h => exact absurd h Thread.Outcome.ofOption_ne_kernel
  | .jump ⟨.dyn, args', m'⟩, h => exact absurd h Thread.Outcome.ofOption_ne_kernel
  | .jump ⟨.sys, args', m'⟩, h => exact nomatch h
  | .jump ⟨.trap, args', m'⟩, h => exact nomatch h
  | .jump ⟨.sigreturn, args', m'⟩, h =>
    rw [Thread.transfer_jump_sigreturn, hc.innermostSignal] at h
    exact nomatch h
  | .call ⟨label, args', m'⟩ ⟨target, kept, arity, guard⟩, h =>
    cases target with
    | «local» k =>
      cases label with
      | «local» b' => exact absurd h Thread.Outcome.ofOption_ne_kernel
      | fn g => exact absurd h Thread.Outcome.ofOption_ne_kernel
      | dyn => exact absurd h Thread.Outcome.ofOption_ne_kernel
      | sys =>
        rw [Thread.transfer_call_sys] at h
        obtain ⟨rfl, rfl, rfl⟩ := Thread.Outcome.kernel.inj h
        exact ⟨k, rfl, fun _ => rfl⟩
      | trap =>
        rw [Thread.transfer_call_trap] at h
        obtain ⟨rfl, rfl, rfl⟩ := Thread.Outcome.kernel.inj h
        exact ⟨k, rfl, fun _ => rfl⟩
      | sigreturn => exact nomatch h
    | _ => cases label <;> exact nomatch h
  | .returned o, h => exact absurd h (ret_not_kernel stack o)
  | .stuck, h => exact nomatch h

end Transfer

section Step

variable [PhysicalMemory σ] [WriteGuard σ] {img : Image σ}

/-- A block step that goes on from frames that calls pushed leaves only such frames. -/
theorem Thread.blockStep_callsOnly {t u : Thread σ} (h : t.blockStep img = .next u)
    (hc : Frames.CallsOnly t.stack) : Frames.CallsOnly u.stack := by
  obtain ⟨F, hF⟩ := Thread.blockStep_func h (by simp)
  rw [Thread.blockStep_of_func hF] at h
  rcases Thread.transfer_next_stack h with h | ⟨k, guard, h⟩ | ⟨x, h⟩
  · rw [h]; exact hc
  · rw [h]; exact hc.cons
  · rw [h] at hc; exact hc.tail

/-- A block step that enters the kernel from frames that calls pushed: a `syscall` or a trap of
the thread's block, going on at a block of its function with its frames; under other frames, the
same with them. -/
theorem Thread.blockStep_kernel_callsOnly {t : Thread σ} {args : CFG.Values Value Reg.count}
    {m : σ} {r : Resume σ} (h : t.blockStep img = .kernel args m r)
    (hc : Frames.CallsOnly t.stack) :
    ∃ k, r = .block t.fn t.label k t.stack ∧ ∀ stack' : List (Frame σ),
      (t.withStack stack').blockStep img = .kernel args m (.block t.fn t.label k stack') := by
  obtain ⟨F, hF⟩ := Thread.blockStep_func h (by simp)
  rw [Thread.blockStep_of_func hF] at h
  obtain ⟨k, hr, hall⟩ := Thread.transfer_kernel_callsOnly h hc
  refine ⟨k, hr, fun stack' => ?_⟩
  rw [Thread.blockStep_of_func (t := t.withStack stack') hF]
  exact hall stack'

end Step

/-! ## Kernels that resume in place -/

/-- A kernel that resumes a thread where it entered it: every thread it allows at a resumption
`.block f b k stack` has the frames `stack`, and with other frames there it allows the same
thread with them. -/
structure KernelInPlace (K : CFG.Values Value Reg.count → σ → Resume σ → Thread σ → Prop) :
    Prop where
  stack : ∀ {args m f b k stack t'}, K args m (.block f b k stack) t' → t'.stack = stack
  frames : ∀ {args m f b k stack t'} (stack' : List (Frame σ)), K args m (.block f b k stack) t' →
    K args m (.block f b k stack') (t'.withStack stack')

/-- A kernel that allows nothing (the bare machine's) resumes in place. -/
theorem KernelInPlace.empty {K : CFG.Values Value Reg.count → σ → Resume σ → Thread σ → Prop}
    (hK : ∀ args m r t', ¬ K args m r t') : KernelInPlace K :=
  ⟨fun h => absurd h (hK _ _ _ _), fun _ h => absurd h (hK _ _ _ _)⟩

/-- The kernel that answers a kernel entry in block `b` of `f` (a `syscall` or a trap) by
resuming block `k` of `f`, the continuation, with its frames and with the registers and the store
`R f b args m` allows of the entry's registers `args` and store `m`: a kernel call that returns
(the LinuxUser tutorial's `writeAnswer` is of this form). -/
def Kernel.resuming (img : Image σ)
    (R : Sym → Nat → CFG.Values Value Reg.count → σ → CFG.Values Value Reg.count → σ → Prop) :
    CFG.Values Value Reg.count → σ → Resume σ → Thread σ → Prop :=
  fun args m r t' => ∃ f b k stack, r = .block f b k stack ∧
    ∃ regs m', R f b args m regs m' ∧ Thread.enter img f k regs m' stack = some t'

/-- A kernel that resumes the continuation resumes in place. -/
theorem KernelInPlace.resuming (img : Image σ)
    (R : Sym → Nat → CFG.Values Value Reg.count → σ → CFG.Values Value Reg.count → σ → Prop) :
    KernelInPlace (Kernel.resuming img R) where
  stack := by
    rintro args m f b k stack t' ⟨f', b', k', stack', hr, regs, m', -, hent⟩
    obtain ⟨-, -, -, rfl⟩ := Resume.block.inj hr
    exact Thread.enter_stack_eq hent
  frames := by
    rintro args m f b k stack t' stack' ⟨f', b', k', stack'', hr, regs, m', hR, hent⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Resume.block.inj hr
    refine ⟨f, b, k, stack', rfl, regs, m', hR, ?_⟩
    rw [Thread.enter_stack (stack := stack) stack', hent]
    rfl

/-! ## Kernel answers, built per syscall -/

/-- What the kernel may do at a kernel entry, as a contract through the kernel takes it
(`SatisfiesK`, `Thread.ExecK`): `K args m r t'` says a thread that entered the kernel with the
registers `args` and the store `m`, to go on at `r`, may go on as `t'`. On a process one is
written per syscall and they are combined (`LinuxUserProofs/VM/Answers.lean`); the bare machine's
allows nothing (`KernelAnswer.none`). -/
abbrev KernelAnswer (σ : Type) :=
  CFG.Values Value Reg.count → σ → Resume σ → Thread σ → Prop

namespace KernelAnswer

/-- The threads either kernel relation allows. -/
def or (K₁ K₂ : KernelAnswer σ) : KernelAnswer σ :=
  fun args m r t' => K₁ args m r t' ∨ K₂ args m r t'

/-- The threads any kernel relation of a list allows. -/
def any (Ks : List (KernelAnswer σ)) : KernelAnswer σ := fun args m r t' => ∃ K ∈ Ks, K args m r t'

/-- No thread: the kernel never lets a thread go on (the bare machine's). -/
def none : KernelAnswer σ := fun _ _ _ _ => False

/-- Two kernel relations never both allow a thread at one kernel entry: wherever the first allows
one, the second allows none. -/
def Disjoint (K₁ K₂ : KernelAnswer σ) : Prop :=
  ∀ args m r, (∃ t', K₁ args m r t') → ∀ t', ¬K₂ args m r t'

/-- Disjointness is symmetric. -/
theorem Disjoint.symm {K₁ K₂ : KernelAnswer σ} (h : K₁.Disjoint K₂) : K₂.Disjoint K₁ :=
  fun args m r ⟨t₂, ht₂⟩ t₁ ht₁ => h args m r ⟨t₁, ht₁⟩ t₂ ht₂

end KernelAnswer

namespace KernelInPlace

/-- Kernels that resume in place, either: resumes in place. -/
theorem or {K₁ K₂ : KernelAnswer σ} (h₁ : KernelInPlace K₁) (h₂ : KernelInPlace K₂) :
    KernelInPlace (K₁.or K₂) where
  stack := by
    intro args m f b k stack t' h
    rcases h with h | h
    · exact h₁.stack h
    · exact h₂.stack h
  frames := by
    intro args m f b k stack t' stack' h
    rcases h with h | h
    · exact .inl (h₁.frames stack' h)
    · exact .inr (h₂.frames stack' h)

/-- Kernels that resume in place, any of a list: resumes in place. -/
theorem any {Ks : List (KernelAnswer σ)} (h : ∀ K ∈ Ks, KernelInPlace K) :
    KernelInPlace (KernelAnswer.any Ks) where
  stack := by
    intro args m f b k stack t' hK
    obtain ⟨K, hmem, hk⟩ := hK
    exact (h K hmem).stack hk
  frames := by
    intro args m f b k stack t' stack' hK
    obtain ⟨K, hmem, hk⟩ := hK
    exact ⟨K, hmem, (h K hmem).frames stack' hk⟩

/-- The kernel that allows nothing resumes in place. -/
theorem none : KernelInPlace (KernelAnswer.none (σ := σ)) :=
  KernelInPlace.empty fun _ _ _ _ h => h

end KernelInPlace

/-! ## Backward properties, and splicing through the kernel -/

section Splice

variable [PhysicalMemory σ] [WriteGuard σ] {img : Image σ}
  {K : CFG.Values Value Reg.count → σ → Resume σ → Thread σ → Prop}

/-- A property of threads that runs extend backwards through the kernel `K`: it holds of a thread
whose block step goes on to a thread with it, and of one whose block step enters the kernel where
`K` allows some thread and every thread it allows has it. -/
structure Thread.Backward (img : Image σ)
    (K : CFG.Values Value Reg.count → σ → Resume σ → Thread σ → Prop) (R : Thread σ → Prop) :
    Prop where
  next : ∀ {t u : Thread σ}, t.blockStep img = .next u → R u → R t
  kernel : ∀ {t : Thread σ} {args : CFG.Values Value Reg.count} {m : σ} {r : Resume σ},
    t.blockStep img = .kernel args m r → (∃ t', K args m r t') → (∀ t', K args m r t' → R t') →
      R t

/-- Executions through the kernel extend backwards. -/
theorem Thread.Backward.execK (Q : CFG.Output Value σ Reg.count → Prop) :
    Thread.Backward img K fun t => Thread.ExecK img K t Q :=
  ⟨fun h hu => .next h hu, fun h hex hall => .kernel h hex hall⟩

variable {R : Thread σ → Prop} {t : Thread σ} {P : CFG.Output Value σ Reg.count → Prop}

/-- An execution through an in-place kernel from frames that calls pushed, run under more frames
`s`, has a backward property `R` that holds of every thread whose block step returns an output of
the execution into `s`. -/
theorem Thread.ExecK.append (hK : KernelInPlace K) (hR : Thread.Backward img K R)
    (h : Thread.ExecK img K t P) (hc : Frames.CallsOnly t.stack) (s : List (Frame σ))
    (hret : ∀ o, P o → ∀ u : Thread σ, u.blockStep img = Thread.ret img s o → R u) :
    R (t.withStack (t.stack ++ s)) := by
  induction h with
  | @done t P o hdone hP =>
    obtain ⟨hs, hret'⟩ := Thread.blockStep_eq_done hdone
    exact hret o hP _ (by rw [hs, List.nil_append]; exact hret' s)
  | @next t u P hnext _ ih =>
    exact hR.next (Thread.blockStep_append_next hnext s)
      (ih (Thread.blockStep_callsOnly hnext hc) hret)
  | @kernel t P args m r hker hex _ ih =>
    obtain ⟨k, rfl, hall⟩ := Thread.blockStep_kernel_callsOnly hker hc
    refine hR.kernel (hall (t.stack ++ s)) ?_ fun t'' ht'' => ?_
    · obtain ⟨t', ht'⟩ := hex
      exact ⟨_, hK.frames (t.stack ++ s) ht'⟩
    · have hst := hK.stack ht''
      have := ih _ (hK.frames t.stack ht'') hc hret
      rwa [Thread.withStack_withStack, Thread.withStack_stack, ← hst,
        Thread.withStack_self] at this

/-- **Splicing an execution through the kernel.** A frameless thread's execution through an
in-place kernel `K`, run under frames `s`, has every backward property `R` that holds of each
thread whose block step returns an output of the execution into `s`: what a caller does after its
callee returns. -/
theorem Thread.ExecK.splice (hK : KernelInPlace K) (hR : Thread.Backward img K R)
    (h : Thread.ExecK img K t P) (hs : t.stack = []) (s : List (Frame σ))
    (hret : ∀ o, P o → ∀ u : Thread σ, u.blockStep img = Thread.ret img s o → R u) :
    R (t.withStack s) := by
  have := h.append hK hR (by rw [hs]; exact .nil) s hret
  rwa [hs, List.nil_append] at this

end Splice

/-! ## Contracts through the kernel, at a call -/

section Calls

variable [PhysicalMemory σ] [WriteGuard σ] {img : Image σ}
  {K : CFG.Values Value Reg.count → σ → Resume σ → Thread σ → Prop} {R : Thread σ → Prop}
  {g : Sym} {S : FnSpec σ} {c : S.Ctx} {args : CFG.Values Value Reg.count} {m : σ}

/-- A callee's contract through an in-place kernel, under any frames `s`: the thread at its entry
under `s` has every backward property that holds after each of its returns into `s` of an output
satisfying the contract. -/
theorem SatisfiesK.under (hK : KernelInPlace K) (hR : Thread.Backward img K R)
    (hg : SatisfiesK img K g S) (hpre : S.pre c args m) (s : List (Frame σ))
    (hret : ∀ o, S.post c o → ∀ u : Thread σ, u.blockStep img = Thread.ret img s o → R u) :
    ∃ t, Thread.enterFn img g args m s = some t ∧ R t := by
  obtain ⟨t, hent, hexec⟩ := hg c args m hpre
  refine ⟨t.withStack s, ?_, hexec.splice hK hR (Thread.enterFn_stack_eq hent) s hret⟩
  rw [Thread.enterFn_stack (stack := []) s, hent]
  rfl

/-- A return into a call frame whose guard accepts it, going on as a thread with `R`: a backward
property holds of a thread whose block step is that return. -/
theorem Thread.Backward.ret_call (hR : Thread.Backward img K R) {f : Sym} {k : Nat}
    {guard : Option Value} {rest : List (Frame σ)} {o : CFG.Output Value σ Reg.count}
    (hacc : Frame.accepts guard o.tag = true) {t' : Thread σ}
    (hent : Thread.enter img f k o.values o.store rest = some t') (ht' : R t') (u : Thread σ)
    (hu : u.blockStep img = Thread.ret img (.call f k guard :: rest) o) : R u := by
  refine hR.next ?_ ht'
  rw [hu, Thread.ret_call_of_accepts hacc, hent]
  rfl

/-- **A call through a callee's contract through the kernel.** A caller's thread (of a registered
function) whose block ends in `call ⟨.fn g, args, m⟩` with continuation block `k`, at arguments
satisfying `g`'s contract through an in-place kernel `K`: if every output satisfying the contract
is accepted by the call frame's guard and resumes the caller at a thread with the backward property
`R` (`Thread.Backward.execK`: the caller's own execution), the caller has `R`. -/
theorem SatisfiesK.call (hK : KernelInPlace K) (hR : Thread.Backward img K R)
    (hg : SatisfiesK img K g S) {t : Thread σ} {F : Func σ} (hF : img.func t.fn = some F)
    {fr : CFG.StackFrame Value Target Target.sig Reg.count} {k : Nat} (hk : fr.target = .local k)
    (hfin : t.cursor.finish (dialect img.code) = .call ⟨.fn g, args, m⟩ fr)
    (hpre : S.pre c args m)
    (hrest : ∀ o, S.post c o → Frame.accepts fr.guard o.tag = true ∧
      ∃ t', Thread.enter img t.fn k o.values o.store t.stack = some t' ∧ R t') : R t := by
  obtain ⟨tc, hent, htc⟩ := hg.under hK hR hpre (.call t.fn k fr.guard :: t.stack)
    fun o hpost => by
      obtain ⟨hacc, t', hent', ht'⟩ := hrest o hpost
      exact hR.ret_call hacc hent' ht'
  refine hR.next ?_ htc
  rw [Thread.blockStep_of_func hF, hfin, Thread.transfer_call_fn_of _ _ _ _ _ _ _ hk, hent]
  rfl

/-- A call through a pointer the image resolves to `g` (`img.fnAt`), through `g`'s contract
through an in-place kernel: as `SatisfiesK.call`. -/
theorem SatisfiesK.callDyn (hK : KernelInPlace K) (hR : Thread.Backward img K R)
    (hg : SatisfiesK img K g S) {t : Thread σ} {F : Func σ} (hF : img.func t.fn = some F)
    {fr : CFG.StackFrame Value Target Target.sig Reg.count} {k : Nat} (hk : fr.target = .local k)
    {dargs : CFG.Values Value (Reg.count + 1)}
    (hfin : t.cursor.finish (dialect img.code) = .call ⟨.dyn, dargs, m⟩ fr)
    (hat : img.fnAt (dynAddr dargs) = some g) (hpre : S.pre c (dynArgs dargs) m)
    (hrest : ∀ o, S.post c o → Frame.accepts fr.guard o.tag = true ∧
      ∃ t', Thread.enter img t.fn k o.values o.store t.stack = some t' ∧ R t') : R t := by
  obtain ⟨tc, hent, htc⟩ := hg.under hK hR hpre (.call t.fn k fr.guard :: t.stack)
    fun o hpost => by
      obtain ⟨hacc, t', hent', ht'⟩ := hrest o hpost
      exact hR.ret_call hacc hent' ht'
  refine hR.next ?_ htc
  rw [Thread.blockStep_of_func hF, hfin, Thread.transfer_call_dyn_of _ _ _ _ _ _ hk,
    Thread.enterAt_of_fnAt hat, hent]
  rfl

/-- A tail call (a jump to `g` by name) through `g`'s contract through an in-place kernel: the
thread has every backward property that holds of each thread whose block step returns an output
satisfying the contract into the thread's frames (with no frame, `Thread.ExecK.done`). -/
theorem SatisfiesK.tail (hK : KernelInPlace K) (hR : Thread.Backward img K R)
    (hg : SatisfiesK img K g S) {t : Thread σ} {F : Func σ} (hF : img.func t.fn = some F)
    (hfin : t.cursor.finish (dialect img.code) = .jump ⟨.fn g, args, m⟩)
    (hpre : S.pre c args m)
    (hret : ∀ o, S.post c o → ∀ u : Thread σ, u.blockStep img = Thread.ret img t.stack o → R u) :
    R t := by
  obtain ⟨tc, hent, htc⟩ := hg.under hK hR hpre t.stack hret
  refine hR.next ?_ htc
  rw [Thread.blockStep_of_func hF, hfin, Thread.transfer_jump_fn, hent]
  rfl

/-- A tail call from a thread with no frame, through `g`'s contract through an in-place kernel: the
thread's every run returns with an output satisfying the contract. -/
theorem SatisfiesK.tail_execK (hK : KernelInPlace K) (hg : SatisfiesK img K g S) {t : Thread σ}
    {F : Func σ} (hF : img.func t.fn = some F)
    (hfin : t.cursor.finish (dialect img.code) = .jump ⟨.fn g, args, m⟩)
    (hpre : S.pre c args m) (hs : t.stack = []) : Thread.ExecK img K t (S.post c) :=
  hg.tail hK (Thread.Backward.execK _) hF hfin hpre fun o hpost u hu => by
    rw [hs, Thread.ret_nil] at hu
    exact .done hu hpost

/-- A weaker contract through the kernel: a stronger precondition, a weaker postcondition. -/
theorem SatisfiesK.mono {S' : FnSpec σ} (hg : SatisfiesK img K g S) (hctx : S'.Ctx → S.Ctx)
    (hpre : ∀ c args m, S'.pre c args m → S.pre (hctx c) args m)
    (hpost : ∀ c o, S.post (hctx c) o → S'.post c o) : SatisfiesK img K g S' := by
  intro c args m h
  obtain ⟨t, hent, hexec⟩ := hg (hctx c) args m (hpre c args m h)
  exact ⟨t, hent, hexec.mono (hpost c)⟩

end Calls

/-! ## Functions that never return -/

section NoReturn

variable [PhysicalMemory σ] [WriteGuard σ] {img : Image σ}
  {K : CFG.Values Value Reg.count → σ → Resume σ → Thread σ → Prop}
  {exit : Sym → Nat → CFG.Values Value Reg.count → σ → Prop}

/-- What a thread does at its block step, never returning, for a property `I` of what follows: it
goes on to a thread with `I`; or it enters the kernel, at an exit (`exit t.fn t.label args m`: the
kernel entry's site, its function and block, and its registers and store, where the kernel ends the
task) or where `K` allows some thread and every thread it allows has `I`. The site lets an exit
require a `syscall`, not a trap, with the same registers. -/
def Thread.NoReturnStep (img : Image σ)
    (K : CFG.Values Value Reg.count → σ → Resume σ → Thread σ → Prop)
    (exit : Sym → Nat → CFG.Values Value Reg.count → σ → Prop) (I : Thread σ → Prop) (t : Thread σ) : Prop :=
  (∃ u, t.blockStep img = .next u ∧ I u) ∨
  ∃ args m r, t.blockStep img = .kernel args m r ∧
    (exit t.fn t.label args m ∨ ((∃ t', K args m r t') ∧ ∀ t', K args m r t' → I t'))

/-- **A thread that never returns.** Every run from `t`, going on at the kernel as `K` allows, is
never stuck and never returns from its outermost frame: it goes on forever, or ends at a kernel
entry that is an exit (`exit`). An invariant `I` that holds of `t`, from each of whose threads the
block step goes on into `I` (`Thread.NoReturnStep`): a safety property, which a loop that runs
forever has. -/
def Thread.NeverReturns (img : Image σ)
    (K : CFG.Values Value Reg.count → σ → Resume σ → Thread σ → Prop)
    (exit : Sym → Nat → CFG.Values Value Reg.count → σ → Prop) (t : Thread σ) : Prop :=
  ∃ I : Thread σ → Prop, I t ∧ ∀ u, I u → Thread.NoReturnStep img K exit I u

theorem Thread.NoReturnStep.mono {I J : Thread σ → Prop} (hIJ : ∀ t, I t → J t) {t : Thread σ}
    (h : Thread.NoReturnStep img K exit I t) : Thread.NoReturnStep img K exit J t := by
  rcases h with ⟨u, hu, hI⟩ | ⟨args, m, r, hk, he | ⟨hex, hall⟩⟩
  · exact .inl ⟨u, hu, hIJ u hI⟩
  · exact .inr ⟨args, m, r, hk, .inl he⟩
  · exact .inr ⟨args, m, r, hk, .inr ⟨hex, fun t' h => hIJ t' (hall t' h)⟩⟩

namespace Thread.NeverReturns

variable {t : Thread σ}

/-- An invariant that holds of `t` and is kept by every block step, never returning. -/
theorem coinduct (I : Thread σ → Prop) (ht : I t)
    (h : ∀ u, I u → Thread.NoReturnStep img K exit I u) : Thread.NeverReturns img K exit t :=
  ⟨I, ht, h⟩

/-- A thread that never returns steps to threads that never return. -/
theorem step (h : Thread.NeverReturns img K exit t) :
    Thread.NoReturnStep img K exit (Thread.NeverReturns img K exit) t := by
  obtain ⟨I, ht, hI⟩ := h
  exact (hI t ht).mono fun u hu => ⟨I, hu, hI⟩

/-- A thread whose block step goes on to threads that never return never returns. -/
theorem of_step (h : Thread.NoReturnStep img K exit (Thread.NeverReturns img K exit) t) :
    Thread.NeverReturns img K exit t := by
  refine ⟨fun u => u = t ∨ Thread.NeverReturns img K exit u, .inl rfl, ?_⟩
  rintro u (rfl | hu)
  · exact h.mono fun _ h => .inr h
  · exact hu.step.mono fun _ h => .inr h

/-- Never returning extends backwards. -/
theorem backward : Thread.Backward img K (Thread.NeverReturns img K exit) :=
  ⟨fun h hu => of_step (.inl ⟨_, h, hu⟩),
    fun h hex hall => of_step (.inr ⟨_, _, _, h, .inr ⟨hex, hall⟩⟩)⟩

/-- A thread at an exit never returns. -/
theorem of_exit {args : CFG.Values Value Reg.count} {m : σ} {r : Resume σ}
    (h : t.blockStep img = .kernel args m r) (he : exit t.fn t.label args m) :
    Thread.NeverReturns img K exit t :=
  of_step (.inr ⟨args, m, r, h, .inl he⟩)

/-- Never returning, through an in-place kernel from frames that calls pushed, under more frames
`s`: the same, with the exits where they were. -/
theorem append (hK : KernelInPlace K) (h : Thread.NeverReturns img K exit t)
    (hc : Frames.CallsOnly t.stack) (s : List (Frame σ)) :
    Thread.NeverReturns img K exit (t.withStack (t.stack ++ s)) := by
  refine ⟨fun u => ∃ t, Thread.NeverReturns img K exit t ∧ Frames.CallsOnly t.stack ∧
    u = t.withStack (t.stack ++ s), ⟨t, h, hc, rfl⟩, ?_⟩
  rintro _ ⟨t, ht, hc, rfl⟩
  rcases ht.step with ⟨u, hu, hnu⟩ | ⟨args, m, r, hker, hx | ⟨hex, hall⟩⟩
  · exact .inl ⟨_, Thread.blockStep_append_next hu s, u, hnu, Thread.blockStep_callsOnly hu hc,
      rfl⟩
  · obtain ⟨k, rfl, hall'⟩ := Thread.blockStep_kernel_callsOnly hker hc
    exact .inr ⟨args, m, _, hall' _, .inl hx⟩
  · obtain ⟨k, rfl, hall'⟩ := Thread.blockStep_kernel_callsOnly hker hc
    refine .inr ⟨args, m, _, hall' _, .inr ⟨?_, fun t'' ht'' => ?_⟩⟩
    · obtain ⟨t', ht'⟩ := hex
      exact ⟨_, hK.frames _ ht'⟩
    · have hst := hK.stack ht''
      refine ⟨t''.withStack t.stack, hall _ (hK.frames t.stack ht''), hc, ?_⟩
      rw [Thread.withStack_withStack, Thread.withStack_stack, ← hst, Thread.withStack_self]

end Thread.NeverReturns

/-- **A thread that exits.** Every run from `t`, going on at the kernel as `K` allows, ends at a
kernel entry that is an exit (`exit`) after finitely many block steps, never stuck and never
returning: the total form of `Thread.NeverReturns`. -/
inductive Thread.Exits (img : Image σ)
    (K : CFG.Values Value Reg.count → σ → Resume σ → Thread σ → Prop)
    (exit : Sym → Nat → CFG.Values Value Reg.count → σ → Prop) : Thread σ → Prop where
  /-- The block enters the kernel at an exit: its site (the thread's function and block), its
  registers and its store satisfy `exit`. -/
  | exit {t : Thread σ} {args : CFG.Values Value Reg.count} {m : σ} {r : Resume σ}
      (h : t.blockStep img = .kernel args m r) (he : exit t.fn t.label args m) :
      Thread.Exits img K exit t
  /-- The block goes on to `u`, which exits. -/
  | next {t u : Thread σ} (h : t.blockStep img = .next u) (tail : Thread.Exits img K exit u) :
      Thread.Exits img K exit t
  /-- The block enters the kernel, which may go on as some thread, and every thread it may go on
  as exits. -/
  | kernel {t : Thread σ} {args : CFG.Values Value Reg.count} {m : σ} {r : Resume σ}
      (h : t.blockStep img = .kernel args m r) (hK : ∃ t', K args m r t')
      (tail : ∀ t', K args m r t' → Thread.Exits img K exit t') : Thread.Exits img K exit t

namespace Thread.Exits

variable {t : Thread σ}

/-- Exiting extends backwards. -/
theorem backward : Thread.Backward img K (Thread.Exits img K exit) :=
  ⟨fun h hu => .next h hu, fun h hex hall => .kernel h hex hall⟩

/-- A thread that exits never returns. -/
theorem neverReturns (h : Thread.Exits img K exit t) : Thread.NeverReturns img K exit t := by
  induction h with
  | exit h he => exact Thread.NeverReturns.of_exit h he
  | next h _ ih => exact Thread.NeverReturns.backward.next h ih
  | kernel h hex _ ih => exact Thread.NeverReturns.backward.kernel h hex ih

/-- Exiting, through an in-place kernel from frames that calls pushed, under more frames `s`: the
same, with the exits where they were. -/
theorem append (hK : KernelInPlace K) (h : Thread.Exits img K exit t)
    (hc : Frames.CallsOnly t.stack) (s : List (Frame σ)) :
    Thread.Exits img K exit (t.withStack (t.stack ++ s)) := by
  induction h with
  | @exit t args m r hker hx =>
    obtain ⟨k, rfl, hall⟩ := Thread.blockStep_kernel_callsOnly hker hc
    exact .exit (hall _) hx
  | @next t u hnext _ ih =>
    exact .next (Thread.blockStep_append_next hnext s) (ih (Thread.blockStep_callsOnly hnext hc))
  | @kernel t args m r hker hex _ ih =>
    obtain ⟨k, rfl, hall⟩ := Thread.blockStep_kernel_callsOnly hker hc
    refine .kernel (hall (t.stack ++ s)) ?_ fun t'' ht'' => ?_
    · obtain ⟨t', ht'⟩ := hex
      exact ⟨_, hK.frames (t.stack ++ s) ht'⟩
    · have hst := hK.stack ht''
      have := ih _ (hK.frames t.stack ht'') hc
      rwa [Thread.withStack_withStack, Thread.withStack_stack, ← hst,
        Thread.withStack_self] at this

end Thread.Exits

end NoReturn

/-! ## Contracts of functions that never return -/

/-- The contract of a function that never returns: the activation and inputs (`Ctx`), what holds
of the arguments and the store at its entry (`pre`), and of the kernel entries where a run may end
(`exit c f b args m`: at block `b` of function `f`, with the registers `args` and the store `m`; an
`exit_group`, say, which a spec can ask to be at a block that ends in a `syscall`, not a trap). -/
structure NoReturnSpec (σ : Type) where
  Ctx : Type
  pre : Ctx → CFG.Values Value Reg.count → σ → Prop
  exit : Ctx → Sym → Nat → CFG.Values Value Reg.count → σ → Prop

section NoReturnContracts

variable [PhysicalMemory σ] [WriteGuard σ] {img : Image σ}
  {K : CFG.Values Value Reg.count → σ → Resume σ → Thread σ → Prop}

/-- Function `f` never returns, through the kernel `K`: from every entry satisfying `pre`, the
thread at `f`'s entry with no frame never returns and is never stuck (`Thread.NeverReturns`): it
goes on forever or ends at an exit. -/
def SatisfiesNoReturn (img : Image σ)
    (K : CFG.Values Value Reg.count → σ → Resume σ → Thread σ → Prop) (f : Sym)
    (S : NoReturnSpec σ) : Prop :=
  ∀ c args m, S.pre c args m →
    ∃ t, Thread.enterFn img f args m [] = some t ∧ Thread.NeverReturns img K (S.exit c) t

/-- Function `f` exits, through the kernel `K`: from every entry satisfying `pre`, every run of the
thread at `f`'s entry with no frame ends at an exit (`Thread.Exits`). -/
def SatisfiesExit (img : Image σ)
    (K : CFG.Values Value Reg.count → σ → Resume σ → Thread σ → Prop) (f : Sym)
    (S : NoReturnSpec σ) : Prop :=
  ∀ c args m, S.pre c args m →
    ∃ t, Thread.enterFn img f args m [] = some t ∧ Thread.Exits img K (S.exit c) t

variable {g : Sym} {S : NoReturnSpec σ} {c : S.Ctx} {args : CFG.Values Value Reg.count} {m : σ}

/-- A function that exits never returns. -/
theorem SatisfiesExit.satisfiesNoReturn (hg : SatisfiesExit img K g S) :
    SatisfiesNoReturn img K g S := fun c args m h =>
  let ⟨t, hent, ht⟩ := hg c args m h
  ⟨t, hent, ht.neverReturns⟩

/-- A function that never returns, entered under any frames `s` (through an in-place kernel):
never returns. -/
theorem SatisfiesNoReturn.under (hK : KernelInPlace K) (hg : SatisfiesNoReturn img K g S)
    (hpre : S.pre c args m) (s : List (Frame σ)) :
    ∃ t, Thread.enterFn img g args m s = some t ∧ Thread.NeverReturns img K (S.exit c) t := by
  obtain ⟨t, hent, ht⟩ := hg c args m hpre
  have hs := Thread.enterFn_stack_eq hent
  have := ht.append hK (by rw [hs]; exact .nil) s
  rw [hs, List.nil_append] at this
  refine ⟨t.withStack s, ?_, this⟩
  rw [Thread.enterFn_stack (stack := []) s, hent]
  rfl

/-- A function that exits, entered under any frames `s` (through an in-place kernel): exits. -/
theorem SatisfiesExit.under (hK : KernelInPlace K) (hg : SatisfiesExit img K g S)
    (hpre : S.pre c args m) (s : List (Frame σ)) :
    ∃ t, Thread.enterFn img g args m s = some t ∧ Thread.Exits img K (S.exit c) t := by
  obtain ⟨t, hent, ht⟩ := hg c args m hpre
  have hs := Thread.enterFn_stack_eq hent
  have := ht.append hK (by rw [hs]; exact .nil) s
  rw [hs, List.nil_append] at this
  refine ⟨t.withStack s, ?_, this⟩
  rw [Thread.enterFn_stack (stack := []) s, hent]
  rfl

/-- The callee's entry under the call frame is the caller's next thread. -/
private theorem blockStep_call_fn {t : Thread σ} {F : Func σ} (hF : img.func t.fn = some F)
    {fr : CFG.StackFrame Value Target Target.sig Reg.count} {k : Nat} (hk : fr.target = .local k)
    (hfin : t.cursor.finish (dialect img.code) = .call ⟨.fn g, args, m⟩ fr) {tc : Thread σ}
    (hent : Thread.enterFn img g args m (.call t.fn k fr.guard :: t.stack) = some tc) :
    t.blockStep img = .next tc := by
  rw [Thread.blockStep_of_func hF, hfin, Thread.transfer_call_fn_of _ _ _ _ _ _ _ hk, hent]
  rfl

/-- The entry of the function at the address, under the call frame, is the caller's next
thread. -/
private theorem blockStep_call_dyn {t : Thread σ} {F : Func σ} (hF : img.func t.fn = some F)
    {fr : CFG.StackFrame Value Target Target.sig Reg.count} {k : Nat} (hk : fr.target = .local k)
    {dargs : CFG.Values Value (Reg.count + 1)}
    (hfin : t.cursor.finish (dialect img.code) = .call ⟨.dyn, dargs, m⟩ fr)
    (hat : img.fnAt (dynAddr dargs) = some g) {tc : Thread σ}
    (hent : Thread.enterFn img g (dynArgs dargs) m (.call t.fn k fr.guard :: t.stack) = some tc) :
    t.blockStep img = .next tc := by
  rw [Thread.blockStep_of_func hF, hfin, Thread.transfer_call_dyn_of _ _ _ _ _ _ hk,
    Thread.enterAt_of_fnAt hat, hent]
  rfl

/-- The callee's entry under the thread's frames is the next thread of a tail call. -/
private theorem blockStep_tail_fn {t : Thread σ} {F : Func σ} (hF : img.func t.fn = some F)
    (hfin : t.cursor.finish (dialect img.code) = .jump ⟨.fn g, args, m⟩) {tc : Thread σ}
    (hent : Thread.enterFn img g args m t.stack = some tc) : t.blockStep img = .next tc := by
  rw [Thread.blockStep_of_func hF, hfin, Thread.transfer_jump_fn, hent]
  rfl

/-- **A call of a function that never returns.** A caller's thread whose block ends in
`call ⟨.fn g, args, m⟩` with a continuation block, at arguments satisfying the precondition of
`g`'s no-return contract through an in-place kernel: the caller never returns either, with `g`'s
exits, whatever its continuation. -/
theorem SatisfiesNoReturn.call (hK : KernelInPlace K) (hg : SatisfiesNoReturn img K g S)
    {t : Thread σ} {F : Func σ} (hF : img.func t.fn = some F)
    {fr : CFG.StackFrame Value Target Target.sig Reg.count} {k : Nat} (hk : fr.target = .local k)
    (hfin : t.cursor.finish (dialect img.code) = .call ⟨.fn g, args, m⟩ fr)
    (hpre : S.pre c args m) : Thread.NeverReturns img K (S.exit c) t := by
  obtain ⟨tc, hent, htc⟩ := hg.under hK hpre (.call t.fn k fr.guard :: t.stack)
  exact Thread.NeverReturns.backward.next (blockStep_call_fn hF hk hfin hent) htc

/-- A call through a pointer the image resolves to a function that never returns: as
`SatisfiesNoReturn.call`. -/
theorem SatisfiesNoReturn.callDyn (hK : KernelInPlace K) (hg : SatisfiesNoReturn img K g S)
    {t : Thread σ} {F : Func σ} (hF : img.func t.fn = some F)
    {fr : CFG.StackFrame Value Target Target.sig Reg.count} {k : Nat} (hk : fr.target = .local k)
    {dargs : CFG.Values Value (Reg.count + 1)}
    (hfin : t.cursor.finish (dialect img.code) = .call ⟨.dyn, dargs, m⟩ fr)
    (hat : img.fnAt (dynAddr dargs) = some g) (hpre : S.pre c (dynArgs dargs) m) :
    Thread.NeverReturns img K (S.exit c) t := by
  obtain ⟨tc, hent, htc⟩ := hg.under hK hpre (.call t.fn k fr.guard :: t.stack)
  exact Thread.NeverReturns.backward.next (blockStep_call_dyn hF hk hfin hat hent) htc

/-- A tail call of a function that never returns: the thread never returns. -/
theorem SatisfiesNoReturn.tail (hK : KernelInPlace K) (hg : SatisfiesNoReturn img K g S)
    {t : Thread σ} {F : Func σ} (hF : img.func t.fn = some F)
    (hfin : t.cursor.finish (dialect img.code) = .jump ⟨.fn g, args, m⟩)
    (hpre : S.pre c args m) : Thread.NeverReturns img K (S.exit c) t := by
  obtain ⟨tc, hent, htc⟩ := hg.under hK hpre t.stack
  exact Thread.NeverReturns.backward.next (blockStep_tail_fn hF hfin hent) htc

/-- **A call of a function that exits.** As `SatisfiesNoReturn.call`: the caller exits. -/
theorem SatisfiesExit.call (hK : KernelInPlace K) (hg : SatisfiesExit img K g S)
    {t : Thread σ} {F : Func σ} (hF : img.func t.fn = some F)
    {fr : CFG.StackFrame Value Target Target.sig Reg.count} {k : Nat} (hk : fr.target = .local k)
    (hfin : t.cursor.finish (dialect img.code) = .call ⟨.fn g, args, m⟩ fr)
    (hpre : S.pre c args m) : Thread.Exits img K (S.exit c) t := by
  obtain ⟨tc, hent, htc⟩ := hg.under hK hpre (.call t.fn k fr.guard :: t.stack)
  exact .next (blockStep_call_fn hF hk hfin hent) htc

/-- A call through a pointer the image resolves to a function that exits: the caller exits. -/
theorem SatisfiesExit.callDyn (hK : KernelInPlace K) (hg : SatisfiesExit img K g S)
    {t : Thread σ} {F : Func σ} (hF : img.func t.fn = some F)
    {fr : CFG.StackFrame Value Target Target.sig Reg.count} {k : Nat} (hk : fr.target = .local k)
    {dargs : CFG.Values Value (Reg.count + 1)}
    (hfin : t.cursor.finish (dialect img.code) = .call ⟨.dyn, dargs, m⟩ fr)
    (hat : img.fnAt (dynAddr dargs) = some g) (hpre : S.pre c (dynArgs dargs) m) :
    Thread.Exits img K (S.exit c) t := by
  obtain ⟨tc, hent, htc⟩ := hg.under hK hpre (.call t.fn k fr.guard :: t.stack)
  exact .next (blockStep_call_dyn hF hk hfin hat hent) htc

/-- A tail call of a function that exits: the thread exits. -/
theorem SatisfiesExit.tail (hK : KernelInPlace K) (hg : SatisfiesExit img K g S)
    {t : Thread σ} {F : Func σ} (hF : img.func t.fn = some F)
    (hfin : t.cursor.finish (dialect img.code) = .jump ⟨.fn g, args, m⟩)
    (hpre : S.pre c args m) : Thread.Exits img K (S.exit c) t := by
  obtain ⟨tc, hent, htc⟩ := hg.under hK hpre t.stack
  exact .next (blockStep_tail_fn hF hfin hent) htc

end NoReturnContracts


/-! ## Contracts through a union of kernel relations -/

section Union

variable [PhysicalMemory σ] [WriteGuard σ] {img : Image σ} {K₁ K₂ : KernelAnswer σ}

/-- **An execution through one kernel relation is one through its union with a disjoint one.** At
each of the execution's kernel entries the first relation allows a thread, so the second allows
none, and the union allows the same threads. -/
theorem Thread.ExecK.or_left (hdisj : K₁.Disjoint K₂) {t : Thread σ}
    {P : CFG.Output Value σ Reg.count → Prop} (h : Thread.ExecK img K₁ t P) :
    Thread.ExecK img (K₁.or K₂) t P := by
  induction h with
  | done h hP => exact .done h hP
  | next h _ ih => exact .next h ih
  | kernel h hK _ ih =>
    refine .kernel h ?_ fun t' ht' => ?_
    · obtain ⟨t', ht'⟩ := hK
      exact ⟨t', Or.inl ht'⟩
    · rcases ht' with ht' | ht'
      · exact ih t' ht'
      · exact absurd ht' (hdisj _ _ _ hK t')

/-- An execution through the second kernel relation is one through its union with a disjoint
one. -/
theorem Thread.ExecK.or_right (hdisj : K₁.Disjoint K₂) {t : Thread σ}
    {P : CFG.Output Value σ Reg.count → Prop} (h : Thread.ExecK img K₂ t P) :
    Thread.ExecK img (K₁.or K₂) t P := by
  induction h with
  | done h hP => exact .done h hP
  | next h _ ih => exact .next h ih
  | kernel h hK _ ih =>
    refine .kernel h ?_ fun t' ht' => ?_
    · obtain ⟨t', ht'⟩ := hK
      exact ⟨t', Or.inr ht'⟩
    · rcases ht' with ht' | ht'
      · exact absurd ht' (hdisj.symm _ _ _ hK t')
      · exact ih t' ht'

/-- **A contract through one relation holds through a union** with a disjoint one (on a process,
another syscall's). -/
theorem SatisfiesK.or_left {f : Sym} {S : FnSpec σ} (h : SatisfiesK img K₁ f S)
    (hdisj : K₁.Disjoint K₂) : SatisfiesK img (K₁.or K₂) f S := by
  intro c args m hpre
  obtain ⟨t, ht, he⟩ := h c args m hpre
  exact ⟨t, ht, he.or_left hdisj⟩

/-- A contract through the second relation holds through a union with a disjoint one. -/
theorem SatisfiesK.or_right {f : Sym} {S : FnSpec σ} (h : SatisfiesK img K₂ f S)
    (hdisj : K₁.Disjoint K₂) : SatisfiesK img (K₁.or K₂) f S := by
  intro c args m hpre
  obtain ⟨t, ht, he⟩ := h c args m hpre
  exact ⟨t, ht, he.or_right hdisj⟩

/-- **Never returning through one relation is never returning through its union** with a disjoint
one, with the same exits: wherever the first allows a thread the union allows the same ones. -/
theorem Thread.NeverReturns.or_left (hdisj : K₁.Disjoint K₂)
    {exit : Sym → Nat → CFG.Values Value Reg.count → σ → Prop} {t : Thread σ}
    (h : Thread.NeverReturns img K₁ exit t) : Thread.NeverReturns img (K₁.or K₂) exit t := by
  obtain ⟨I, ht, hI⟩ := h
  refine ⟨I, ht, fun u hu => ?_⟩
  rcases hI u hu with ⟨v, hv, hIv⟩ | ⟨args, m, r, hk, he | ⟨⟨t', ht'⟩, hall⟩⟩
  · exact .inl ⟨v, hv, hIv⟩
  · exact .inr ⟨args, m, r, hk, .inl he⟩
  · refine .inr ⟨args, m, r, hk, .inr ⟨⟨t', .inl ht'⟩, fun t'' h'' => ?_⟩⟩
    rcases h'' with h'' | h''
    · exact hall t'' h''
    · exact absurd h'' (hdisj _ _ _ ⟨t', ht'⟩ t'')

/-- Exiting through one relation is exiting through its union with a disjoint one, with the same
exits. -/
theorem Thread.Exits.or_left (hdisj : K₁.Disjoint K₂)
    {exit : Sym → Nat → CFG.Values Value Reg.count → σ → Prop} {t : Thread σ}
    (h : Thread.Exits img K₁ exit t) : Thread.Exits img (K₁.or K₂) exit t := by
  induction h with
  | exit h he => exact .exit h he
  | next h _ ih => exact .next h ih
  | kernel h hK _ ih =>
    refine .kernel h ?_ fun t' ht' => ?_
    · obtain ⟨t', ht'⟩ := hK
      exact ⟨t', Or.inl ht'⟩
    · rcases ht' with ht' | ht'
      · exact ih t' ht'
      · exact absurd ht' (hdisj _ _ _ hK t')

end Union

end X86Proofs.VM
