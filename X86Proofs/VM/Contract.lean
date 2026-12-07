import X86Proofs.VM.Exec

/-!
# Function contracts

A contract is stated on the VM, for a function by name,
over any image that registers it:

- `FnSpec σ`: an activation and inputs (`Ctx`), a precondition on the arguments and the store at
  the entry, and a postcondition on the output.
- `Satisfies img f S`: from every entry satisfying `pre`, the thread at `f`'s entry with no frame
  executes (`Thread.Exec`) to a return satisfying `post`. A contract is total: the execution
  returns, never stuck. Recursion is a measure in `Ctx`.
- **Calls.** A call by name inside a caller is matched through the callee's contract
  (`Satisfies.call`, from `Thread.Exec.splice`): from a caller's thread whose block ends in
  `call ⟨.fn g, args, m⟩` with continuation `.local k`, for some output `o` of `g` satisfying its
  `post`, the caller reaches its continuation (`Thread.enter img f k o.values o.store stack`) when
  the frame's guard accepts `o.tag`. `Satisfies.call_cont` is the same as a continuation (the
  caller goes on to a thread with `Q` if every such output leads to one), `Satisfies.callDyn` a
  call through a pointer the image resolves, `Satisfies.tail` and `Satisfies.tail_exec` a tail
  call (a jump to a function), and `Satisfies.under` the callee under any frames.
- **Through the kernel.** `SatisfiesK img K f S`: as `Satisfies`, every run going on at a
  `kernel` outcome as every thread `K` allows (`Thread.ExecK`). On the bare machine `K` is empty
  (`SatisfiesK.satisfies_of_empty`); on a process it is a syscall's contract.
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

variable {σ : Type} [PhysicalMemory σ] [WriteGuard σ]

/-- A function's contract: the activation and the inputs (`Ctx`), what holds of the arguments and
the store at the entry (`pre`), and of the output (`post`). -/
structure FnSpec (σ : Type) where
  Ctx : Type
  pre : Ctx → CFG.Values Value Reg.count → σ → Prop
  post : Ctx → CFG.Output Value σ Reg.count → Prop

/-- Function `f` of the image satisfies `S`: from every entry satisfying `pre`, the thread at `f`'s
entry with no frame returns, never stuck, with an output satisfying `post`. -/
def Satisfies (img : Image σ) (f : Sym) (S : FnSpec σ) : Prop :=
  ∀ c args m, S.pre c args m →
    ∃ t o, Thread.enterFn img f args m [] = some t ∧ Thread.Exec img t o ∧ S.post c o

/-- Function `f` of the image satisfies `S` through the kernel `K`: from every entry satisfying
`pre`, every run of the thread at `f`'s entry with no frame, going on at a `kernel` outcome as every
thread `K` allows, returns with an output satisfying `post`. -/
def SatisfiesK (img : Image σ) (K : CFG.Values Value Reg.count → σ → Resume σ → Thread σ → Prop)
    (f : Sym) (S : FnSpec σ) : Prop :=
  ∀ c args m, S.pre c args m →
    ∃ t, Thread.enterFn img f args m [] = some t ∧ Thread.ExecK img K t (S.post c)

variable {img : Image σ} {g : Sym} {S : FnSpec σ} {c : S.Ctx} {args : CFG.Values Value Reg.count}
  {m : σ}

/-- A callee under any frames `s`: from its entry under `s`, for an output satisfying its
contract, it reaches a thread whose block step returns the output into `s`. -/
theorem Satisfies.under (hg : Satisfies img g S) (hpre : S.pre c args m) (s : List (Frame σ)) :
    ∃ o, S.post c o ∧ ∃ t u, Thread.enterFn img g args m s = some t ∧ Thread.Reaches img t u ∧
      u.blockStep img = Thread.ret img s o := by
  obtain ⟨t, o, hent, hexec, hpost⟩ := hg c args m hpre
  obtain ⟨u, hu, hret⟩ := hexec.splice (Thread.enterFn_stack_eq hent) s
  refine ⟨o, hpost, t.withStack s, u, ?_, hu, hret⟩
  rw [Thread.enterFn_stack (stack := []) s, hent]
  rfl

/-- A caller's block step that calls `g` (by name, or through a pointer the image resolves to `g`)
with continuation `k`: for an output satisfying `g`'s contract, the caller reaches a thread whose
block step returns the output into the call frame. -/
theorem Satisfies.call_ret (hg : Satisfies img g S) {t : Thread σ} {k : Nat}
    {guard : Option Value}
    (hstep : t.blockStep img =
      .ofOption (Thread.enterFn img g args m (.call t.fn k guard :: t.stack)))
    (hpre : S.pre c args m) :
    ∃ o, S.post c o ∧ ∃ u, Thread.Reaches img t u ∧
      u.blockStep img = Thread.ret img (.call t.fn k guard :: t.stack) o := by
  obtain ⟨o, hpost, tc, u, hent, hu, hret⟩ := hg.under hpre (.call t.fn k guard :: t.stack)
  rw [hent] at hstep
  exact ⟨o, hpost, u, .step hstep hu, hret⟩

/-- A caller's block step that calls `g` with continuation `k`: for some output `o` satisfying
`g`'s contract, the caller reaches its continuation, block `k` of its function with `o`'s values
and store and its own frames, if the call frame's guard accepts `o`'s tag. -/
theorem Satisfies.call_of_blockStep (hg : Satisfies img g S) {t : Thread σ} {k : Nat}
    {guard : Option Value}
    (hstep : t.blockStep img =
      .ofOption (Thread.enterFn img g args m (.call t.fn k guard :: t.stack)))
    (hpre : S.pre c args m) :
    ∃ o, S.post c o ∧ ∀ t', Frame.accepts guard o.tag = true →
      Thread.enter img t.fn k o.values o.store t.stack = some t' → Thread.Reaches img t t' := by
  obtain ⟨o, hpost, u, hu, hret⟩ := hg.call_ret hstep hpre
  refine ⟨o, hpost, fun t' hacc hent => hu.tail ?_⟩
  show u.blockStep img = .next t'
  rw [hret, Thread.ret_call_of_accepts hacc, hent]
  rfl

/-- A call by name: a caller's thread (of a registered function) whose block ends in
`call ⟨.fn g, args, m⟩` with continuation block `k`, at arguments satisfying `g`'s contract. For
some output `o` satisfying `g`'s contract, the caller reaches its continuation
`Thread.enter img t.fn k o.values o.store t.stack` if the frame's guard accepts `o`'s tag. -/
theorem Satisfies.call (hg : Satisfies img g S) {t : Thread σ} {F : Func σ}
    (hF : img.func t.fn = some F) {fr : CFG.StackFrame Value Target Target.sig Reg.count}
    {k : Nat} (hk : fr.target = .local k)
    (hfin : t.cursor.finish (dialect img.code) = .call ⟨.fn g, args, m⟩ fr)
    (hpre : S.pre c args m) :
    ∃ o, S.post c o ∧ ∀ t', Frame.accepts fr.guard o.tag = true →
      Thread.enter img t.fn k o.values o.store t.stack = some t' → Thread.Reaches img t t' := by
  refine hg.call_of_blockStep ?_ hpre
  rw [Thread.blockStep_of_func hF, hfin, Thread.transfer_call_fn_of _ _ _ _ _ _ _ hk]

/-- A call by name, as a continuation: if every output satisfying `g`'s contract is accepted by the
call frame's guard and leads to a continuation with `Q`, the caller reaches a thread with `Q`. -/
theorem Satisfies.call_cont (hg : Satisfies img g S) {t : Thread σ} {F : Func σ}
    (hF : img.func t.fn = some F) {fr : CFG.StackFrame Value Target Target.sig Reg.count}
    {k : Nat} (hk : fr.target = .local k)
    (hfin : t.cursor.finish (dialect img.code) = .call ⟨.fn g, args, m⟩ fr)
    (hpre : S.pre c args m) {Q : Thread σ → Prop}
    (hrest : ∀ o, S.post c o → Frame.accepts fr.guard o.tag = true ∧
      ∃ t', Thread.enter img t.fn k o.values o.store t.stack = some t' ∧ Q t') :
    ∃ t', Thread.Reaches img t t' ∧ Q t' := by
  obtain ⟨o, hpost, hreach⟩ := hg.call hF hk hfin hpre
  obtain ⟨hacc, t', hent, hQ⟩ := hrest o hpost
  exact ⟨t', hreach t' hacc hent, hQ⟩

/-- A call through a pointer the image resolves to `g` (`img.fnAt`), at callee arguments
satisfying `g`'s contract: as `Satisfies.call`. -/
theorem Satisfies.callDyn (hg : Satisfies img g S) {t : Thread σ} {F : Func σ}
    (hF : img.func t.fn = some F) {fr : CFG.StackFrame Value Target Target.sig Reg.count}
    {k : Nat} (hk : fr.target = .local k) {dargs : CFG.Values Value (Reg.count + 1)}
    (hfin : t.cursor.finish (dialect img.code) = .call ⟨.dyn, dargs, m⟩ fr)
    (hat : img.fnAt (dynAddr dargs) = some g) (hpre : S.pre c (dynArgs dargs) m) :
    ∃ o, S.post c o ∧ ∀ t', Frame.accepts fr.guard o.tag = true →
      Thread.enter img t.fn k o.values o.store t.stack = some t' → Thread.Reaches img t t' := by
  refine hg.call_of_blockStep ?_ hpre
  rw [Thread.blockStep_of_func hF, hfin, Thread.transfer_call_dyn_of _ _ _ _ _ _ hk,
    Thread.enterAt_of_fnAt hat]

/-- A tail call: a thread (of a registered function) whose block ends in a jump to `g` by name,
at arguments satisfying `g`'s contract. For some output satisfying `g`'s contract, the thread
reaches one whose block step returns the output into the thread's frames. -/
theorem Satisfies.tail (hg : Satisfies img g S) {t : Thread σ} {F : Func σ}
    (hF : img.func t.fn = some F)
    (hfin : t.cursor.finish (dialect img.code) = .jump ⟨.fn g, args, m⟩)
    (hpre : S.pre c args m) :
    ∃ o, S.post c o ∧ ∃ u, Thread.Reaches img t u ∧ u.blockStep img = Thread.ret img t.stack o := by
  obtain ⟨o, hpost, tc, u, hent, hu, hret⟩ := hg.under hpre t.stack
  have hstep : t.blockStep img = .next tc := by
    rw [Thread.blockStep_of_func hF, hfin, Thread.transfer_jump_fn, hent]
    rfl
  exact ⟨o, hpost, u, .step hstep hu, hret⟩

/-- A tail call from a thread with no frame: the thread returns, with an output satisfying `g`'s
contract. -/
theorem Satisfies.tail_exec (hg : Satisfies img g S) {t : Thread σ} {F : Func σ}
    (hF : img.func t.fn = some F)
    (hfin : t.cursor.finish (dialect img.code) = .jump ⟨.fn g, args, m⟩)
    (hpre : S.pre c args m) (hs : t.stack = []) :
    ∃ o, S.post c o ∧ Thread.Exec img t o := by
  obtain ⟨o, hpost, u, hu, hret⟩ := hg.tail hF hfin hpre
  rw [hs, Thread.ret_nil] at hret
  exact ⟨o, hpost, hu.exec (.done hret)⟩

/-- A weaker contract: a stronger precondition, a weaker postcondition. -/
theorem Satisfies.mono {S' : FnSpec σ} (hg : Satisfies img g S) (hctx : S'.Ctx → S.Ctx)
    (hpre : ∀ c args m, S'.pre c args m → S.pre (hctx c) args m)
    (hpost : ∀ c o, S.post (hctx c) o → S'.post c o) : Satisfies img g S' := by
  intro c args m h
  obtain ⟨t, o, hent, hexec, hp⟩ := hg (hctx c) args m (hpre c args m h)
  exact ⟨t, o, hent, hexec, hpost c o hp⟩

/-- A weaker contract, the callee's context chosen per entry: from an entry satisfying `S'`'s
precondition, some context of `S` whose precondition holds there and whose every output satisfying
its postcondition satisfies `S'`'s (`Satisfies.mono` chooses the context by a function). -/
theorem Satisfies.weaken {S' : FnSpec σ} (hg : Satisfies img g S)
    (h : ∀ c args m, S'.pre c args m → ∃ c₀, S.pre c₀ args m ∧ ∀ o, S.post c₀ o → S'.post c o) :
    Satisfies img g S' := by
  intro c args m hpre
  obtain ⟨c₀, hpre₀, hpost⟩ := h c args m hpre
  obtain ⟨t, o, hent, hexec, hp⟩ := hg c₀ args m hpre₀
  exact ⟨t, o, hent, hexec, hpost o hp⟩

/-- A contract is one through any kernel. -/
theorem Satisfies.satisfiesK {K : CFG.Values Value Reg.count → σ → Resume σ → Thread σ → Prop}
    (hg : Satisfies img g S) : SatisfiesK img K g S := by
  intro c args m h
  obtain ⟨t, o, hent, hexec, hp⟩ := hg c args m h
  exact ⟨t, hent, hexec.execK hp⟩

/-- Through a kernel that never lets a thread go on (the bare machine's), a contract through the
kernel is a contract. -/
theorem SatisfiesK.satisfies_of_empty
    {K : CFG.Values Value Reg.count → σ → Resume σ → Thread σ → Prop}
    (hK : ∀ args m r t', ¬ K args m r t') (hg : SatisfiesK img K g S) : Satisfies img g S := by
  intro c args m h
  obtain ⟨t, hent, hexec⟩ := hg c args m h
  obtain ⟨o, he, hp⟩ := hexec.exec_of_empty hK
  exact ⟨t, o, hent, he, hp⟩

end X86Proofs.VM
