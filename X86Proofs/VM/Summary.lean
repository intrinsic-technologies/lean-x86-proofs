import X86Proofs.VM.Preserve
import X86Proofs.VM.Contract
import X86Proofs.VM.Compose
import X86Proofs.VM.Instrs

/-!
# Function summaries: the registers a run keeps

A summary of an image (`Image.Summarized`) gives each function a mask of registers that it leaves
unchanged (`keepOf`), or says that it never returns. The kernel checks it on each function's blocks
(`VM/Preserve.lean`). This file proves what it means for runs: `Thread.Exec.keeps` and
`Thread.ExecK.keeps`, and for contracts `FnSpec.keeping`, `Satisfies.keeping` and
`Satisfies.call_keeps`.

A summary counts a register that a function saves and restores as written: the frame contract
(`VM/Frame.lean`) gives it back. The mask of a function with a cut block is bounded by an analysis
of the binary, which the kernel does not check.
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

variable {σ : Type}

/-! ## Masks -/

private theorem maskLe_self (m : Nat) : maskLe m m = true :=
  maskLe_of_testBit fun _ h => h

private theorem eq_zero_of_maskLe_zero {m : Nat} (h : maskLe m 0 = true) : m = 0 :=
  Nat.eq_of_testBit_eq fun i => by
    cases hm : m.testBit i
    · simp
    · simpa using maskLe_spec h i hm

/-! ## Registers kept -/

/-- `after` has, at each register of the mask `m` (by position, below `Reg.count`), the value
`before` has there. -/
def Keeps (m : Nat) (before after : Values Value Reg.count) : Prop :=
  ∀ r (hr : r < Reg.count), m.testBit r = true → after[r] = before[r]

namespace Keeps

variable {m m' : Nat} {a b c : Values Value Reg.count}

/-- Values keep themselves. -/
theorem refl (m : Nat) (a : Values Value Reg.count) : Keeps m a a := fun _ _ _ => rfl

/-- Kept along two changes. -/
theorem trans (h₁ : Keeps m a b) (h₂ : Keeps m b c) : Keeps m a c :=
  fun r hr hbit => (h₂ r hr hbit).trans (h₁ r hr hbit)

/-- A smaller mask is kept too. -/
theorem mono (h : Keeps m a b) (hle : maskLe m' m = true) : Keeps m' a b :=
  fun r hr hbit => h r hr (maskLe_spec hle r hbit)

/-- The empty mask is always kept. -/
theorem zero (a b : Values Value Reg.count) : Keeps 0 a b := fun _ _ hbit => by simp at hbit

/-- One kept register, its bit decided on the mask (`decide`, the default: a literal mask). -/
theorem get (h : Keeps m a b) (r : Nat) (hr : r < Reg.count := by decide)
    (hbit : m.testBit r = true := by decide) : b[r] = a[r] :=
  h r hr hbit

end Keeps

/-! ## What a block's transfer does, from its syntax -/

/-- A transfer goes, by a jump or a call, only to targets that keep the registers of `m`
(`Target.preserves`). -/
def TransferTargets (m : Nat) (keepOf : Sym → Nat) (ks : Nat) :
    CFG.Transfer Value σ Target Target.sig Reg.count → Prop
  | .jump loc => loc.label.preserves m keepOf ks = true
  | .call loc _ => loc.label.preserves m keepOf ks = true
  | _ => True

/-- A transfer stays in its activation: a jump to a block of the same function, a call (whose
frame resumes the function), or stuck; no return and no tail transfer. -/
def TransferStays : CFG.Transfer Value σ Target Target.sig Reg.count → Prop
  | .jump loc => ∃ b, loc.label = .local b
  | .call _ _ => True
  | .returned _ => False
  | .stuck => True

/-- A block whose targets keep the registers of `m` (`Body.targetsPreserve`), run from a scope: its
transfer goes only to such targets. -/
theorem Body.targetsPreserve_eval [PhysicalMemory σ] [WriteGuard σ] (code : CodeMap) {m : Nat}
    {keepOf : Sym → Nat} {ks : Nat} :
    ∀ {n : Nat} (body : Body σ n), Body.targetsPreserve m keepOf ks body = true →
      ∀ (scope : Values Value n) (store : σ),
        TransferTargets m keepOf ks (body.eval (dialect code) scope store)
  | _, .letOp op operands next, hp, scope, store => by
    simp only [Body.targetsPreserve, Bool.or_eq_true] at hp
    simp only [Block.eval]
    rcases hp with hcut | hp
    · have : (dialect (σ := σ) code).eval op (scope.select operands) store = none :=
        OpOn.eval_of_isCut code hcut _ _
      rw [this]
      trivial
    split
    · rename_i v store' _
      exact Body.targetsPreserve_eval code next hp (scope.push v) store'
    · trivial
  | _, .terminate t, hp, scope, store => by
    simp only [Body.targetsPreserve] at hp
    simp only [Block.eval]
    cases t with
    | br e =>
      obtain ⟨l, args⟩ := e
      exact hp
    | condBr c e₁ e₂ =>
      obtain ⟨l₁, a₁⟩ := e₁
      obtain ⟨l₂, a₂⟩ := e₂
      simp only [Terminator.targetsPreserve, Bool.and_eq_true] at hp
      simp only [Terminator.eval]
      split
      · exact hp.1
      · exact hp.2
    | switchBr v cases | switchCall v cases _ =>
      simp only [Terminator.targetsPreserve, List.all_eq_true] at hp
      simp only [Terminator.eval]
      split
      · rename_i edge found
        exact hp _ (mem_of_lookup_edge found)
      · trivial
    | switch v cases =>
      simp only [Terminator.targetsPreserve, List.all_eq_true] at hp
      simp only [Terminator.eval]
      split
      · rename_i key edge hfind
        exact hp (key, edge) (List.mem_of_find?_eq_some hfind)
      · trivial
    | call e cont =>
      obtain ⟨l, args⟩ := e
      exact hp
    | ret values tag => trivial

/-- A block that returns from no activation (`Body.neverReturns`), run from a scope: its transfer
stays in its activation. -/
theorem Body.neverReturns_eval [PhysicalMemory σ] [WriteGuard σ] (code : CodeMap) :
    ∀ {n : Nat} (body : Body σ n), Body.neverReturns body = true →
      ∀ (scope : Values Value n) (store : σ), TransferStays (body.eval (dialect code) scope store)
  | _, .letOp op operands next, hp, scope, store => by
    simp only [Body.neverReturns, Bool.or_eq_true] at hp
    simp only [Block.eval]
    rcases hp with hcut | hp
    · have : (dialect (σ := σ) code).eval op (scope.select operands) store = none :=
        OpOn.eval_of_isCut code hcut _ _
      rw [this]
      trivial
    split
    · rename_i v store' _
      exact Body.neverReturns_eval code next hp (scope.push v) store'
    · trivial
  | _, .terminate t, hp, scope, store => by
    simp only [Block.eval]
    cases t with
    | br e =>
      obtain ⟨l, args⟩ := e
      cases l <;> simp [Body.neverReturns] at hp
      exact ⟨_, rfl⟩
    | condBr c e₁ e₂ =>
      obtain ⟨l₁, a₁⟩ := e₁
      obtain ⟨l₂, a₂⟩ := e₂
      cases l₁ <;> cases l₂ <;> simp [Body.neverReturns] at hp
      simp only [Terminator.eval]
      split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    | switchBr v cases =>
      simp only [Body.neverReturns, List.all_eq_true] at hp
      simp only [Terminator.eval]
      split
      · rename_i edge found
        have hc := hp _ (mem_of_lookup_edge found)
        cases htg : edge.target with
        | «local» b => exact ⟨b, by simp [Edge.eval, htg]⟩
        | _ => simp [htg] at hc
      · trivial
    | switchCall v cases cont =>
      simp only [Terminator.eval]
      split <;> trivial
    | switch v cases =>
      simp only [Body.neverReturns, List.all_eq_true] at hp
      simp only [Terminator.eval]
      split
      · rename_i key edge hfind
        have hc := hp (key, edge) (List.mem_of_find?_eq_some hfind)
        cases htg : edge.target with
        | «local» b => exact ⟨b, by simp [Edge.eval, htg]⟩
        | _ => simp [htg] at hc
      · trivial
    | call e cont => trivial
    | ret values tag => simp [Body.neverReturns] at hp

/-! ## Where a block step goes -/

section Steps

variable {img : Image σ} {f : Sym} {b : Nat} {stack : List (Frame σ)}

/-- Entering the function at an address: entering a function the image resolves it to. -/
theorem Thread.enterAt_eq_some {a : BitVec 64} {args : CFG.Values Value Reg.count} {m : σ}
    {t : Thread σ} (h : Thread.enterAt img a args m stack = some t) :
    ∃ g, img.fnAt a = some g ∧ Thread.enterFn img g args m stack = some t := by
  unfold Thread.enterAt at h
  split at h
  · exact nomatch h
  · rename_i g hg
    exact ⟨g, hg, h⟩

/-- Where a transfer that goes on takes a thread: a block of the same function, a function by
name or at an address (a jump, with the same frames; a call, with the call frame pushed), or a
return into the frames. -/
theorem Thread.transfer_next_cases {tr : CFG.Transfer Value σ Target Target.sig Reg.count}
    {u : Thread σ} (h : Thread.transfer img f b stack tr = .next u) :
    (∃ b' args st, tr = .jump ⟨.local b', args, st⟩ ∧
      Thread.enter img f b' args st stack = some u) ∨
    (∃ g args st, tr = .jump ⟨.fn g, args, st⟩ ∧ Thread.enterFn img g args st stack = some u) ∨
    (∃ args st g, tr = .jump ⟨.dyn, args, st⟩ ∧
      Thread.enterFn img g (dynArgs args) st stack = some u) ∨
    (∃ loc fr k, tr = .call loc fr ∧ fr.target = .local k ∧
      ((∃ b' args st, loc = ⟨.local b', args, st⟩ ∧
          Thread.enter img f b' args st (.call f k fr.guard :: stack) = some u) ∨
       (∃ g args st, loc = ⟨.fn g, args, st⟩ ∧
          Thread.enterFn img g args st (.call f k fr.guard :: stack) = some u) ∨
       (∃ args st g, loc = ⟨.dyn, args, st⟩ ∧
          Thread.enterFn img g (dynArgs args) st (.call f k fr.guard :: stack) = some u))) ∨
    (∃ o, tr = .returned o ∧ Thread.ret img stack o = .next u) := by
  match tr, h with
  | .jump ⟨.local b', args, m⟩, h =>
    simp only [Thread.transfer_jump_local, Thread.Outcome.ofOption_eq_next] at h
    exact Or.inl ⟨b', args, m, rfl, h⟩
  | .jump ⟨.fn g, args, m⟩, h =>
    simp only [Thread.transfer_jump_fn, Thread.Outcome.ofOption_eq_next] at h
    exact Or.inr (Or.inl ⟨g, args, m, rfl, h⟩)
  | .jump ⟨.dyn, args, m⟩, h =>
    simp only [Thread.transfer_jump_dyn, Thread.Outcome.ofOption_eq_next] at h
    obtain ⟨g, -, hg⟩ := Thread.enterAt_eq_some h
    exact Or.inr (Or.inr (Or.inl ⟨args, m, g, rfl, hg⟩))
  | .jump ⟨.sys, args, m⟩, h => exact nomatch h
  | .jump ⟨.trap, args, m⟩, h => exact nomatch h
  | .jump ⟨.sigreturn, args, m⟩, h =>
    have h' := (Thread.transfer_jump_sigreturn img f b stack args m).symm.trans h
    split at h' <;> exact nomatch h'
  | .call ⟨label, args, m⟩ ⟨target, kept, arity, guard⟩, h =>
    cases target with
    | «local» k =>
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, k, rfl, rfl, ?_⟩)))
      cases label with
      | «local» b' =>
        simp only [Thread.transfer_call_local, Thread.Outcome.ofOption_eq_next] at h
        exact Or.inl ⟨b', args, m, rfl, h⟩
      | fn g =>
        simp only [Thread.transfer_call_fn, Thread.Outcome.ofOption_eq_next] at h
        exact Or.inr (Or.inl ⟨g, args, m, rfl, h⟩)
      | dyn =>
        simp only [Thread.transfer_call_dyn, Thread.Outcome.ofOption_eq_next] at h
        obtain ⟨g, -, hg⟩ := Thread.enterAt_eq_some h
        exact Or.inr (Or.inr ⟨args, m, g, rfl, hg⟩)
      | sys => exact nomatch h
      | trap => exact nomatch h
      | sigreturn => exact nomatch h
    | _ => cases label <;> exact nomatch h
  | .returned o, h => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨o, rfl, h⟩)))
  | .stuck, h => exact nomatch h

/-- A return that goes on: into a call frame, at its continuation; or into a restorer frame. -/
theorem Thread.ret_next_cases {o : CFG.Output Value σ Reg.count} {u : Thread σ} :
    ∀ {stack : List (Frame σ)}, Thread.ret img stack o = .next u →
      (∃ g k guard rest, stack = .call g k guard :: rest ∧
        Thread.enter img g k o.values o.store rest = some u) ∨
      (∃ rest, stack = .restorer :: rest)
  | [], h => nomatch h
  | .call g k guard :: rest, h => by
    simp only [Thread.ret_call] at h
    split at h
    · exact Or.inl ⟨g, k, guard, rest, rfl, Thread.Outcome.ofOption_eq_next.mp h⟩
    · exact nomatch h
  | .restorer :: rest, _ => Or.inr ⟨rest, rfl⟩
  | .signal _ :: _, h => nomatch h

/-- Where a transfer that enters the kernel resumes: after a `syscall` or a trap, at a block of the
same function with the same frames; or at the innermost signal frame (`rt_sigreturn`). -/
theorem Thread.transfer_kernel_cases {tr : CFG.Transfer Value σ Target Target.sig Reg.count}
    {a : CFG.Values Value Reg.count} {st : σ} {r : Resume σ}
    (h : Thread.transfer img f b stack tr = .kernel a st r) :
    (∃ args st' fr k,
      (tr = .call ⟨.sys, args, st'⟩ fr ∨ tr = .call ⟨.trap, args, st'⟩ fr) ∧ a = args ∧
        r = .block f b k stack) ∨
    (∃ args st' r', tr = .jump ⟨.sigreturn, args, st'⟩ ∧
      Frame.innermostSignal stack = some r') := by
  match tr, h with
  | .jump ⟨.local b', args, m⟩, h =>
    simp only [Thread.transfer_jump_local] at h
    exact absurd h Thread.Outcome.ofOption_ne_kernel
  | .jump ⟨.fn g, args, m⟩, h =>
    simp only [Thread.transfer_jump_fn] at h
    exact absurd h Thread.Outcome.ofOption_ne_kernel
  | .jump ⟨.dyn, args, m⟩, h =>
    simp only [Thread.transfer_jump_dyn] at h
    exact absurd h Thread.Outcome.ofOption_ne_kernel
  | .jump ⟨.sys, args, m⟩, h => exact nomatch h
  | .jump ⟨.trap, args, m⟩, h => exact nomatch h
  | .jump ⟨.sigreturn, args, m⟩, h =>
    have h' := (Thread.transfer_jump_sigreturn img f b stack args m).symm.trans h
    split at h'
    · rename_i r' hr'
      exact Or.inr ⟨args, m, r', rfl, hr'⟩
    · exact nomatch h'
  | .call ⟨label, args, m⟩ ⟨target, kept, arity, guard⟩, h =>
    cases target with
    | «local» k =>
      cases label with
      | «local» b' =>
        simp only [Thread.transfer_call_local] at h
        exact absurd h Thread.Outcome.ofOption_ne_kernel
      | fn g =>
        simp only [Thread.transfer_call_fn] at h
        exact absurd h Thread.Outcome.ofOption_ne_kernel
      | dyn =>
        simp only [Thread.transfer_call_dyn] at h
        exact absurd h Thread.Outcome.ofOption_ne_kernel
      | sys =>
        simp only [Thread.transfer_call_sys, Thread.Outcome.kernel.injEq] at h
        exact Or.inl ⟨args, m, _, k, Or.inl rfl, h.1.symm, h.2.2.symm⟩
      | trap =>
        simp only [Thread.transfer_call_trap, Thread.Outcome.kernel.injEq] at h
        exact Or.inl ⟨args, m, _, k, Or.inr rfl, h.1.symm, h.2.2.symm⟩
      | sigreturn => exact nomatch h
    | _ => cases label <;> exact nomatch h
  | .returned o, h =>
    simp only [Thread.transfer_returned] at h
    match stack, h with
    | [], h => exact nomatch h
    | .call g k guard :: rest, h =>
      simp only [Thread.ret_call] at h
      split at h
      · exact absurd h Thread.Outcome.ofOption_ne_kernel
      · exact nomatch h
    | .restorer :: rest, h =>
      simp only [Thread.ret_restorer] at h
      split at h
      · exact absurd h Thread.Outcome.ofOption_ne_kernel
      · exact nomatch h
    | .signal _ :: rest, h => exact nomatch h
  | .stuck, h => exact nomatch h

end Steps

/-! ## Summaries -/

/-- A table of masks by key (a symbol's `symKey`), a binary search tree: a lookup compares
numbers, `log n` of them, in the kernel (`kernel_decide`) and by `decide +kernel` alike. -/
inductive MaskTree where
  | nil
  | node (key mask : Nat) (l r : MaskTree)
  deriving Inhabited, Repr

/-- The mask of `key`, `0` if the tree has none. -/
def MaskTree.find : MaskTree → Nat → Nat
  | .nil, _ => 0
  | .node k v l r, x => bif x.blt k then l.find x else bif k.blt x then r.find x else v

/-- `keepOf` summarizes the image, the kernel keeping `ks`: each function `f` of it preserves
`keepOf f` (`Func.Preserves`), a mask within what its signature returns, or returns from no block
(`Func.NeverReturns`). -/
def Image.Summarized (img : Image σ) (keepOf : Sym → Nat) (ks : Nat) : Prop :=
  ∀ f F, img.func f = some F →
    (F.Preserves (keepOf f) keepOf ks ∧ maskLe (keepOf f) (F.sig.args &&& F.sig.ret) = true) ∨
      F.NeverReturns

/-- An entry's part of a summary: its function at its placement preserves its `keepOf`, within
what its signature takes and returns, or never returns (`Image.ofList.summarized`). -/
def Entry.Summarized (keepOf : Sym → Nat) (ks : Nat) (e : Entry σ) : Prop :=
  (e.func.Preserves (keepOf e.fn.name) keepOf ks ∧
    maskLe (keepOf e.fn.name) (e.func.sig.args &&& e.func.sig.ret) = true) ∨ e.func.NeverReturns

/-- The image of a list of entries (and optional symbol aliases with matching keep masks) is
summarized if each entry is. -/
theorem Image.ofList.summarized {entries : List (Entry σ)} {code : CodeMap}
    {aliases : List (Sym × Sym)} {keepOf : Sym → Nat} {ks : Nat}
    (h : ∀ e ∈ entries, e.Summarized keepOf ks)
    (halias : ∀ p ∈ aliases, keepOf p.1 = keepOf p.2 := by simp) :
    (Image.ofList entries code aliases).Summarized keepOf ks := by
  intro f F hf
  obtain ⟨e, he, rfl⟩ := Image.func_eq_some hf
  obtain ⟨hmem, hname⟩ := Image.ofList_entry_eq_some_aliases he
  have hsum := h e hmem
  rcases hname with rfl | hal
  · exact hsum
  · rw [Entry.Summarized, ← halias _ hal] at hsum
    exact hsum

/-- Every entry of a list summarizes: one conjunct per entry, so that a lifted image's proof is
an anonymous constructor of its entries' facts in order. -/
def Entry.AllSummarized (keepOf : Sym → Nat) (ks : Nat) : List (Entry σ) → Prop
  | [] => True
  | e :: es => e.Summarized keepOf ks ∧ Entry.AllSummarized keepOf ks es

/-- Each entry of a list whose entries all summarize summarizes. -/
theorem Entry.AllSummarized.mem {keepOf : Sym → Nat} {ks : Nat} :
    ∀ {l : List (Entry σ)}, Entry.AllSummarized keepOf ks l → ∀ e ∈ l, e.Summarized keepOf ks
  | [], _, _, he => nomatch he
  | _ :: _, ⟨h, hs⟩, e, he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact h
    · exact Entry.AllSummarized.mem hs e he

/-- Appending two summarized entry lists preserves `Entry.AllSummarized` (for balanced chunked
entry lists on large images). -/
theorem Entry.AllSummarized.append {keepOf : Sym → Nat} {ks : Nat}
    {l₁ l₂ : List (Entry σ)} (h₁ : Entry.AllSummarized keepOf ks l₁)
    (h₂ : Entry.AllSummarized keepOf ks l₂) :
    Entry.AllSummarized keepOf ks (l₁ ++ l₂) := by
  induction l₁ with
  | nil => exact h₂
  | cons _ _ ih => exact ⟨h₁.1, ih h₁.2⟩

/-- A function whose blocks are a table summarizes as its table says (`Func.Preserves.ofTable`),
its mask within what its signature takes and returns. Its name and signature are given as literals
(`hname`, `hsig`, by `rfl`), so that the kernel's checks (`h`, `hret`, `by kernel_decide`)
compute the mask from a closed term, whatever the placement. -/
theorem Entry.Summarized.ofTable {keepOf : Sym → Nat} {ks : Nat} {e : Entry σ} (name : Sym)
    (hname : e.fn.name = name) (sig : FnSig) (hsig : e.func.sig = sig)
    (t : Table (Body σ)) (hblocks : ∀ b, e.func.blocks b = t.get? b)
    (h : Table.all (fun body => Body.passes (keepOf name) body &&
      Body.targetsPreserve (keepOf name) keepOf ks body) t = true)
    (hret : maskLe (keepOf name) (sig.args &&& sig.ret) = true) : e.Summarized keepOf ks := by
  subst hname hsig
  exact Or.inl ⟨Func.Preserves.ofTable t hblocks h, hret⟩

/-- A function whose table of blocks returns from none summarizes with any mask
(`Func.NeverReturns.ofTable`). -/
theorem Entry.Summarized.ofTableNever {keepOf : Sym → Nat} {ks : Nat} {e : Entry σ}
    (t : Table (Body σ)) (hblocks : ∀ b, e.func.blocks b = t.get? b)
    (h : Table.all Body.neverReturns t = true) : e.Summarized keepOf ks :=
  Or.inr (Func.NeverReturns.ofTable t hblocks h)

/-- A function the summary gives no register summarizes. -/
theorem Entry.Summarized.ofZero {keepOf : Sym → Nat} {ks : Nat} {e : Entry σ} (name : Sym)
    (hname : e.fn.name = name) (h : keepOf name = 0) : e.Summarized keepOf ks := by
  subst hname
  exact Or.inl ⟨h ▸ Func.Preserves.zero e.func keepOf ks, by rw [h]; simp [maskLe]⟩

/-! ## The invariant of a run -/

/-- A call frame. -/
def Frame.IsCall : Frame σ → Prop
  | .call .. => True
  | _ => False

/-- A call frame resuming a function whose `keepOf` is above `m`. -/
def Frame.KeepsAt (keepOf : Sym → Nat) (m : Nat) : Frame σ → Prop
  | .call g _ _ => maskLe m (keepOf g) = true
  | _ => False

/-- A call frame resuming a function that never returns. -/
def Frame.NeverReturns (img : Image σ) : Frame σ → Prop
  | .call g _ _ => ∃ G, img.func g = some G ∧ G.NeverReturns
  | _ => False

/-- An activation of a function that never returns is on the thread (the current one, of `f`, or
a frame's): the run reaches no return with no frame left. -/
def NoReturnOn (img : Image σ) (f : Sym) (stack : List (Frame σ)) : Prop :=
  (∃ F, img.func f = some F ∧ F.NeverReturns) ∨ ∃ fr ∈ stack, Frame.NeverReturns img fr

/-- An activation that never returns stays on the thread when a call frame is pushed. -/
theorem NoReturnOn.push {img : Image σ} {f g : Sym} {stack : List (Frame σ)} {k : Nat}
    {guard : Option Value} (h : NoReturnOn img f stack) :
    NoReturnOn img g (.call f k guard :: stack) := by
  rcases h with ⟨F, hF, hnr⟩ | ⟨fr, hmem, hs⟩
  · exact Or.inr ⟨_, List.mem_cons_self, ⟨F, hF, hnr⟩⟩
  · exact Or.inr ⟨fr, List.mem_cons_of_mem _ hmem, hs⟩

/-- The invariant of a run from the entry of a function whose `keepOf` is `m`, with entry values
`E`: the thread is at a block's entry, its frames are calls, and either its block's arguments
agree with `E` at `m` and its function and every frame's keep `m`, or an activation of a function
that never returns is on it (`NoReturnOn`). -/
def RunKeeps (img : Image σ) (keepOf : Sym → Nat) (m : Nat) (E : Values Value Reg.count)
    (t : Thread σ) : Prop :=
  ∃ f b args st stack, Thread.enter img f b args st stack = some t ∧
    (∀ fr ∈ stack, Frame.IsCall fr) ∧
    ((maskLe m (keepOf f) = true ∧ Keeps m E args ∧ ∀ fr ∈ stack, Frame.KeepsAt keepOf m fr) ∨
      NoReturnOn img f stack)

/-- Frames that are all calls have no signal frame. -/
theorem Frame.innermostSignal_of_calls :
    ∀ {stack : List (Frame σ)}, (∀ fr ∈ stack, Frame.IsCall fr) →
      Frame.innermostSignal stack = none
  | [], _ => rfl
  | .call _ _ _ :: rest, h => by
    simp only [Frame.innermostSignal_call]
    exact Frame.innermostSignal_of_calls fun fr hfr => h fr (List.mem_cons_of_mem _ hfr)
  | .restorer :: _, h => (h _ List.mem_cons_self : False).elim
  | .signal _ :: _, h => (h _ List.mem_cons_self : False).elim

/-- What the kernel may do resumes a thread from a `syscall` or a trap at a block (any block) of
the function it was in, with its frames, and keeps the registers of `ks` (a process's kernel; the
bare machine's resumes none, `Resumes.of_empty`). The answers per syscall combine as the kernel
relations do (`Resumes.or`, `Resumes.any`, `Resumes.mono`). -/
def Resumes (img : Image σ) (K : CFG.Values Value Reg.count → σ → Resume σ → Thread σ → Prop)
    (ks : Nat) : Prop :=
  ∀ a st f b k stack t', K a st (.block f b k stack) t' →
    ∃ c a' st', Thread.enter img f c a' st' stack = some t' ∧ Keeps ks a a'

/-- A kernel that never lets a thread go on (the bare machine's) resumes as any summary asks. -/
theorem Resumes.of_empty {img : Image σ}
    {K : CFG.Values Value Reg.count → σ → Resume σ → Thread σ → Prop}
    (hK : ∀ a m r t', ¬ K a m r t') (ks : Nat) : Resumes img K ks :=
  fun _ _ _ _ _ _ _ h => (hK _ _ _ _ h).elim

/-- A kernel that answers each `syscall` or trap by resuming its continuation
(`Kernel.resuming img R`) resumes as a summary asks if what it answers keeps `ks` of the entry's
registers. -/
theorem Resumes.resuming {img : Image σ}
    {R : Sym → Nat → CFG.Values Value Reg.count → σ → CFG.Values Value Reg.count → σ → Prop}
    {ks : Nat} (hR : ∀ f b args m regs m', R f b args m regs m' → Keeps ks args regs) :
    Resumes img (Kernel.resuming img R) ks := by
  rintro a st f b k stack t' ⟨f', b', k', stack', hr, regs, m', hRr, hent⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := Resume.block.inj hr
  exact ⟨k, regs, m', hent, hR _ _ _ _ _ _ hRr⟩

/-- Either kernel relation, each resuming as a summary asks, resumes so. -/
theorem Resumes.or {img : Image σ} {K₁ K₂ : KernelAnswer σ} {ks : Nat} (h₁ : Resumes img K₁ ks)
    (h₂ : Resumes img K₂ ks) : Resumes img (K₁.or K₂) ks := by
  rintro a st f b k stack t' (h | h)
  · exact h₁ _ _ _ _ _ _ _ h
  · exact h₂ _ _ _ _ _ _ _ h

/-- Any kernel relation of a list, each resuming as a summary asks, resumes so. -/
theorem Resumes.any {img : Image σ} {Ks : List (KernelAnswer σ)} {ks : Nat}
    (h : ∀ K ∈ Ks, Resumes img K ks) : Resumes img (KernelAnswer.any Ks) ks := by
  rintro a st f b k stack t' ⟨K, hmem, hK⟩
  exact h K hmem _ _ _ _ _ _ _ hK

/-- A kernel relation that allows fewer threads, or one that keeps more registers. -/
theorem Resumes.mono {img : Image σ} {K K' : KernelAnswer σ} {ks ks' : Nat}
    (h : Resumes img K ks) (hsub : ∀ a m r t', K' a m r t' → K a m r t')
    (hks : maskLe ks' ks = true) : Resumes img K' ks' := by
  intro a st f b k stack t' hK
  obtain ⟨c, a', st', hent, hkeep⟩ := h _ _ _ _ _ _ _ (hsub _ _ _ _ hK)
  exact ⟨c, a', st', hent, hkeep.mono hks⟩

section Run

variable [PhysicalMemory σ] [WriteGuard σ] {img : Image σ} {keepOf : Sym → Nat} {ks m : Nat}
  {E : Values Value Reg.count} {t u : Thread σ}

omit [PhysicalMemory σ] [WriteGuard σ] in
private theorem calls_cons {f : Sym} {k : Nat} {guard : Option Value} {stack : List (Frame σ)}
    (h : ∀ fr ∈ stack, Frame.IsCall fr) :
    ∀ fr ∈ (Frame.call f k guard :: stack), Frame.IsCall fr := by
  intro fr hfr
  rcases List.mem_cons.mp hfr with rfl | hfr
  · trivial
  · exact h fr hfr

omit [PhysicalMemory σ] [WriteGuard σ] in
private theorem keepsAt_cons {f : Sym} {k : Nat} {guard : Option Value} {stack : List (Frame σ)}
    (hf : maskLe m (keepOf f) = true) (h : ∀ fr ∈ stack, Frame.KeepsAt keepOf m fr) :
    ∀ fr ∈ (Frame.call f k guard :: stack), Frame.KeepsAt keepOf m fr := by
  intro fr hfr
  rcases List.mem_cons.mp hfr with rfl | hfr
  · exact hf
  · exact h fr hfr

/-- A block step of a thread with an activation that never returns goes on to such a thread. -/
theorem RunKeeps.of_noReturn_next {f : Sym} {b : Nat} {args : Values Value Reg.count} {st : σ}
    {stack : List (Frame σ)} (hcalls : ∀ fr ∈ stack, Frame.IsCall fr)
    (hnoret : NoReturnOn img f stack) (he : Thread.enter img f b args st stack = some t)
    (h : t.blockStep img = .next u) : RunKeeps img keepOf m E u := by
  obtain ⟨F, body, hF, hb, rfl⟩ := Thread.enter_eq_some he
  rw [Thread.blockStep_enter hF] at h
  have hstay : (∃ F', img.func f = some F' ∧ F'.NeverReturns) →
      TransferStays (body.eval (dialect img.code) args st) := by
    rintro ⟨F', hF', hnr⟩
    rw [hF] at hF'
    cases hF'
    exact Body.neverReturns_eval img.code body (hnr b body hb) args st
  generalize body.eval (dialect img.code) args st = tr at h hstay
  rcases Thread.transfer_next_cases h with ⟨b', a', st', rfl, hu⟩ | ⟨g, a', st', rfl, hu⟩ |
    ⟨a', st', g, rfl, hu⟩ | ⟨loc, fr, k, rfl, hk, hcase⟩ | ⟨o, rfl, hret⟩
  · exact ⟨f, b', a', st', stack, hu, hcalls, Or.inr hnoret⟩
  · rcases hnoret with hnr | hfr
    · obtain ⟨_, hl⟩ := hstay hnr
      exact nomatch hl
    · obtain ⟨G, body', hG, hb', rfl⟩ := Thread.enterFn_eq_some hu
      exact ⟨g, G.entry, a', st', stack, Thread.enter_of_blocks hG hb' _ _ _, hcalls,
        Or.inr (Or.inr hfr)⟩
  · rcases hnoret with hnr | hfr
    · obtain ⟨_, hl⟩ := hstay hnr
      exact nomatch hl
    · obtain ⟨G, body', hG, hb', rfl⟩ := Thread.enterFn_eq_some hu
      exact ⟨g, G.entry, _, st', stack, Thread.enter_of_blocks hG hb' _ _ _, hcalls,
        Or.inr (Or.inr hfr)⟩
  · rcases hcase with ⟨b', a', st', rfl, hu⟩ | ⟨g, a', st', rfl, hu⟩ | ⟨a', st', g, rfl, hu⟩
    · exact ⟨f, b', a', st', _, hu, calls_cons hcalls, Or.inr hnoret.push⟩
    · obtain ⟨G, body', hG, hb', rfl⟩ := Thread.enterFn_eq_some hu
      exact ⟨g, G.entry, a', st', _, Thread.enter_of_blocks hG hb' _ _ _, calls_cons hcalls,
        Or.inr hnoret.push⟩
    · obtain ⟨G, body', hG, hb', rfl⟩ := Thread.enterFn_eq_some hu
      exact ⟨g, G.entry, _, st', _, Thread.enter_of_blocks hG hb' _ _ _, calls_cons hcalls,
        Or.inr hnoret.push⟩
  · rcases hnoret with hnr | ⟨fr', hmem, hs⟩
    · exact (hstay hnr : False).elim
    · rcases Thread.ret_next_cases hret with ⟨g, k, guard, rest, rfl, hu⟩ | ⟨rest, rfl⟩
      · have hrest : ∀ x ∈ rest, Frame.IsCall x := fun x hx => hcalls x (List.mem_cons_of_mem _ hx)
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact ⟨g, k, o.values, o.store, rest, hu, hrest, Or.inr (Or.inl hs)⟩
        · exact ⟨g, k, o.values, o.store, rest, hu, hrest, Or.inr (Or.inr ⟨fr', hmem', hs⟩)⟩
      · exact (hcalls _ List.mem_cons_self : False).elim

/-- **A block step keeps the invariant**: in a summarized image, for a nonempty mask. -/
theorem RunKeeps.next (himg : img.Summarized keepOf ks) (hm : m ≠ 0)
    (hI : RunKeeps img keepOf m E t)
    (h : t.blockStep img = .next u) : RunKeeps img keepOf m E u := by
  obtain ⟨f, b, args, st, stack, he, hcalls, hmode⟩ := hI
  rcases hmode with ⟨hmf, hkeep, hframes⟩ | hnoret
  rotate_left
  · exact RunKeeps.of_noReturn_next hcalls hnoret he h
  obtain ⟨F, body, hF, hb, rfl⟩ := Thread.enter_eq_some he
  rcases himg f F hF with ⟨hP, -⟩ | hnr
  rotate_left
  · exact RunKeeps.of_noReturn_next hcalls (Or.inl ⟨F, hF, hnr⟩) he h
  rw [Thread.blockStep_enter hF] at h
  have hpass := Body.passes_eval img.code body (hP b body hb).1 args st
  have htg := Body.targetsPreserve_eval img.code body (hP b body hb).2 args st
  generalize body.eval (dialect img.code) args st = tr at h hpass htg
  have hzero : keepOf f ≠ 0 := fun h0 => hm (eq_zero_of_maskLe_zero (h0 ▸ hmf))
  rcases Thread.transfer_next_cases h with ⟨b', a', st', rfl, hu⟩ | ⟨g, a', st', rfl, hu⟩ |
    ⟨a', st', g, rfl, hu⟩ | ⟨loc, fr, k, rfl, hk, hcase⟩ | ⟨o, rfl, hret⟩
  · refine ⟨f, b', a', st', stack, hu, hcalls, Or.inl ⟨hmf, ?_, hframes⟩⟩
    intro r hr hbit
    exact (hpass r hr hr hr (maskLe_spec hmf r hbit)).trans (hkeep r hr hbit)
  · obtain ⟨G, body', hG, hb', rfl⟩ := Thread.enterFn_eq_some hu
    refine ⟨g, G.entry, a', st', stack, Thread.enter_of_blocks hG hb' _ _ _, hcalls,
      Or.inl ⟨maskLe_trans hmf htg, ?_, hframes⟩⟩
    intro r hr hbit
    exact (hpass r hr hr hr (maskLe_spec hmf r hbit)).trans (hkeep r hr hbit)
  · exact absurd (by simpa [TransferTargets, Target.preserves] using htg) hzero
  · rcases hcase with ⟨b', a', st', rfl, hu⟩ | ⟨g, a', st', rfl, hu⟩ | ⟨a', st', g, rfl, hu⟩
    · refine ⟨f, b', a', st', _, hu, calls_cons hcalls,
        Or.inl ⟨hmf, ?_, keepsAt_cons hmf hframes⟩⟩
      intro r hr hbit
      exact (hpass r hr hr hr (maskLe_spec hmf r hbit)).trans (hkeep r hr hbit)
    · obtain ⟨G, body', hG, hb', rfl⟩ := Thread.enterFn_eq_some hu
      refine ⟨g, G.entry, a', st', _, Thread.enter_of_blocks hG hb' _ _ _, calls_cons hcalls,
        Or.inl ⟨maskLe_trans hmf htg, ?_, keepsAt_cons hmf hframes⟩⟩
      intro r hr hbit
      exact (hpass r hr hr hr (maskLe_spec hmf r hbit)).trans (hkeep r hr hbit)
    · exact absurd (by simpa [TransferTargets, Target.preserves] using htg) hzero
  · rcases Thread.ret_next_cases hret with ⟨g, k, guard, rest, rfl, hu⟩ | ⟨rest, rfl⟩
    · refine ⟨g, k, o.values, o.store, rest, hu,
        fun x hx => hcalls x (List.mem_cons_of_mem _ hx),
        Or.inl ⟨hframes _ List.mem_cons_self, ?_,
          fun x hx => hframes x (List.mem_cons_of_mem _ hx)⟩⟩
      intro r hr hbit
      exact (hpass r hr hr (maskLe_spec hmf r hbit)).trans (hkeep r hr hbit)
    · exact (hcalls _ List.mem_cons_self : False).elim

/-- **The outermost return keeps the entry's values at `m`.** -/
theorem RunKeeps.done (himg : img.Summarized keepOf ks) (hI : RunKeeps img keepOf m E t)
    {o : CFG.Output Value σ Reg.count} (h : t.blockStep img = .done o) : Keeps m E o.values := by
  obtain ⟨f, b, args, st, stack, he, -, hmode⟩ := hI
  obtain ⟨F, body, hF, hb, rfl⟩ := Thread.enter_eq_some he
  rw [Thread.blockStep_enter hF] at h
  obtain ⟨rfl, htr⟩ := Thread.transfer_eq_done h
  have never : F.NeverReturns → False := fun hnr => by
    have := Body.neverReturns_eval img.code body (hnr b body hb) args st
    rw [htr] at this
    exact this
  rcases hmode with ⟨hmf, hkeep, -⟩ | ⟨F', hF', hnr⟩ | ⟨fr, hmem, -⟩
  · rcases himg f F hF with ⟨hP, -⟩ | hnr
    · have hpass := Body.passes_eval img.code body (hP b body hb).1 args st
      rw [htr] at hpass
      intro r hr hbit
      exact (hpass r hr hr (maskLe_spec hmf r hbit)).trans (hkeep r hr hbit)
    · exact (never hnr).elim
  · rw [hF] at hF'
    cases hF'
    exact (never hnr).elim
  · exact nomatch hmem

/-- A thread with the invariant that enters the kernel, resumed as the kernel resumes it
(`Resumes`), keeps the invariant: the kernel keeps `ks`, which is above the mask unless the thread
has an activation that never returns. -/
theorem RunKeeps.kernel (himg : img.Summarized keepOf ks)
    {K : CFG.Values Value Reg.count → σ → Resume σ → Thread σ → Prop} (hK : Resumes img K ks)
    (hI : RunKeeps img keepOf m E t) {a : CFG.Values Value Reg.count} {st : σ} {r : Resume σ}
    (h : t.blockStep img = .kernel a st r) {t' : Thread σ} (ht' : K a st r t') :
    RunKeeps img keepOf m E t' := by
  obtain ⟨f, b, args, st₀, stack, he, hcalls, hmode⟩ := hI
  obtain ⟨F, body, hF, hb, rfl⟩ := Thread.enter_eq_some he
  rw [Thread.blockStep_enter hF] at h
  rcases Thread.transfer_kernel_cases h with ⟨a₀, st₁, fr, k, htr, rfl, rfl⟩ |
    ⟨x, y, r', -, hsig⟩
  rotate_left
  · rw [Frame.innermostSignal_of_calls hcalls] at hsig
    exact nomatch hsig
  obtain ⟨c, a', st', hu, hks⟩ := hK _ _ _ _ _ _ _ ht'
  rcases hmode with ⟨hmf, hkeep, hframes⟩ | hnoret
  · rcases himg f F hF with ⟨hP, -⟩ | hnr
    · have htg := Body.targetsPreserve_eval img.code body (hP b body hb).2 args st₀
      have hpass := Body.passes_eval img.code body (hP b body hb).1 args st₀
      refine ⟨f, c, a', st', stack, hu, hcalls, Or.inl ⟨hmf, ?_, hframes⟩⟩
      rcases htr with htr | htr
      · rw [htr] at htg hpass
        have hle : maskLe (keepOf f) ks = true := htg
        intro r hr hbit
        have hbit' := maskLe_spec hmf r hbit
        exact ((hks r hr (maskLe_spec hle r hbit')).trans (hpass r hr hr hr hbit')).trans
          (hkeep r hr hbit)
      · rw [htr] at htg
        have hz : keepOf f = 0 := by simpa [TransferTargets, Target.preserves] using htg
        have hm0 : m = 0 := eq_zero_of_maskLe_zero (by rw [← hz]; exact hmf)
        rw [hm0]
        exact Keeps.zero _ _
    · exact ⟨f, c, a', st', stack, hu, hcalls, Or.inr (Or.inl ⟨F, hF, hnr⟩)⟩
  · exact ⟨f, c, a', st', stack, hu, hcalls, Or.inr hnoret⟩

/-- An execution from a thread with the invariant returns values that keep `E` at `m`. -/
theorem Thread.Exec.runKeeps (himg : img.Summarized keepOf ks) (hm : m ≠ 0)
    {o : CFG.Output Value σ Reg.count} (hx : Thread.Exec img t o)
    (hI : RunKeeps img keepOf m E t) : Keeps m E o.values := by
  induction hx with
  | done h => exact hI.done himg h
  | next h _ ih => exact ih (hI.next himg hm h)

/-- Every run through the kernel from a thread with the invariant returns values that keep `E` at
`m`, when the kernel resumes a thread where it entered (`Resumes`). -/
theorem Thread.ExecK.runKeeps (himg : img.Summarized keepOf ks) (hm : m ≠ 0)
    {K : CFG.Values Value Reg.count → σ → Resume σ → Thread σ → Prop} (hK : Resumes img K ks)
    {P : CFG.Output Value σ Reg.count → Prop} (hx : Thread.ExecK img K t P)
    (hI : RunKeeps img keepOf m E t) :
    Thread.ExecK img K t (fun o => P o ∧ Keeps m E o.values) := by
  induction hx with
  | done h hP => exact .done h ⟨hP, hI.done himg h⟩
  | next h _ ih => exact .next h (ih (hI.next himg hm h))
  | kernel h hex _ ih => exact .kernel h hex fun t' ht' => ih t' ht' (hI.kernel himg hK h ht')

omit [PhysicalMemory σ] [WriteGuard σ] in
/-- The invariant at a function's entry with no frame. -/
theorem RunKeeps.enterFn {f : Sym} {args : Values Value Reg.count} {st : σ}
    (he : Thread.enterFn img f args st [] = some t) : RunKeeps img keepOf (keepOf f) args t := by
  obtain ⟨F, body, hF, hb, rfl⟩ := Thread.enterFn_eq_some he
  exact ⟨f, F.entry, args, st, [], Thread.enter_of_blocks hF hb _ _ _, by simp,
    Or.inl ⟨maskLe_self _, Keeps.refl _ _, by simp⟩⟩

/-- **The summary of a run.** In a summarized image, an execution from `f`'s entry with no frame
returns, at each register of `keepOf f`, the value it had at the entry: the registers outside
`f`'s transitive clobber mask are unchanged. -/
theorem Thread.Exec.keeps (himg : img.Summarized keepOf ks) {f : Sym}
    {args : Values Value Reg.count}
    {st : σ} (he : Thread.enterFn img f args st [] = some t) {o : CFG.Output Value σ Reg.count}
    (hx : Thread.Exec img t o) : Keeps (keepOf f) args o.values := by
  by_cases hm : keepOf f = 0
  · rw [hm]
    exact Keeps.zero _ _
  exact hx.runKeeps himg hm (RunKeeps.enterFn he)

/-- The same through a kernel that resumes a thread where it entered (`Resumes`). -/
theorem Thread.ExecK.keeps (himg : img.Summarized keepOf ks)
    {K : CFG.Values Value Reg.count → σ → Resume σ → Thread σ → Prop} (hK : Resumes img K ks)
    {f : Sym} {args : Values Value Reg.count} {st : σ}
    (he : Thread.enterFn img f args st [] = some t) {P : CFG.Output Value σ Reg.count → Prop}
    (hx : Thread.ExecK img K t P) :
    Thread.ExecK img K t (fun o => P o ∧ Keeps (keepOf f) args o.values) := by
  by_cases hm : keepOf f = 0
  · exact hx.mono fun o hP => ⟨hP, hm ▸ Keeps.zero _ _⟩
  exact hx.runKeeps himg hm hK (RunKeeps.enterFn he)

/-! ## Contracts -/

/-- Contract `S` whose returned values keep the entry's at `m`: its context also the entry's
arguments. -/
def FnSpec.keeping (S : FnSpec σ) (m : Nat) : FnSpec σ where
  Ctx := S.Ctx × Values Value Reg.count
  pre c args st := S.pre c.1 args st ∧ args = c.2
  post c o := S.post c.1 o ∧ Keeps m c.2 o.values

/-- **A contract with the summary for free**: a function that satisfies `S` in a summarized image
satisfies `S.keeping (keepOf f)`, from the execution its contract has. -/
theorem Satisfies.keeping (himg : img.Summarized keepOf ks) {f : Sym} {S : FnSpec σ}
    (hf : Satisfies img f S) : Satisfies img f (S.keeping (keepOf f)) := by
  rintro ⟨c, a⟩ args st ⟨hpre, rfl⟩
  obtain ⟨t, o, he, hx, hpost⟩ := hf c args st hpre
  exact ⟨t, o, he, hx, hpost, hx.keeps himg he⟩

/-- The same through a kernel that resumes a thread where it entered. -/
theorem SatisfiesK.keeping (himg : img.Summarized keepOf ks)
    {K : CFG.Values Value Reg.count → σ → Resume σ → Thread σ → Prop} (hK : Resumes img K ks)
    {f : Sym} {S : FnSpec σ} (hf : SatisfiesK img K f S) :
    SatisfiesK img K f (S.keeping (keepOf f)) := by
  rintro ⟨c, a⟩ args st ⟨hpre, rfl⟩
  obtain ⟨t, he, hx⟩ := hf c args st hpre
  exact ⟨t, he, hx.keeps himg hK he⟩

/-- **A call by name, with the callee's summary**: as `Satisfies.call`, the callee's output also
keeping the call's arguments at `keepOf g`. -/
theorem Satisfies.call_keeps (himg : img.Summarized keepOf ks) {g : Sym} {S : FnSpec σ} {c : S.Ctx}
    {args : Values Value Reg.count} {st : σ} (hg : Satisfies img g S) {F : Func σ}
    (hF : img.func t.fn = some F) {fr : CFG.StackFrame Value Target Target.sig Reg.count}
    {k : Nat} (hk : fr.target = .local k)
    (hfin : t.cursor.finish (dialect img.code) = .call ⟨.fn g, args, st⟩ fr)
    (hpre : S.pre c args st) :
    ∃ o, S.post c o ∧ Keeps (keepOf g) args o.values ∧ ∀ t', Frame.accepts fr.guard o.tag = true →
      Thread.enter img t.fn k o.values o.store t.stack = some t' → Thread.Reaches img t t' := by
  obtain ⟨o, ⟨hpost, hkeep⟩, hreach⟩ :=
    (hg.keeping himg).call (c := (c, args)) hF hk hfin ⟨hpre, rfl⟩
  exact ⟨o, hpost, hkeep, hreach⟩

end Run

end X86Proofs.VM
