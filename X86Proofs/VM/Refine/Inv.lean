import X86Proofs.VM.Refine.Exec

/-!
# Invariants of a function on the VM

An **invariant** states facts of a lifted
function with no user IR: per block of the function, the atoms (`Refine.Atom`) that hold at a
location there, over a ghost **context** of the activation; `done`, what holds of its return. Blocks
are the function's, a call of the function itself enters it in a callee's context (`enter`), and a
call of another function is matched through that function's contract (`Satisfies`), never by its
blocks.

- `Inv fn π Ctx`: `atoms b c` per block, `done c`, `enter c l` (the context of the function's own
  activation called at location `l` from one with context `c`). `Inv.Holds I code c l`: the atoms
  of `l`'s block hold of `l`; `Inv.Done I code c o`, the done atoms of a return.
- **A block's verification condition** (`Inv.BlockVC I img b`): from every location at block `b`
  where the invariant holds in some context `c`, the block's transfer is what `Inv.Next` asks: a
  jump to a block of the function goes where it holds in `c`; a return holds `done c`; a call by
  name with its continuation at block `k` (`Inv.Calls`) is of the function itself, whose entry holds
  in the callee's context and whose every return (its `done` atoms, its tag accepted by the frame)
  resumes the caller where it holds in `c` (`Inv.Resumes`), or of another function through a
  contract (`Satisfies img g S`) whose precondition holds and whose every return satisfying its
  postcondition and accepted resumes the caller where it holds; a stuck block asks nothing (partial
  correctness: a failed guard is stuck). Any other transfer (a tail call, a call through a pointer,
  the kernel) is not one the condition allows. The invariant is **inductive** (`Inv.Inductive`) when
  every block's holds.

**Soundness** (`Inv.sound`): if the invariant is inductive, every execution of the function's
thread (`Thread.Exec`, which returns from its outermost frame) from a location where it holds in
context `c` returns where `done c` holds. The proof is an induction on the execution's length
(`Thread.ExecN`), the stack carrying one context per frame of the function's own calls
(`Inv.StackInv`); a call of another function is passed over by its contract's execution, which is
the thread's own since the VM is deterministic (`Thread.ExecN.reaches`).
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

/-! ## Executions by their length -/

section ExecN

variable {σ : Type} [PhysicalMemory σ] [WriteGuard σ] {img : Image σ}

/-- From `t`, `n` block steps, never stuck, then a return with no frame left with output `o`. -/
inductive Thread.ExecN (img : Image σ) : Thread σ → CFG.Output Value σ Reg.count → Nat → Prop where
  | done {t : Thread σ} {o : CFG.Output Value σ Reg.count} (h : t.blockStep img = .done o) :
      Thread.ExecN img t o 0
  | next {t u : Thread σ} {o : CFG.Output Value σ Reg.count} {n : Nat}
      (h : t.blockStep img = .next u) (tail : Thread.ExecN img u o n) :
      Thread.ExecN img t o (n + 1)

/-- An execution has a length. -/
theorem Thread.Exec.execN {t : Thread σ} {o : CFG.Output Value σ Reg.count}
    (h : Thread.Exec img t o) : ∃ n, Thread.ExecN img t o n := by
  induction h with
  | done h => exact ⟨0, .done h⟩
  | next h _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .next h hn⟩

/-- The block steps from `t` are those of its execution (the VM is deterministic): a thread `t`
reaches executes to the same output, in no more steps. -/
theorem Thread.ExecN.reaches {t u : Thread σ} {o : CFG.Output Value σ Reg.count} {n : Nat}
    (h : Thread.ExecN img t o n) (hr : Thread.Reaches img t u) :
    ∃ m ≤ n, Thread.ExecN img u o m := by
  induction hr generalizing n with
  | refl => exact ⟨n, Nat.le_refl n, h⟩
  | @step t t₁ u hs _ ih =>
    have hs : t.blockStep img = .next t₁ := hs
    cases h with
    | done h' => rw [hs] at h'; cases h'
    | @next _ t' _ n' h' tail =>
      rw [hs] at h'
      cases h'
      obtain ⟨m, hm, hu⟩ := ih tail
      exact ⟨m, by omega, hu⟩

end ExecN

/-! ## Invariants -/

/-- An invariant of the function `fn` at placement `π`, per activation with ghost context `Ctx`: the
atoms at each block (`[.fact False]` at a block it does not cover) and at a return; the context of
the function's own activation called at a location, from the caller's (`enter`). -/
structure Inv (fn : LiftedFn Ram) (π : Placement) (Ctx : Type) where
  /-- The context of the function's own activation called at a location, from the caller's. -/
  enter : Ctx → Loc → Ctx
  /-- What holds at a location at the block. -/
  atoms : Nat → Ctx → List Refine.Atom
  /-- What holds of a return. -/
  done : Ctx → List Refine.Atom

variable {fn : LiftedFn Ram} {π : Placement} {Ctx : Type}

/-- The invariant holds at a location in context `c`. -/
def Inv.Holds (I : Inv fn π Ctx) (code : CodeMap) (c : Ctx) (l : Loc) : Prop :=
  Refine.Atom.All code l.arguments l.store (I.atoms l.label c)

/-- The invariant holds of a return from an activation with context `c`. -/
def Inv.Done (I : Inv fn π Ctx) (code : CodeMap) (c : Ctx) (o : CFG.Output Value Ram Reg.count) :
    Prop :=
  Refine.Atom.All code o.values o.store (I.done c)

/-- Every return of the function's own activation (context `c'`) that a frame guarded by `guard`
accepts resumes the caller at block `k` where the invariant holds in its context `c`. -/
def Inv.Resumes (I : Inv fn π Ctx) (code : CodeMap) (c' c : Ctx) (k : Nat)
    (guard : Option Value) : Prop :=
  ∀ o, I.Done code c' o → Frame.accepts guard o.tag = true → I.Holds code c ⟨k, o.values, o.store⟩

/-- A call, in an activation with context `c`, of function `g` with arguments `args` and memory
`m`, resuming at block `k` under the guard `guard`: of the function itself, its entry holding in
the callee's context and its returns resuming the caller; or of another function through a
contract, its precondition holding and every return satisfying its postcondition, accepted,
resuming the caller where the invariant holds. -/
def Inv.Calls (I : Inv fn π Ctx) (img : Image Ram) (c : Ctx) (g : Sym)
    (args : CFG.Values Value Reg.count) (m : Ram) (k : Nat) (guard : Option Value) : Prop :=
  (g = fn.name ∧ I.Holds img.code (I.enter c ⟨(fn.ir π).entry, args, m⟩)
      ⟨(fn.ir π).entry, args, m⟩ ∧
    I.Resumes img.code (I.enter c ⟨(fn.ir π).entry, args, m⟩) c k guard) ∨
  ∃ S : FnSpec Ram, Satisfies img g S ∧ ∃ cg, S.pre cg args m ∧ ∀ o, S.post cg o →
    Frame.accepts guard o.tag = true → I.Holds img.code c ⟨k, o.values, o.store⟩

/-- What a block's transfer must satisfy in context `c`: a jump to a block of the function, the
invariant there; a call by name, `Inv.Calls` at its continuation; a return, `done c`. A stuck block
asks nothing; any other transfer is not allowed. -/
def Inv.Next (I : Inv fn π Ctx) (img : Image Ram) (c : Ctx) :
    CFG.Transfer Value Ram Target Target.sig Reg.count → Prop
  | .jump ⟨.local b, args, m⟩ => I.Holds img.code c ⟨b, args, m⟩
  | .call ⟨.fn g, args, m⟩ fr => ∀ k, fr.target = .local k → I.Calls img c g args m k fr.guard
  | .returned o => I.Done img.code c o
  | .stuck => True
  | _ => False

/-- The verification condition of block `b`: from any location there where the invariant holds. -/
def Inv.BlockVC (I : Inv fn π Ctx) (img : Image Ram) (b : Nat) : Prop :=
  ∀ (c : Ctx) (l : Loc), l.label = b → I.Holds img.code c l →
    I.Next img c ((fn.ir π).run img.code l)

/-- The invariant is inductive: every block's verification condition holds. -/
def Inv.Inductive (I : Inv fn π Ctx) (img : Image Ram) : Prop :=
  ∀ b, I.BlockVC img b

/-- The frames of the function's own calls in an activation with context `c`, each resuming its
caller where the invariant holds in the caller's context, the outermost activation's being `c₀`. -/
def Inv.StackInv (I : Inv fn π Ctx) (code : CodeMap) (c₀ : Ctx) :
    Ctx → List (Frame Ram) → Prop
  | c, [] => c = c₀
  | c, .call f k guard :: rest => f = fn.name ∧ ∃ c', I.Resumes code c c' k guard ∧
      I.StackInv code c₀ c' rest
  | _, _ => False

variable {img : Image Ram} {I : Inv fn π Ctx}

/-- A transfer that goes on as a thread is not stuck. -/
private theorem ofOption_ne_done {x : Option (Thread Ram)} {o : CFG.Output Value Ram Reg.count} :
    Thread.Outcome.ofOption x ≠ .done o := by
  cases x <;> simp

/-- Every execution of length `n` from a thread of the function at a location where the invariant
holds in context `c`, its frames the function's own calls resuming where it holds, returns where it
holds in the outermost activation's context. -/
theorem Inv.done_of_execN (hF : img.func fn.name = some (fn.ir π)) (hI : I.Inductive img)
    {c₀ : Ctx} (n : Nat) :
    ∀ (t : Thread Ram) (o : CFG.Output Value Ram Reg.count), Thread.ExecN img t o n →
      ∀ (c : Ctx) (l : Loc) (s : List (Frame Ram)),
        Thread.enter img fn.name l.label l.arguments l.store s = some t →
        I.Holds img.code c l → I.StackInv img.code c₀ c s → I.Done img.code c₀ o := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro t o hex c l s ht hl hs
  have hstep := Thread.blockStep_of_enter hF ht
  have hvc := hI l.label c l rfl hl
  -- the thread goes on as `u` and executes in `n - 1` steps
  have next : ∀ {u : Thread Ram}, t.blockStep img = .next u →
      ∃ n', n = n' + 1 ∧ Thread.ExecN img u o n' := by
    intro u hu
    cases hex with
    | done h => rw [hu] at h; cases h
    | next h tail =>
      rw [hu] at h
      cases h
      exact ⟨_, rfl, tail⟩
  revert hstep hvc
  generalize (fn.ir π).run img.code l = tr
  intro hstep hvc
  match tr, hvc with
  | .jump ⟨.local b, args, m⟩, hvc =>
    rw [Thread.transfer_jump_local] at hstep
    cases hu : Thread.enter img fn.name b args m s with
    | none =>
      rw [hu] at hstep
      cases hex with
      | done h => rw [hstep] at h; cases h
      | next h _ => rw [hstep] at h; cases h
    | some u =>
      rw [hu] at hstep
      obtain ⟨n', rfl, hu'⟩ := next hstep
      exact ih n' (by omega) u o hu' c ⟨b, args, m⟩ s hu hvc hs
  | .call ⟨.fn g, args, m⟩ fr, hvc =>
    obtain ⟨target, kept, arity, guard⟩ := fr
    cases target with
    | «local» k =>
      rw [Thread.transfer_call_fn] at hstep
      have hk := hvc k rfl
      dsimp only at hk
      rcases hk with ⟨rfl, hentry, hres⟩ | ⟨S, hg, cg, hpre, hpost⟩
      · rw [Thread.enterFn_of_func hF] at hstep
        cases hu : Thread.enter img fn.name (fn.ir π).entry args m (.call fn.name k guard :: s) with
        | none =>
          rw [hu] at hstep
          cases hex with
          | done h => rw [hstep] at h; cases h
          | next h _ => rw [hstep] at h; cases h
        | some u =>
          rw [hu] at hstep
          obtain ⟨n', rfl, hu'⟩ := next hstep
          exact ih n' (by omega) u o hu' _ ⟨(fn.ir π).entry, args, m⟩ _ hu hentry
            ⟨rfl, c, hres, hs⟩
      · obtain ⟨og, hp, t₂, u₂, hent, hr, hret⟩ := hg.under hpre (.call fn.name k guard :: s)
        rw [hent] at hstep
        obtain ⟨n', rfl, ht₂⟩ := next hstep
        obtain ⟨m', hm', hu₂⟩ := ht₂.reaches hr
        cases hu₂ with
        | done h =>
          rw [hret, Thread.ret_call] at h
          split at h
          · exact absurd h ofOption_ne_done
          · cases h
        | @next _ u₃ _ m'' h tail =>
          rw [hret, Thread.ret_call] at h
          split at h
          · rename_i hacc
            cases hu₃ : Thread.enter img fn.name k og.values og.store s with
            | none => rw [hu₃] at h; cases h
            | some u₃' =>
              rw [hu₃] at h
              cases h
              exact ih m'' (by omega) u₃ o tail c ⟨k, og.values, og.store⟩ s hu₃
                (hpost og hp hacc) hs
          · cases h
    | fn _ | dyn | sys | trap | sigreturn =>
      rw [Thread.transfer_call_nonlocal _ _ _ _ _ _ (by simp)] at hstep
      cases hex with
      | done h => rw [hstep] at h; cases h
      | next h _ => rw [hstep] at h; cases h
  | .returned o', hvc =>
    rw [Thread.transfer_returned] at hstep
    cases s with
    | nil =>
      cases hs
      cases hex with
      | done h =>
        rw [hstep, Thread.ret_nil] at h
        cases h
        exact hvc
      | next h _ => rw [hstep, Thread.ret_nil] at h; cases h
    | cons fr rest =>
      cases fr with
      | restorer => exact hs.elim
      | signal _ => exact hs.elim
      | call f k guard =>
        obtain ⟨hf, c', hres, hs'⟩ := hs
        subst hf
        rw [Thread.ret_call] at hstep
        split at hstep
        · rename_i hacc
          cases hu : Thread.enter img fn.name k o'.values o'.store rest with
          | none =>
            rw [hu] at hstep
            cases hex with
            | done h => rw [hstep] at h; cases h
            | next h _ => rw [hstep] at h; cases h
          | some u =>
            rw [hu] at hstep
            obtain ⟨n', rfl, hu'⟩ := next hstep
            exact ih n' (by omega) u o hu' c' ⟨k, o'.values, o'.store⟩ rest hu
              (hres o' hvc hacc) hs'
        · cases hex with
          | done h => rw [hstep] at h; cases h
          | next h _ => rw [hstep] at h; cases h
  | .stuck, _ =>
    rw [Thread.transfer_stuck] at hstep
    cases hex with
    | done h => rw [hstep] at h; cases h
    | next h _ => rw [hstep] at h; cases h

/-- **Partial correctness.** With the invariant inductive, an execution of the function's thread
with no frame from a location where it holds in context `c` returns where `done c` holds. -/
theorem Inv.sound (hF : img.func fn.name = some (fn.ir π)) (hI : I.Inductive img) {c : Ctx}
    {l : Loc} {t : Thread Ram} {o : CFG.Output Value Ram Reg.count}
    (ht : Thread.enter img fn.name l.label l.arguments l.store [] = some t)
    (hl : I.Holds img.code c l) (he : Thread.Exec img t o) : I.Done img.code c o := by
  obtain ⟨n, hn⟩ := he.execN
  exact Inv.done_of_execN hF hI n t o hn c l [] ht hl rfl

end X86Proofs.VM
