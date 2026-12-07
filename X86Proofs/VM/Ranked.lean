import X86Proofs.VM.Contract

/-!
# Recursion by rank: a contract from itself at lower ranks

A contract (`Satisfies`, `VM/Contract.lean`) is total: the function returns. A proof of the
contract of a function that calls itself, directly or through others, therefore needs a measure
that the calls decrease. Here it is a **rank** on the contract's contexts (`rank : S.Ctx → Nat`),
and the induction is on it, at the level of contracts:

- `FnSpec.below S rank n`: `S` for the contexts of rank below `n`; `FnSpec.atRank S rank n`, for
  those of rank `n`. Each is a contract, with `S`'s postcondition.
- `SatisfiesBelow img f S rank n`: `f` satisfies `S` for the contexts of rank below `n`. It is a
  `Satisfies`, so a call of `f` inside a proof of `f` itself is matched through it like any callee's
  contract (`Satisfies.call`, `Layout.Calls`, `Inv.Calls`, `RankedInv.Calls`): the callee's
  execution is spliced under the caller's frame (`Satisfies.under`), as `Layout.exec` splices a self
  call (there the induction hypothesis is the callee's own UIR activation; here it is the contract
  below the current rank, so the callee's context must be of lower rank).
- `Satisfies.of_ranked`: if, for every `n`, `f` satisfying `S` below rank `n` gives `f`
  satisfying it at rank `n`, then `f` satisfies `S`. `Satisfies.of_ranked_family` is the same for
  a family of functions proved together (mutual recursion): each may assume every member below
  rank `n`.
- `SatisfiesBelow.mono`, `Satisfies.below`, `SatisfiesBelow.succ`, `SatisfiesBelow.of_atRank`:
  below a lower rank, below every rank of a contract satisfied, one more rank, and below a rank
  from every rank under it.
- `Satisfies.of_steps`: a ranked step (the contract at each rank `n` from a hypothesis at `n`)
  whose hypothesis holds at every rank gives the contract. A fragment's ranked callees
  (`VM/Env.lean`, `HoldsBelow`) are such a hypothesis, and `Satisfies.of_ranked_list` closes a
  group of ranked steps.

`X86ProofsExamples/VM/RankedEvenOdd.lean` proves `even`'s contract (mutual recursion with `odd`) by
`Satisfies.of_ranked`, its rank the argument, and both contracts by `Satisfies.of_ranked_family`.
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

variable {σ : Type} [PhysicalMemory σ] [WriteGuard σ]

/-- Contract `S` for the contexts of rank below `n`: `S`'s contexts and postcondition, its
precondition also asking the context's rank below `n`. -/
def FnSpec.below (S : FnSpec σ) (rank : S.Ctx → Nat) (n : Nat) : FnSpec σ where
  Ctx := S.Ctx
  pre c args m := rank c < n ∧ S.pre c args m
  post := S.post

/-- Contract `S` for the contexts of rank `n`: `S`'s contexts and postcondition, its precondition
also asking the context's rank `n`. -/
def FnSpec.atRank (S : FnSpec σ) (rank : S.Ctx → Nat) (n : Nat) : FnSpec σ where
  Ctx := S.Ctx
  pre c args m := rank c = n ∧ S.pre c args m
  post := S.post

/-- Function `f` of the image satisfies `S` for the contexts of rank below `n`. -/
def SatisfiesBelow (img : Image σ) (f : Sym) (S : FnSpec σ) (rank : S.Ctx → Nat) (n : Nat) :
    Prop :=
  Satisfies img f (S.below rank n)

variable {img : Image σ} {f : Sym} {S : FnSpec σ} {rank : S.Ctx → Nat}

/-- Below a rank, below every lower one. -/
theorem SatisfiesBelow.mono {n n' : Nat} (h : SatisfiesBelow img f S rank n') (hn : n ≤ n') :
    SatisfiesBelow img f S rank n :=
  Satisfies.mono h id (fun _ _ _ ⟨hr, hp⟩ => ⟨Nat.lt_of_lt_of_le hr hn, hp⟩) fun _ _ h => h

/-- A contract satisfied is satisfied below every rank. -/
theorem Satisfies.below (h : Satisfies img f S) (rank : S.Ctx → Nat) (n : Nat) :
    SatisfiesBelow img f S rank n :=
  Satisfies.mono h id (fun _ _ _ ⟨_, hp⟩ => hp) fun _ _ h => h

/-- At every rank below `n`: below rank `n`. -/
theorem SatisfiesBelow.of_atRank {n : Nat} (h : ∀ m < n, Satisfies img f (S.atRank rank m)) :
    SatisfiesBelow img f S rank n :=
  fun c args m ⟨hr, hp⟩ => h (rank c) hr c args m ⟨rfl, hp⟩

/-- Below rank `n` and at rank `n`: below rank `n + 1`. -/
theorem SatisfiesBelow.succ {n : Nat} (hb : SatisfiesBelow img f S rank n)
    (ha : Satisfies img f (S.atRank rank n)) : SatisfiesBelow img f S rank (n + 1) := by
  rintro c args m ⟨hr, hp⟩
  by_cases h : rank c < n
  · exact hb c args m ⟨h, hp⟩
  · exact ha c args m ⟨by omega, hp⟩

/-- **Mutual recursion by rank.** Functions `f i` with contracts `S i` and ranks `rank i`: if, for
every `n`, all of them satisfying their contracts below rank `n` gives each its contract at rank
`n`, each satisfies its contract. -/
theorem Satisfies.of_ranked_family {ι : Type} {f : ι → Sym} {S : ι → FnSpec σ}
    (rank : ∀ i, (S i).Ctx → Nat)
    (step : ∀ n, (∀ i, SatisfiesBelow img (f i) (S i) (rank i) n) →
      ∀ i, Satisfies img (f i) ((S i).atRank (rank i) n)) :
    ∀ i, Satisfies img (f i) (S i) := by
  have below : ∀ n i, SatisfiesBelow img (f i) (S i) (rank i) n := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ ⟨hr, _⟩ => absurd hr (Nat.not_lt_zero _)
    | succ n ih => exact fun i => (ih i).succ (step n ih i)
  intro i c args m hpre
  exact below (rank i c + 1) i c args m ⟨Nat.lt_succ_self _, hpre⟩

/-- **Recursion by rank.** If, for every `n`, `f` satisfying `S` for the contexts of rank below `n`
gives `f` satisfying it for those of rank `n`, then `f` satisfies `S`. A call of `f` in the proof
at rank `n` is matched through the hypothesis (a `Satisfies`), the callee's context of rank below
`n`. -/
theorem Satisfies.of_ranked (rank : S.Ctx → Nat)
    (step : ∀ n, SatisfiesBelow img f S rank n → Satisfies img f (S.atRank rank n)) :
    Satisfies img f S :=
  Satisfies.of_ranked_family (ι := Unit) (f := fun _ => f) (S := fun _ => S) (fun _ => rank)
    (fun n ih _ => step n (ih ())) ()

/-- **A ranked step closed**: a step giving `f`'s contract at each rank `n` from a hypothesis
`H n` (a fragment holding below `n`, `VmEnvironmentFragment.HoldsBelow`), the hypothesis holding at
every rank, gives the contract. -/
theorem Satisfies.of_steps {H : Nat → Prop} (step : ∀ n, H n → Satisfies img f (S.atRank rank n))
    (h : ∀ n, H n) : Satisfies img f S :=
  fun c args m hp => step (rank c) (h _) c args m ⟨rfl, hp⟩

end X86Proofs.VM
