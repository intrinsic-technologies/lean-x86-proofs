import X86Proofs.VM.Env

/-!
# A fragment at a binary: its residual obligations and its recursive groups

The lift of a binary with the registry instantiates at the binary's image (`M.Specs`) the
registered contracts it can discharge there. A contract that assumes the rest of the image through
a fragment `Γ` (`VM/Env.lean`) takes `(hlinked : Γ.Linked π img.code) (henv : Γ.Holds img π)`:

- `hlinked` is `M.Image`'s `linked_<F>`, proved one fact at a time;
- `henv` is `⟨i₁, …, iₙ, trivial⟩`, one term per callee: the instance of the callee's `source` when
  `M.Specs` has that instance: stated before this one, or, for a ranked callee, a step of the
  recursive group closed with it; else a **residual** obligation, a named hypothesis of the
  instance, `(h_g : Satisfies image "g" (Γ.calleeSpec k image place_F))`. So a callee of the image
  whose `source` has no instance there leaves such a hypothesis. A contract with a callee that is
  no function of the image is not instantiated.

`calleeSpec Γ k` is the spec the fragment assumes of its `k`-th callee. The hypothesis is the
`k`-th conjunct of `Γ.Holds image place_F` by unfolding alone (`Γ`, `List.drop` and `List.map` on
a literal list), so the anonymous constructor takes it as it is, and no spec is written twice.

**Recursive groups**. A recursive function's registered contract is a ranked step
(`(n : Nat) (henv : Γ.HoldsBelow img π n)`, concluding `Satisfies img "f" (S.atRank rank n)`).
`M.Specs` closes the steps of a group, whose fragments rank one another, together:

- `Satisfies.of_ranked_list [m₁, …, mₖ] fun n ih => ⟨step₁, …, stepₖ, trivial⟩`, each member
  `mᵢ = Γ.member k image place_G` the ranked callee `k` of a member's fragment `Γ` naming it (its
  spec and rank, at that member's placement `place_G`: no spec is written), each step's ranked
  callees of the group `ih.1`, `ih.2.1`, …;
- each member's contract then, stated by `ranked_contract% (fun n henv => step …)`: the contract
  `Satisfies img "f" S` the step closes to, read off the step's conclusion.

A step whose ranked callees are all outside its group closes alone (`Satisfies.of_steps`), its
ranked callees' instances below each rank (`Satisfies.below`).
-/

namespace X86Proofs.VM

/-- The spec a fragment assumes of its `k`-th callee (from 0), given the image and the theorem's
placement: the callee's `spec`; past the last callee, a spec no entry meets. -/
def VmEnvironmentFragment.calleeSpec {σ : Type} (Γ : VmEnvironmentFragment σ) (k : Nat) :
    Image σ → Placement → FnSpec σ :=
  match Γ.callees.drop k with
  | g :: _ => g.spec
  | [] => fun _ _ => ⟨Unit, fun _ _ _ => False, fun _ _ => True⟩

/-- The proposition a `HoldsCalls` binder requires of its callee at index `k`, with both
the image and the caller's placement instantiated. An out-of-range index has no witness. -/
def VmEnvironmentFragment.calleeHolds {σ : Type} [X86.Machine.PhysicalMemory σ] [Lift.WriteGuard σ]
    (Γ : VmEnvironmentFragment σ) (k : Nat) (img : Image σ) (π : Placement) : Prop :=
  match Γ.callees.drop k with
  | g :: _ => g.holds img π
  | [] => False

/-- `calleeSpec` at a callee's index is that callee's spec. -/
theorem VmEnvironmentFragment.calleeSpec_of_getElem? {σ : Type} {Γ : VmEnvironmentFragment σ}
    {k : Nat} {g : Callee σ} (h : Γ.callees[k]? = some g) : Γ.calleeSpec k = g.spec := by
  unfold VmEnvironmentFragment.calleeSpec
  rw [← List.head?_drop] at h
  cases hd : Γ.callees.drop k with
  | nil => rw [hd] at h; cases h
  | cons g' _ => rw [hd] at h; cases h; rfl

/-- The `k`-th callee of a fragment (from 0) as a member of a recursive group, in the image `img`
at the theorem's placement `π`: its symbol, its spec and its rank; past the last callee, a member
no entry meets. -/
def VmEnvironmentFragment.member {σ : Type} (Γ : VmEnvironmentFragment σ) (k : Nat)
    (img : Image σ) (π : Placement) : RankedFn σ :=
  match Γ.callees.drop k with
  | g :: _ => ⟨g.name, g.spec img π, g.rank img π⟩
  | [] => ⟨"", ⟨Unit, fun _ _ _ => False, fun _ _ => True⟩, fun _ => 0⟩

open Lean Meta Elab Term in
/-- `ranked_contract% step`, for a ranked step `step : ∀ n, H n → Satisfies img f (S.atRank rank n)`
(`FnSpec.atRank`): the contract it closes to, `Satisfies img f S` (`Satisfies.of_steps`,
`Satisfies.of_ranked_list`), as `M.Specs` states a recursive function's instance. -/
elab "ranked_contract% " e:term : term => do
  let e ← elabTerm e none
  synthesizeSyntheticMVarsNoPostponing
  let ty ← instantiateMVars (← inferType e)
  forallTelescope ty fun xs body => do
    let body ← whnfR body
    let fail {α} : MetaM α := throwError "ranked_contract%: not a ranked step, a function to \
      `Satisfies img f (S.atRank rank n)`:{indentExpr ty}"
    unless xs.size ≥ 1 && body.isAppOf ``Satisfies do fail
    let args := body.getAppArgs
    let spec ← whnfR args.back!
    unless spec.isAppOf ``FnSpec.atRank do fail
    let S := spec.getAppArgs[spec.getAppNumArgs - 3]!
    if S.hasAnyFVar (fun v => xs.contains (.fvar v)) then
      throwError "ranked_contract%: the step's spec depends on its rank or hypothesis:\
        {indentExpr S}"
    return mkAppN body.getAppFn (args.set! (args.size - 1) S)

end X86Proofs.VM
