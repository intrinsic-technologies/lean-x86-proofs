import X86Proofs.VM.Contract
import X86Proofs.VM.Ranked
import X86Proofs.VM.Reach
import X86Proofs.Refine.ReadOnly

/-!
# Environment fragments: what a function assumes of the rest of the image

A registered function, its certificate and its theorems assume things of the image the function is
placed in. A `VmEnvironmentFragment σ` lists them:

- `callees`: the functions it calls or jumps to by name (`Callee`), each with the signature the
  certificate assumes (`sig`), the contract the theorems assume of it (`spec`, given the image and
  the **theorem's** placement, so that it may name a symbol's address, `π.sym "errno"`), and the
  registered contract it is assumed to satisfy (`source`, a `@[vm_spec]` theorem's name, which
  `@[vm_env]` checks, `VM/EnvAttr.lean`);
- `slots`: the pointer slots it calls or jumps through (`Slot`: the 8 bytes at `sym` hold
  `target`'s address);
- `constants`: read-only bytes it reads at a symbol (`Constant`).

Three predicates say that an image gives them:

- `Holds Γ img π`: each callee satisfies its contract in `img`, at the theorem's placement `π`
  (what a theorem takes as `henv`);
- `HoldsCalls Γ img π`: `Holds`, but a callee that makes system calls gives its `calls`
  assumption, its contract through the kernel (`LinuxUserProofs.VM.SatisfiesCalls`), in place of
  `Satisfies` (`Callee.holds`; what a theorem of a function calling one takes as `henv`). For a
  fragment without a deployment obligation or a kernel callee, it is `Holds`
  (`holdsCalls_iff_holds`). `Holds`, its
  `get` and its weakening `mono` are unchanged;
- `Sigs Γ ctx`: the function's view of the signatures is the fragment's (what a certificate takes);
- `Linked Γ π code`: the callees below 4 GiB, each slot holding its target's address in the code
  map, each constant's bytes there (`hlinked`).

`AllOf` is a plain `def` by structural recursion with a trailing `True` (`AllOf [p, q] = p ∧ q ∧
True`), so that `obtain ⟨h₁, h₂, -⟩ := henv` and `henv.1` destructure a fragment of a literal list
and `⟨h₁, h₂, trivial⟩` builds one (`X86ProofsTest/VM/Env.lean`). `List.map` hides the
list from instance search, so `Sigs`, `CalleesBelow` and `Linked` are decided through `decAllOfMap`.

`shape` is the fragment without its specs and sources (`EnvShape`, with decidable equality): what
a function's code fixes, and what `@[vm_env]` compares with the function's frozen fragment.

**Ranked callees** (plan R10; recursion, `VM/Ranked.lean`). A callee on the function's own
recursion (the function itself, or one that reaches it again) cannot be assumed whole: its
contract is the one being proved. It is `ranked`, with the `rank` of its contract's contexts, and
a theorem assumes it only below the current rank: `HoldsBelow Γ img π n` gives a ranked callee's
contract for the contexts of rank below `n` (`SatisfiesBelow`), any other's whole (as `Holds`). A
recursive function's theorem is then a **ranked step**: from `HoldsBelow Γ img π n`, its contract
at rank `n` (`FnSpec.atRank`). The steps of a recursive group close by `Satisfies.of_ranked_list`
(`Satisfies.of_ranked_family` over a literal list): each member's contract, from the others' below
each rank, as a binary's `M.Specs` instantiates them together (`VM/EnvAt.lean`).

The rank lives in the `Callee`, beside the spec it ranks. It is part of the contract a caller
assumes of a ranked callee (its contract below a rank is stated in it), and the callee's step
concludes at the same rank (`(S.atRank rank n)`): the two must agree for the group to close, as
spec and source do, and `@[vm_env]` checks them alike (`VM/EnvAttr.lean`).
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

/-- A function the fragment's function calls by name: its symbol, its declared signature, the
contract the theorems assume of it in the image at the theorem's placement, and the registered
contract (`@[vm_spec]`) it is assumed to satisfy, if any (`none`: a residual assumption). A callee
on the function's own recursion is `ranked`: the theorems assume its contract only below the
current rank of its contexts (`rank`; `HoldsBelow`). In `Type 1`, since a spec has a type of
contexts. -/
structure Callee (σ : Type) where
  name : Sym
  sig : FnSig
  spec : Image σ → Placement → FnSpec σ
  source : Option Lean.Name := none
  /-- On the function's own recursion: assumed only below the current rank (`HoldsBelow`). -/
  ranked : Bool := false
  /-- The rank of the spec's contexts, read only when `ranked`. -/
  rank : (img : Image σ) → (π : Placement) → (spec img π).Ctx → Nat := fun _ _ _ => 0
  /-- For a callee that makes system calls: what the theorems assume of it in the image at the
  theorem's placement in place of `spec`'s contract, its contract through the kernel
  (`LinuxUserProofs.VM.SatisfiesCalls`, which this library does not import). `none`, the default:
  `spec`'s contract. Read by `Callee.holds` and `HoldsCalls`, never by `Holds`. -/
  calls : Option (Image σ → Placement → Prop) := none

/-- A pointer slot the function calls or jumps through: the data symbol whose 8 bytes hold the
address of the function `target`. -/
structure Slot where
  sym : Sym
  target : Sym
  deriving DecidableEq, Repr, Inhabited

/-- Read-only bytes the function reads at a data symbol. -/
structure Constant where
  sym : Sym
  bytes : List UInt8
  deriving DecidableEq, Repr, Inhabited

/-- What a registered function, its certificate and its theorems assume of the rest of the image:
its callees, its pointer slots and its constants. -/
structure VmEnvironmentFragment (σ : Type) where
  callees : List (Callee σ) := []
  slots : List Slot := []
  constants : List Constant := []
  /-- Additional obligations supplied by the program at this placement, such as bounds on
  the execution of its callbacks. A registered theorem requests these with `Deployed`. -/
  deployment : Option (Image σ → Placement → Prop) := none

/-- The program discharges the fragment's named deployment obligations. -/
def VmEnvironmentFragment.Deployed {σ : Type} (Γ : VmEnvironmentFragment σ) (img : Image σ)
    (π : Placement) : Prop :=
  match Γ.deployment with
  | some P => P img π
  | none => True

/-- A fragment's explicit deployment bound applies to its whole kernel segment. -/
def VmEnvironmentFragment.hasCallsDeployment {σ : Type} (Γ : VmEnvironmentFragment σ) : Bool :=
  Γ.deployment.isSome

/-- A callee without its spec and source: its symbol and signature. -/
structure CalleeShape where
  name : Sym
  sig : FnSig
  deriving DecidableEq, Repr, Inhabited

/-- A fragment without its specs and sources: what the function's code fixes. -/
structure EnvShape where
  callees : List CalleeShape := []
  slots : List Slot := []
  constants : List Constant := []
  deriving DecidableEq, Repr, Inhabited

/-- A callee's symbol and signature. -/
def Callee.shape {σ : Type} (g : Callee σ) : CalleeShape := ⟨g.name, g.sig⟩

/-- The fragment without its specs and sources. -/
def VmEnvironmentFragment.shape {σ : Type} (Γ : VmEnvironmentFragment σ) : EnvShape :=
  ⟨Γ.callees.map Callee.shape, Γ.slots, Γ.constants⟩

/-- The registered contract each callee is assumed to satisfy, in order. -/
def VmEnvironmentFragment.sources {σ : Type} (Γ : VmEnvironmentFragment σ) :
    List (Option Lean.Name) :=
  Γ.callees.map Callee.source

/-- Whether each callee is ranked, in order. -/
def VmEnvironmentFragment.ranks {σ : Type} (Γ : VmEnvironmentFragment σ) : List Bool :=
  Γ.callees.map Callee.ranked

/-- Whether each callee supplies its contract through the kernel, in order. -/
def VmEnvironmentFragment.calls {σ : Type} (Γ : VmEnvironmentFragment σ) : List Bool :=
  Γ.callees.map fun g => g.calls.isSome

/-! ## `AllOf` -/

/-- The conjunction of a literal list of propositions, `AllOf [p, q] = (p ∧ q ∧ True)`.
Structural recursion: `whnf` (default transparency) unfolds it on a literal list, which is what
`obtain`, `.1` and `⟨…⟩` use. -/
def AllOf : List Prop → Prop
  | [] => True
  | p :: ps => p ∧ AllOf ps

@[simp] theorem AllOf_nil : AllOf [] = True := rfl
@[simp] theorem AllOf_cons (p : Prop) (ps : List Prop) : AllOf (p :: ps) = (p ∧ AllOf ps) := rfl

/-- `AllOf` is every member. -/
theorem AllOf_iff_forall {ps : List Prop} : AllOf ps ↔ ∀ p ∈ ps, p := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [AllOf_cons, ih]
    constructor
    · rintro ⟨hp, hps⟩ q hq
      cases hq with
      | head => exact hp
      | tail _ hq => exact hps q hq
    · intro h
      exact ⟨h p (.head _), fun q hq => h q (.tail _ hq)⟩

/-- A member of an `AllOf`. -/
theorem AllOf.of_mem {ps : List Prop} (h : AllOf ps) {p : Prop} (hp : p ∈ ps) : p :=
  AllOf_iff_forall.mp h p hp

/-- `AllOf` of a mapped list is the map's every element. -/
theorem AllOf_map_iff.{u} {α : Type u} {l : List α} {f : α → Prop} :
    AllOf (l.map f) ↔ ∀ a ∈ l, f a := by
  rw [AllOf_iff_forall]
  constructor
  · intro h a ha
    exact h _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
  · intro h p hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    exact h a ha

/-- Two lists related pointwise, in order (`List.Forall₂`'s role; there is no Mathlib here). -/
def Forall2.{u, v} {α : Type u} {β : Type v} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ Forall2 R as bs
  | _, _ => False

/-! ## The predicates -/

section Predicates

variable {σ : Type} [PhysicalMemory σ] [WriteGuard σ]

/-- The image gives the fragment's contracts: each callee satisfies the contract assumed of it,
at the theorem's placement `π`. -/
def VmEnvironmentFragment.Holds (Γ : VmEnvironmentFragment σ) (img : Image σ) (π : Placement) :
    Prop :=
  AllOf (Γ.callees.map fun g => Satisfies img g.name (g.spec img π))

/-- **What a fragment assumes of callee `g`**, in `img` at the theorem's placement `π`, a callee
that makes system calls included: its `calls` assumption (its contract through the kernel) if it
has one, else its contract (`Satisfies`). -/
def Callee.holds (g : Callee σ) (img : Image σ) (π : Placement) : Prop :=
  match g.calls with
  | some P => P img π
  | none => Satisfies img g.name (g.spec img π)

/-- **The image gives the fragment's assumptions, callees making system calls included**
(`Callee.holds`): each callee's `calls` assumption if it has one, else its contract. What a theorem
of a function calling a callee through the kernel takes as `henv`. It agrees with `Holds` when the
fragment has no deployment obligation and no callee has a `calls` assumption (`holdsCalls_iff_holds`). -/
def VmEnvironmentFragment.HoldsCalls (Γ : VmEnvironmentFragment σ) (img : Image σ)
    (π : Placement) : Prop :=
  let callees := AllOf (Γ.callees.map fun g => g.holds img π)
  if Γ.hasCallsDeployment then callees ∧ Γ.Deployed img π else callees

/-- What a fragment assumes of callee `g` at rank `n`: a ranked callee's contract for the contexts
of rank below `n` (`SatisfiesBelow`, its `rank`), any other's whole contract. -/
def Callee.HoldsBelow (g : Callee σ) (img : Image σ) (π : Placement) (n : Nat) : Prop :=
  bif g.ranked then SatisfiesBelow img g.name (g.spec img π) (g.rank img π) n
  else Satisfies img g.name (g.spec img π)

/-- The image gives the fragment's contracts below rank `n`: each ranked callee's for the contexts
of rank below `n`, each other's whole (`Callee.HoldsBelow`). What a ranked step takes as `henv`. -/
def VmEnvironmentFragment.HoldsBelow (Γ : VmEnvironmentFragment σ) (img : Image σ)
    (π : Placement) (n : Nat) : Prop :=
  AllOf (Γ.callees.map fun g => g.HoldsBelow img π n)

end Predicates

section Linking

variable {σ : Type}

/-- The function's view of the callees' signatures is the fragment's (what a certificate
assumes). -/
def VmEnvironmentFragment.Sigs (Γ : VmEnvironmentFragment σ) (ctx : FnCtx) : Prop :=
  AllOf (Γ.callees.map fun g => ctx.sigOf g.name = g.sig)

/-- The little-endian bytes of an address, as a slot holds it. -/
def addrBytes (t : BitVec 64) : List UInt8 := (List.range 8).map (storedByte t)

/-- Slot `s` placed at `π` in code `code`: its 8 bytes are in the code map and hold the target's
address, and slot and target are below 4 GiB (the bare machine's `LoadOk` and `GoesTo` bounds). -/
def Slot.LinkedAt (s : Slot) (π : Placement) (code : CodeMap) : Prop :=
  (π.sym s.sym).toNat + 8 ≤ 2 ^ 32 ∧ (π.sym s.target).toNat < 2 ^ 32 ∧
    ∀ x ∈ codeRange (π.sym s.sym) (addrBytes (π.sym s.target)), x ∈ code

/-- Constant `d` placed at `π` in code `code`: its bytes are in the code map at its symbol. -/
def Constant.LinkedAt (d : Constant) (π : Placement) (code : CodeMap) : Prop :=
  ∀ x ∈ codeRange (π.sym d.sym) d.bytes, x ∈ code

/-- Every callee's address below 4 GiB, as a direct branch to it on the bare machine asks. -/
def VmEnvironmentFragment.CalleesBelow (Γ : VmEnvironmentFragment σ) (π : Placement) : Prop :=
  AllOf (Γ.callees.map fun g => (π.sym g.name).toNat < 2 ^ 32)

/-- Placed at `π` in code `code`: the callees below 4 GiB, each slot holding its target's address
(`Slot.LinkedAt`), each constant's bytes in the code map at its symbol (`Constant.LinkedAt`). -/
def VmEnvironmentFragment.Linked (Γ : VmEnvironmentFragment σ) (π : Placement) (code : CodeMap) :
    Prop :=
  Γ.CalleesBelow π ∧ AllOf (Γ.slots.map fun s => s.LinkedAt π code) ∧
    AllOf (Γ.constants.map fun d => d.LinkedAt π code)

end Linking

/-! ## API -/

section Api

variable {σ : Type}

/-- A callee's contract from the fragment, by membership. -/
theorem VmEnvironmentFragment.Holds.get [PhysicalMemory σ] [WriteGuard σ]
    {Γ : VmEnvironmentFragment σ} {img : Image σ} {π : Placement} (h : Γ.Holds img π)
    {g : Callee σ} (hg : g ∈ Γ.callees) : Satisfies img g.name (g.spec img π) :=
  h.of_mem (List.mem_map.mpr ⟨g, hg, rfl⟩)

/-- **Weakening**: callee by callee, in order, each contract of `Γ` giving `Γ'`'s in this image
(`Satisfies.mono`, `Satisfies.weaken`), the fragment `Γ` holding gives `Γ'`. -/
theorem VmEnvironmentFragment.Holds.mono [PhysicalMemory σ] [WriteGuard σ]
    {Γ Γ' : VmEnvironmentFragment σ} {img : Image σ} {π : Placement} (h : Γ.Holds img π)
    (hw : Forall2 (fun g g' : Callee σ =>
      Satisfies img g.name (g.spec img π) → Satisfies img g'.name (g'.spec img π))
      Γ.callees Γ'.callees) : Γ'.Holds img π := by
  unfold VmEnvironmentFragment.Holds at *
  generalize Γ.callees = cs at hw h
  generalize Γ'.callees = cs' at hw
  induction cs generalizing cs' with
  | nil => cases cs' <;> simp_all [Forall2]
  | cons g cs ih =>
    cases cs' with
    | nil => exact hw.elim
    | cons g' cs' => exact ⟨hw.1 h.1, ih h.2 cs' hw.2⟩

/-- The fragment's signature of a callee, by membership. -/
theorem VmEnvironmentFragment.Sigs.get {Γ : VmEnvironmentFragment σ} {ctx : FnCtx}
    (h : Γ.Sigs ctx) {g : Callee σ} (hg : g ∈ Γ.callees) : ctx.sigOf g.name = g.sig :=
  h.of_mem (List.mem_map.mpr ⟨g, hg, rfl⟩)

/-- A callee's address below 4 GiB, by membership. -/
theorem VmEnvironmentFragment.CalleesBelow.get {Γ : VmEnvironmentFragment σ} {π : Placement}
    (h : Γ.CalleesBelow π) {g : Callee σ} (hg : g ∈ Γ.callees) : (π.sym g.name).toNat < 2 ^ 32 :=
  h.of_mem (List.mem_map.mpr ⟨g, hg, rfl⟩)

/-- A linked fragment's slot is linked, by membership. -/
theorem VmEnvironmentFragment.Linked.slot {Γ : VmEnvironmentFragment σ} {π : Placement}
    {code : CodeMap} (h : Γ.Linked π code) {s : Slot} (hs : s ∈ Γ.slots) : s.LinkedAt π code :=
  h.2.1.of_mem (List.mem_map.mpr ⟨s, hs, rfl⟩)

/-- A linked fragment's constant is in the code map, by membership. -/
theorem VmEnvironmentFragment.Linked.constant {Γ : VmEnvironmentFragment σ} {π : Placement}
    {code : CodeMap} (h : Γ.Linked π code) {d : Constant} (hd : d ∈ Γ.constants) :
    d.LinkedAt π code :=
  h.2.2.of_mem (List.mem_map.mpr ⟨d, hd, rfl⟩)

end Api

/-! ## Callees through the kernel -/

section Calls

variable {σ : Type} [PhysicalMemory σ] [WriteGuard σ] {img : Image σ} {π : Placement}

/-- A callee with no `calls` assumption is assumed its contract. -/
theorem Callee.holds_of_calls_none {g : Callee σ} (hc : g.calls = none) :
    g.holds img π ↔ Satisfies img g.name (g.spec img π) := by
  unfold Callee.holds
  rw [hc]

/-- A callee with a `calls` assumption is assumed it. -/
theorem Callee.holds_of_calls_some {g : Callee σ} {P : Image σ → Placement → Prop}
    (hc : g.calls = some P) : g.holds img π ↔ P img π := by
  unfold Callee.holds
  rw [hc]

/-- What the fragment assumes of a callee, by membership. -/
theorem VmEnvironmentFragment.HoldsCalls.get {Γ : VmEnvironmentFragment σ}
    (h : Γ.HoldsCalls img π) {g : Callee σ} (hg : g ∈ Γ.callees) : g.holds img π := by
  have hs : AllOf (Γ.callees.map fun c => c.holds img π) := by
    unfold VmEnvironmentFragment.HoldsCalls at h
    split at h
    · exact h.1
    · exact h
  exact hs.of_mem (List.mem_map.mpr ⟨g, hg, rfl⟩)

/-- A kernel segment's explicit program obligations, at its own image and placement. -/
theorem VmEnvironmentFragment.HoldsCalls.deployed {Γ : VmEnvironmentFragment σ}
    (h : Γ.HoldsCalls img π) (hd : Γ.hasCallsDeployment = true) : Γ.Deployed img π := by
  unfold VmEnvironmentFragment.HoldsCalls at h
  simp only [hd, ite_true] at h
  exact h.2

/-- A callee's contract, by membership, for a callee with no `calls` assumption. -/
theorem VmEnvironmentFragment.HoldsCalls.satisfies {Γ : VmEnvironmentFragment σ}
    (h : Γ.HoldsCalls img π) {g : Callee σ} (hg : g ∈ Γ.callees) (hc : g.calls = none) :
    Satisfies img g.name (g.spec img π) :=
  (Callee.holds_of_calls_none hc).mp (h.get hg)

/-- A callee's `calls` assumption (its contract through the kernel), by membership: the separate
projection a game takes a callee's run through its calls from. -/
theorem VmEnvironmentFragment.HoldsCalls.calls {Γ : VmEnvironmentFragment σ}
    (h : Γ.HoldsCalls img π) {g : Callee σ} (hg : g ∈ Γ.callees)
    {P : Image σ → Placement → Prop} (hc : g.calls = some P) : P img π :=
  (Callee.holds_of_calls_some hc).mp (h.get hg)

/-- Without a deployment obligation or a kernel callee, the two fragment predicates coincide. -/
theorem VmEnvironmentFragment.holdsCalls_iff_holds {Γ : VmEnvironmentFragment σ}
    (hd : Γ.deployment = none) (hnone : ∀ g ∈ Γ.callees, g.calls = none) :
    Γ.HoldsCalls img π ↔ Γ.Holds img π := by
  simp only [VmEnvironmentFragment.HoldsCalls, VmEnvironmentFragment.Holds,
    VmEnvironmentFragment.hasCallsDeployment, hd, Option.isSome_none, Bool.false_eq_true,
    ite_false, AllOf_map_iff]
  exact forall₂_congr fun g hg => Callee.holds_of_calls_none (hnone g hg)

end Calls

/-! ## Ranked callees -/

section Ranked

variable {σ : Type} [PhysicalMemory σ] [WriteGuard σ] {img : Image σ} {π : Placement}

/-- A ranked callee's assumption at rank `n` is its contract below `n`. -/
theorem Callee.HoldsBelow.ranked {g : Callee σ} {n : Nat} (h : g.HoldsBelow img π n)
    (hr : g.ranked = true) : SatisfiesBelow img g.name (g.spec img π) (g.rank img π) n := by
  revert h
  unfold Callee.HoldsBelow
  rw [hr]
  exact id

/-- Any other callee's assumption at a rank is its whole contract. -/
theorem Callee.HoldsBelow.whole {g : Callee σ} {n : Nat} (h : g.HoldsBelow img π n)
    (hr : g.ranked = false) : Satisfies img g.name (g.spec img π) := by
  revert h
  unfold Callee.HoldsBelow
  rw [hr]
  exact id

/-- A callee's whole contract gives what the fragment assumes of it at every rank. -/
theorem Callee.HoldsBelow.of_satisfies {g : Callee σ}
    (h : Satisfies img g.name (g.spec img π)) (n : Nat) : g.HoldsBelow img π n := by
  unfold Callee.HoldsBelow
  cases g.ranked with
  | false => exact h
  | true => exact h.below _ n

/-- What the fragment assumes of a callee at a rank, at every lower rank. -/
theorem Callee.HoldsBelow.mono {g : Callee σ} {n n' : Nat} (h : g.HoldsBelow img π n')
    (hn : n ≤ n') : g.HoldsBelow img π n := by
  revert h
  unfold Callee.HoldsBelow
  cases g.ranked with
  | false => exact id
  | true => exact fun h => h.mono hn

/-- A callee's assumption at rank `n`, by membership. -/
theorem VmEnvironmentFragment.HoldsBelow.get {Γ : VmEnvironmentFragment σ} {n : Nat}
    (h : Γ.HoldsBelow img π n) {g : Callee σ} (hg : g ∈ Γ.callees) : g.HoldsBelow img π n :=
  h.of_mem (List.mem_map.mpr ⟨g, hg, rfl⟩)

/-- The fragment's whole contracts give it below every rank. -/
theorem VmEnvironmentFragment.Holds.below {Γ : VmEnvironmentFragment σ} (h : Γ.Holds img π)
    (n : Nat) : Γ.HoldsBelow img π n :=
  AllOf_map_iff.mpr fun _ hg => .of_satisfies (h.get hg) n

/-- Below a rank, below every lower one. -/
theorem VmEnvironmentFragment.HoldsBelow.mono {Γ : VmEnvironmentFragment σ} {n n' : Nat}
    (h : Γ.HoldsBelow img π n') (hn : n ≤ n') : Γ.HoldsBelow img π n :=
  AllOf_map_iff.mpr fun _ hg => (h.get hg).mono hn

/-- A member of a recursive group: a function, its contract and the contract's rank (what a
ranked callee assumes of it, `VmEnvironmentFragment.member`). -/
structure RankedFn (σ : Type) where
  name : Sym
  spec : FnSpec σ
  rank : spec.Ctx → Nat

/-- **A recursive group, by rank**: if, for every `n`, all members below rank `n` give each its
contract at rank `n`, each satisfies its contract. `Satisfies.of_ranked_family` over a literal list,
as a binary's `M.Specs` closes a group's ranked steps: `⟨…, trivial⟩` builds the step's
conclusion, and `ih.1`, `ih.2.1`, … are the members below `n`. -/
theorem Satisfies.of_ranked_list (G : List (RankedFn σ))
    (step : ∀ n, AllOf (G.map fun g => SatisfiesBelow img g.name g.spec g.rank n) →
      AllOf (G.map fun g => Satisfies img g.name (g.spec.atRank g.rank n))) :
    AllOf (G.map fun g => Satisfies img g.name g.spec) := by
  have h := Satisfies.of_ranked_family (img := img) (ι := Fin G.length)
    (f := fun i => (G[i.1]'i.2).name) (S := fun i => (G[i.1]'i.2).spec)
    (fun i => (G[i.1]'i.2).rank) fun n ih i => by
      refine AllOf_map_iff.mp (step n (AllOf_map_iff.mpr fun g hg => ?_)) _
        (List.getElem_mem i.2)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
      exact ih ⟨j, hj⟩
  refine AllOf_map_iff.mpr fun g hg => ?_
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  exact h ⟨j, hj⟩

end Ranked

/-- An address's bytes are 8. -/
theorem addrBytes_length (t : BitVec 64) : (addrBytes t).length = 8 := by simp [addrBytes]

/-- A linked slot's load, in any store holding the code's bytes. -/
theorem Slot.LinkedAt.memLoad {s : Slot} {π : Placement} {code : CodeMap} {mem : Ram}
    (h : s.LinkedAt π code) (hro : ReadOnlyIn code mem) :
    X86Proofs.memLoad mem (π.sym s.sym) 64 = π.sym s.target :=
  hro.memLoad_of_codeRange h.2.2 (by decide) (by simp [addrBytes]) fun i hi => by
    simp [addrBytes, List.getD_eq_getElem?_getD, List.getElem?_range (by omega : i < 8)]

/-- A linked slot is loadable, in any store holding the code's bytes. -/
theorem Slot.LinkedAt.loadOk {s : Slot} {π : Placement} {code : CodeMap} {mem : Ram}
    (h : s.LinkedAt π code) (hro : ReadOnlyIn code mem) : LoadOk mem (π.sym s.sym) 8 := by
  refine ⟨h.1, fun i hi => ?_⟩
  have hx := h.2.2 _ (mem_codeRange _ (addrBytes (π.sym s.target)) i
    (by rw [addrBytes_length]; exact hi))
  rw [hro _ hx]
  rfl

/-- A linked slot's load is below 4 GiB. -/
theorem Slot.LinkedAt.memLoad_lt {s : Slot} {π : Placement} {code : CodeMap} {mem : Ram}
    (h : s.LinkedAt π code) (hro : ReadOnlyIn code mem) :
    (X86Proofs.memLoad mem (π.sym s.sym) 64).toNat < 2 ^ 32 := by
  rw [h.memLoad hro]
  exact h.2.1

/-! ## Decidability

`Sigs`, `CalleesBelow` and `Linked` are `def`s over `List.map`, so `decide` finds no instance
through them; these decide them element by element (`AllOf_map_iff`). -/

/-- `AllOf` of a mapped list whose every element is decidable. -/
def decAllOfMap.{u} {α : Type u} (l : List α) (f : α → Prop) [∀ a, Decidable (f a)] :
    Decidable (AllOf (l.map f)) :=
  decidable_of_iff (∀ a ∈ l, f a) AllOf_map_iff.symm

section Decidable

variable {σ : Type}

instance (Γ : VmEnvironmentFragment σ) (ctx : FnCtx) : Decidable (Γ.Sigs ctx) :=
  decAllOfMap Γ.callees _

instance (s : Slot) (π : Placement) (code : CodeMap) : Decidable (s.LinkedAt π code) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance (d : Constant) (π : Placement) (code : CodeMap) : Decidable (d.LinkedAt π code) :=
  inferInstanceAs (Decidable (∀ x ∈ _, _))

instance (Γ : VmEnvironmentFragment σ) (π : Placement) : Decidable (Γ.CalleesBelow π) :=
  decAllOfMap Γ.callees _

instance (Γ : VmEnvironmentFragment σ) (π : Placement) (code : CodeMap) :
    Decidable (Γ.Linked π code) :=
  @instDecidableAnd _ _ inferInstance
    (@instDecidableAnd _ _ (decAllOfMap Γ.slots _) (decAllOfMap Γ.constants _))

end Decidable

end X86Proofs.VM
