import X86Proofs.Refine.Lemma.Frames
import X86Proofs.Refine.Tactic

/-!
# `regions`: region arithmetic

A proof that composes calls ends in facts about lists of memory regions (`Refine/Store.lean`,
lean-x86's `Prelude.MemoryRegion`): a callee's regions lie within its caller's (`RegionsWithin`, the
last argument of `RamWriteFrame.trans`), a buffer lies apart from a frame's regions (`Outside`) or
inside one of them (`InRegions`), two regions are apart (`MemoryRegion.Disjoint`), a list is part of
another (`⊆`). Over literal lists they are arithmetic, one fact per element. `regions [lemmas]`
proves them:

1. a definition that computes a list of regions (a generated list of a caller's slots) is unfolded;
2. the goal is taken apart along its lists, by C5's lemmas (`Refine/Lemma/Frames.lean`) and the
   ones below: a conjunction into its parts, an append into its two lists, a list into its
   elements (each of a `RegionsWithin`'s or a `⊆`'s left list, each of an `Outside`'s list). An
   element that is literally one of the other side's needs no arithmetic;
3. what is left is arithmetic, tried for each candidate element until one holds (the region of
   `big` that holds an element of `small`, the region of `InRegions` that holds the bytes):
   `refine_arith` (`Refine.closeArith`: the regions' definitions, the definitions that compute a
   region such as `Activation.region`, and `lemmas` unfolded, then `bv_omega` on the hypotheses
   that share an atom with the goal).

A list that is not literal (a variable `rs`) is closed from the context: a part of the other side
(`RegionsWithin.of_subset`), a hypothesis, or a hypothesis about a list it lies within
(`RegionsWithin.trans`; `Outside.of_within` and `Outside.sub`, which an `Outside` of a literal list
also falls back on). A goal `RamWriteFrame o m big` is a hypothesis `RamWriteFrame o m small` with
`RegionsWithin small big` (`RamWriteFrame.mono`).

On a goal it cannot prove, `regions` fails naming the part: the region no candidate holds, the
region the bytes may overlap, the regions that may overlap.
-/

namespace X86Proofs.Refine

open X86 X86.Machine X86Proofs Prelude

/-! ### One lemma per step -/

/-- No region lies within any. -/
theorem RegionsWithin.nil (big : List MemoryRegion) : RegionsWithin [] big :=
  fun _ h => nomatch h

/-- One region more, inside region `b` of `big`. -/
theorem RegionsWithin.cons {r b : MemoryRegion} {small big : List MemoryRegion} (hb : b ∈ big)
    (h₁ : b.start ≤ r.start) (h₂ : r.start + r.size ≤ b.start + b.size)
    (h : RegionsWithin small big) : RegionsWithin (r :: small) big := by
  intro r' hr'
  rcases List.mem_cons.mp hr' with rfl | hr'
  · exact ⟨b, hb, h₁, h₂⟩
  · exact h r' hr'

/-- One region more, which is one of `big`. -/
theorem RegionsWithin.cons_mem {r : MemoryRegion} {small big : List MemoryRegion} (hr : r ∈ big)
    (h : RegionsWithin small big) : RegionsWithin (r :: small) big :=
  RegionsWithin.cons hr (Nat.le_refl _) (Nat.le_refl _) h

/-- The bytes inside region `r`, one of `regions`. -/
theorem InRegions.of_inRegion {r : MemoryRegion} {regions : List MemoryRegion} {a : BitVec 64}
    {n : Nat} (hr : r ∈ regions) (h : InRegion r a n) : InRegions regions a n :=
  ⟨r, hr, h⟩

/-- Apart from no region: not wrapping (`outside_nil`). -/
theorem Outside.nil {a : BitVec 64} {n : Nat} (h : a.toNat + n ≤ 2 ^ 64) : Outside [] a n :=
  outside_nil.mpr h

/-- Apart from a region and from others (`outside_cons`). -/
theorem Outside.cons {r : MemoryRegion} {rs : List MemoryRegion} {a : BitVec 64} {n : Nat}
    (h : a.toNat + n ≤ r.start ∨ r.start + r.size ≤ a.toNat) (hs : Outside rs a n) :
    Outside (r :: rs) a n :=
  outside_cons.mpr ⟨h, hs⟩

end X86Proofs.Refine

namespace Prelude.MemoryRegion

/-- Regions of the same start and size are equal. -/
theorem eq_of_start_size {r s : MemoryRegion} (h₁ : r.start = s.start) (h₂ : r.size = s.size) :
    r = s := by
  cases r
  cases s
  simp only [mk.injEq]
  exact ⟨h₁, h₂⟩

end Prelude.MemoryRegion

namespace X86Proofs.Refine.Regions

open Lean Meta Elab Tactic
open X86Proofs.Refine Prelude

/-- A region equal to one of a list is in it. -/
theorem mem_of_eq {r b : MemoryRegion} {l : List MemoryRegion} (hb : b ∈ l) (h : r = b) : r ∈ l :=
  h ▸ hb

/-- A list of regions, one more, is part of another. -/
theorem cons_subset {r : MemoryRegion} {l l' : List MemoryRegion} (hr : r ∈ l') (h : l ⊆ l') :
    r :: l ⊆ l' :=
  List.cons_subset.mpr ⟨hr, h⟩

/-- Two lists of regions, each part of another, are together. -/
theorem append_subset {l₁ l₂ l : List MemoryRegion} (h₁ : l₁ ⊆ l) (h₂ : l₂ ⊆ l) : l₁ ++ l₂ ⊆ l :=
  List.append_subset.mpr ⟨h₁, h₂⟩

/-! ### Definitions that compute regions -/

/-- Whether `ty` is a region (`some false`) or a list of regions (`some true`). -/
def regionType? (ty : Expr) : MetaM (Option Bool) := do
  let ty ← whnfR ty
  if ty.isConstOf ``Prelude.MemoryRegion then return some false
  if ty.isAppOfArity ``List 1 then
    if (← whnfR ty.appArg!).isConstOf ``Prelude.MemoryRegion then return some true
  return none

/-- Whether `regions` unfolds definition `c` where it computes a region or a list of them: not a
projection, an instance, a matcher, or the core's operations on lists and conditionals. -/
def unfoldable (c : Name) : MetaM Bool := do
  let env ← getEnv
  let some (.defnInfo _) := env.find? c | return false
  if (← isProjectionFn c) || isMatcherCore env c || (← isInstance c) then return false
  return ![`List, `Array, `Vector, `ite, `dite, `cond, `id, `Option].contains c.getRoot

/-- The definitions applied in `e` to compute a region or a list of regions, each with whether it
computes a list; each subterm visited once. -/
partial def collectDefs (e : Expr) :
    StateRefT (Std.HashSet Expr × Array (Name × Bool)) MetaM Unit := do
  if (← get).1.contains e then return
  modify fun (seen, out) => (seen.insert e, out)
  match e with
  | .app .. | .const .. =>
    if let .const c _ := e.getAppFn then
      if !e.hasLooseBVars && !(← get).2.any (·.1 == c) && (← unfoldable c) then
        if let some ty ← (observing? (inferType e) : MetaM (Option Expr)) then
          if let some isList ← regionType? ty then
            modify fun (seen, out) => (seen, out.push (c, isList))
    for a in e.getAppArgs do collectDefs a
  | .mdata _ b | .proj _ _ b => collectDefs b
  | .lam _ t b _ | .forallE _ t b _ => do collectDefs t; collectDefs b
  | .letE _ t v b _ => do collectDefs t; collectDefs v; collectDefs b
  | _ => pure ()

/-- The definitions in `e` that compute a region or a list of regions (`fr.region`, a generated
list of a caller's slots), each with whether it computes a list. -/
def regionDefs (e : Expr) : MetaM (Array (Name × Bool)) :=
  return ((← (collectDefs e).run ({}, #[])).2).2

/-! ### Lists -/

/-- The elements of a list written with `::`, `[…]` and `++`, its other parts left out. -/
partial def elements (l : Expr) : MetaM (Array Expr) := do
  match_expr l with
  | List.cons _ a t => return #[a] ++ (← elements t)
  | HAppend.hAppend _ _ _ _ xs ys => return (← elements xs) ++ (← elements ys)
  | _ => return #[]

/-- A proof of `x ∈ l` where `x` is literally an element of `l`. -/
partial def memProof? (x l : Expr) : MetaM (Option Expr) := do
  match_expr l with
  | List.cons _ a t =>
    if ← withReducible (isDefEq x a) then
      return some (← mkAppOptM ``List.mem_cons_self #[none, x, t])
    let some p ← memProof? x t | return none
    return some (← mkAppM ``List.mem_cons_of_mem #[a, p])
  | HAppend.hAppend _ _ _ _ xs ys =>
    if let some p ← memProof? x xs then return some (← mkAppM ``List.mem_append_left #[ys, p])
    if let some p ← memProof? x ys then return some (← mkAppM ``List.mem_append_right #[xs, p])
    return none
  | _ => return none

/-- A proof of `xs ⊆ l` where `xs` is literally `l` or a part of it. -/
partial def subsetProof? (xs l : Expr) : MetaM (Option Expr) := do
  if ← withReducible (isDefEq xs l) then return some (← mkAppM ``List.Subset.refl #[xs])
  match_expr l with
  | List.cons _ a t =>
    let some p ← subsetProof? xs t | return none
    return some (← mkAppM ``List.subset_cons_of_subset #[a, p])
  | HAppend.hAppend _ _ _ _ l₁ l₂ =>
    if let some p ← subsetProof? xs l₁ then
      return some (← mkAppM ``List.subset_append_of_subset_left #[l₂, p])
    if let some p ← subsetProof? xs l₂ then
      return some (← mkAppM ``List.subset_append_of_subset_right #[l₁, p])
    return none
  | _ => return none

/-! ### The steps -/

/-- Run `x`; if it fails, the state as before and `false`. -/
def attempt (x : MetaM Unit) : MetaM Bool := do
  let s ← saveState
  try
    x
    return true
  catch _ =>
    s.restore
    return false

/-- Close `g`, a fact on numbers, by `refine_arith` (`closeArith`), else fail with `msg`. -/
def arith (S : Shared) (g : MVarId) (msg : MessageData) : MetaM Unit := do
  unless ← g.withContext (closeArith S g) do throwError msg

/-- `g.apply e`, which must leave `n` goals. -/
def applyN (g : MVarId) (e : Expr) (n : Nat) : MetaM (List MVarId) := do
  let gs ← g.apply e
  unless gs.length = n do throwError "regions: {e} left {gs.length} goals, not {n}"
  return gs

mutual

/-- Prove `g`, a fact about regions, or one on numbers. -/
partial def solve (S : Shared) (g : MVarId) : MetaM Unit := g.withContext do
  let t := (← instantiateMVars (← g.getType)).cleanupAnnotations
  match_expr t with
  | And _ _ => for g' in ← applyN g (mkConst ``And.intro) 2 do solve S g'
  | True => g.assign (mkConst ``True.intro)
  | X86Proofs.Refine.RegionsWithin small big => within S g small big
  | X86Proofs.Refine.Outside rs a n => outside S g rs a n
  | X86Proofs.Refine.InRegions rs a n => inRegions S g rs a n
  | X86Proofs.Refine.RamWriteFrame o m rs => frame S g o m rs
  | Prelude.MemoryRegion.Disjoint r s =>
    let gs ← applyN g (mkConst ``Prelude.MemoryRegion.Disjoint.of_apart) 1
    arith S gs[0]! m!"regions: the regions{indentExpr r}\nand{indentExpr s}\nmay overlap"
  | HasSubset.Subset _ _ xs ys => subset S g xs ys
  | Membership.mem _ _ _ l x => member S g x l
  | Eq α r s =>
    if (← whnfR α).isConstOf ``Prelude.MemoryRegion then regionEq S g r s
    else arith S g m!"regions: no proof by arithmetic of{indentExpr t}"
  | _ => arith S g m!"regions: no proof by arithmetic of{indentExpr t}"

/-- `g : RegionsWithin small big`, along `small`. -/
partial def within (S : Shared) (g : MVarId) (small big : Expr) : MetaM Unit := do
  match_expr small with
  | List.nil _ => discard <| applyN g (← mkAppM ``RegionsWithin.nil #[big]) 0
  | List.cons _ r rest => within S (← element S g r rest big) rest big
  | HAppend.hAppend _ _ _ _ _ _ =>
    for g' in ← applyN g (mkConst ``RegionsWithin.append_left) 2 do solve S g'
  | _ => opaqueWithin S g small big

/-- `g : RegionsWithin (r :: rest) big`: `r` inside a region of `big`, one that is literally `r`,
else the first that holds it by arithmetic. The goal of `rest` left. -/
partial def element (S : Shared) (g : MVarId) (r rest big : Expr) : MetaM MVarId := do
  if let some hr ← memProof? r big then
    return (← applyN g (← mkAppOptM ``RegionsWithin.cons_mem #[r, rest, big, hr]) 1)[0]!
  for b in ← elements big do
    let some hb ← memProof? b big | continue
    let s ← saveState
    try
      let gs ← applyN g (← mkAppOptM ``RegionsWithin.cons #[r, b, rest, big, hb]) 3
      arith S gs[0]! m!""
      arith S gs[1]! m!""
      return gs[2]!
    catch _ => s.restore
  throwError m!"regions: the region{indentExpr r}\nlies inside none of{indentExpr big}"

/-- `g : RegionsWithin small big`, `small` not a literal list: a part of `big`, a hypothesis, or a
hypothesis `RegionsWithin small mid` and `mid` within `big`. -/
partial def opaqueWithin (S : Shared) (g : MVarId) (small big : Expr) : MetaM Unit := do
  if let some p ← subsetProof? small big then
    discard <| applyN g (← mkAppM ``RegionsWithin.of_subset #[p]) 0
    return
  if ← g.assumptionCore then return
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let_expr X86Proofs.Refine.RegionsWithin small' mid := (← instantiateMVars d.type) | continue
    unless ← withReducible (isDefEq small' small) do continue
    let viaMid : MetaM Unit := do
      let gs ← applyN g (← mkAppOptM ``RegionsWithin.trans #[small, mid, big, d.toExpr]) 1
      within S gs[0]! mid big
    if ← attempt viaMid then return
  throwError m!"regions: the regions{indentExpr small}\nlie within{indentExpr big}\n\
    neither as a part of them nor by a hypothesis"

/-- `g : Outside rs a n`, along `rs`, else from a hypothesis (`outsideHyps`). -/
partial def outside (S : Shared) (g : MVarId) (rs a n : Expr) : MetaM Unit := do
  let s ← saveState
  try
    outsideList S g rs a n
  catch e =>
    s.restore
    unless ← outsideHyps S g rs a n do throw e

/-- `g : Outside rs a n`, along `rs`: not wrapping, then apart from each region. -/
partial def outsideList (S : Shared) (g : MVarId) (rs a n : Expr) : MetaM Unit := do
  match_expr rs with
  | List.nil _ =>
    let gs ← applyN g (mkConst ``Outside.nil) 1
    arith S gs[0]! m!"regions: the {n} bytes at {a} may wrap past 2 ^ 64"
  | List.cons _ r rest =>
    let gs ← applyN g (mkConst ``Outside.cons) 2
    arith S gs[0]! m!"regions: the {n} bytes at {a} may overlap the region{indentExpr r}"
    outsideList S gs[1]! rest a n
  | HAppend.hAppend _ _ _ _ xs ys =>
    let gs ← applyN g (mkConst ``Outside.append) 2
    outside S gs[0]! xs a n
    outside S gs[1]! ys a n
  | _ =>
    unless ← outsideHyps S g rs a n do
      throwError m!"regions: no hypothesis puts the {n} bytes at {a} apart from{indentExpr rs}"

/-- `g : Outside rs a n` from a hypothesis: itself, or `Outside ys b m` with `rs` within `ys` and
the `n` bytes at `a` among the `m` at `b` (`Outside.of_within`, `Outside.sub`). -/
partial def outsideHyps (S : Shared) (g : MVarId) (rs a n : Expr) : MetaM Bool := g.withContext do
  if ← g.assumptionCore then return true
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let_expr X86Proofs.Refine.Outside ys b m := (← instantiateMVars d.type) | continue
    let viaHyp : MetaM Unit := do
      let w ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``RegionsWithin #[rs, ys])
      within S w.mvarId! rs ys
      let h ← mkAppM ``Outside.of_within #[d.toExpr, ← instantiateMVars w]
      let gs ← applyN g (← mkAppOptM ``Outside.sub #[rs, b, a, m, n, h]) 2
      arith S gs[0]! m!""
      arith S gs[1]! m!""
    if ← attempt viaHyp then return true
  return false

/-- `g : InRegions rs a n`: inside the first region of `rs` that holds the bytes by arithmetic,
else a hypothesis. -/
partial def inRegions (S : Shared) (g : MVarId) (rs a n : Expr) : MetaM Unit := do
  for b in ← elements rs do
    let some hb ← memProof? b rs | continue
    let inside : MetaM Unit := do
      let gs ← applyN g (← mkAppOptM ``InRegions.of_inRegion #[b, rs, a, n, hb]) 1
      arith S gs[0]! m!""
    if ← attempt inside then return
  if ← g.assumptionCore then return
  throwError m!"regions: the {n} bytes at {a} lie inside none of{indentExpr rs}"

/-- `g : RamWriteFrame o m big`: a hypothesis `RamWriteFrame o m small` with `small` within `big`
(`RamWriteFrame.mono`), or `o` itself. -/
partial def frame (S : Shared) (g : MVarId) (o m big : Expr) : MetaM Unit := do
  if ← withReducible (isDefEq o m) then
    discard <| applyN g (← mkAppM ``RamWriteFrame.refl #[o, big]) 0
    return
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let_expr X86Proofs.Refine.RamWriteFrame o' m' small := (← instantiateMVars d.type) | continue
    unless (← withReducible (isDefEq o' o)) && (← withReducible (isDefEq m' m)) do continue
    let viaHyp : MetaM Unit := do
      let gs ← applyN g (← mkAppOptM ``RamWriteFrame.mono #[o, m, small, big, d.toExpr]) 1
      within S gs[0]! small big
    if ← attempt viaHyp then return
  throwError m!"regions: no frame in context from{indentExpr o}\nto{indentExpr m}\n\
    whose regions lie within{indentExpr big}"

/-- `g : xs ⊆ ys`, along `xs`; a list that is not literal a part of `ys` or a hypothesis. -/
partial def subset (S : Shared) (g : MVarId) (xs ys : Expr) : MetaM Unit := do
  match_expr xs with
  | List.nil _ => discard <| applyN g (← mkAppM ``List.nil_subset #[ys]) 0
  | List.cons _ x rest =>
    let gs ← applyN g (mkConst ``cons_subset) 2
    member S gs[0]! x ys
    subset S gs[1]! rest ys
  | HAppend.hAppend _ _ _ _ _ _ =>
    for g' in ← applyN g (mkConst ``append_subset) 2 do solve S g'
  | _ =>
    if let some p ← subsetProof? xs ys then
      discard <| applyN g p 0
      return
    unless ← g.assumptionCore do
      throwError m!"regions: the regions{indentExpr xs}\nare not literally a part of{indentExpr ys}"

/-- `g : x ∈ ys`: literally an element, else equal to the first that is by arithmetic. -/
partial def member (S : Shared) (g : MVarId) (x ys : Expr) : MetaM Unit := do
  if let some p ← memProof? x ys then
    discard <| applyN g p 0
    return
  for b in ← elements ys do
    let some hb ← memProof? b ys | continue
    let viaEq : MetaM Unit := do
      let gs ← applyN g (← mkAppOptM ``mem_of_eq #[x, b, ys, hb]) 1
      regionEq S gs[0]! x b
    if ← attempt viaEq then return
  unless ← g.assumptionCore do
    throwError m!"regions: the region{indentExpr x}\nis none of{indentExpr ys}"

/-- `g : r = s`, two regions: their starts and their sizes by arithmetic. -/
partial def regionEq (S : Shared) (g : MVarId) (r s : Expr) : MetaM Unit := do
  let gs ← applyN g (mkConst ``Prelude.MemoryRegion.eq_of_start_size) 2
  let msg := m!"regions: the regions{indentExpr r}\nand{indentExpr s}\nmay differ"
  arith S gs[0]! msg
  arith S gs[1]! msg

end

end X86Proofs.Refine.Regions

namespace X86Proofs.Refine

open Lean Meta Elab Tactic

/-- `regions [lemmas]`: a goal built from `RegionsWithin`, `Outside`, `InRegions`, `InRegion`,
`MemoryRegion.Disjoint`, `⊆` and `∈` of regions, region equality, `RamWriteFrame` from a
hypothesis' frame, and `∧`, over literal lists of regions. Definitions that compute a list of
regions are unfolded; the goal is taken apart along its lists, one goal per element; each is proved
literally (an element of the other side) or by `refine_arith` for the first candidate that holds
(`lemmas` and the definitions that compute a region, such as `Activation.region`, unfolded). A list
that is not literal comes from the context. It fails naming the part it cannot prove. -/
syntax (name := regionsTac) "regions" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| regions $[[$ls,*]]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    -- lists computed by definitions, unfolded (a few rounds: a list may be computed from another)
    for _ in [0:4] do
      let g ← getMainGoal
      let lists ← g.withContext do
        return (← Regions.regionDefs (← instantiateMVars (← g.getType))).filter (·.2)
      if lists.isEmpty then break
      let args ← lists.mapM fun (c, _) => `(Lean.Parser.Tactic.simpLemma| $(mkCIdent c):ident)
      evalTactic (← `(tactic| simp -failIfUnchanged only [$args,*]))
      if (← getGoals).isEmpty then return
    let g ← getMainGoal
    let defs ← g.withContext do
      return (← Regions.regionDefs (← instantiateMVars (← g.getType))).filter (!·.2)
    let args ← defs.mapM fun (c, _) => `(Lean.Parser.Tactic.simpLemma| $(mkCIdent c):ident)
    let S ← Shared.new (ls ++ args)
    Regions.solve S g
    replaceMainGoal []

end X86Proofs.Refine
