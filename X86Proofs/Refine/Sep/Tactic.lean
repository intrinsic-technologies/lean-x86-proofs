import X86Proofs.Refine.Sep.Ram
import X86Proofs.Refine.Tactic

/-!
# `sep`: separation side goals

`sep` closes a memory model's separation goal: bytes readable or writable, two ranges apart, a range
below the model's limit, two addresses equal, and the goals it reduces to these (`ModelInfo
.reductions`: on the bare machine a load's guard `LoadOk` from readable bytes, a store's `StoreOk`
from writable bytes apart from its instruction), for each registered model (`@[sep_model]`,
`Refine/Sep/Reflect.lean`) whose goals it is. In order:

1. **By reflection** (`reflect?`, `Refine/Sep/Reflect.lean`): addresses an atom plus or minus
   literals, lengths literals; one kernel evaluation, whatever the number of facts in context.
2. **By its reductions**, each new goal by `sep`.
3. **By arithmetic on the facts about the goal's atoms** (`fallback`), for what the checker cannot
   read (a length that is not a literal, `p.size`, an address of two atoms): the goal as a part of
   a fact's range (`Model.rd_sub`, `Model.wr_sub`, `Model.ap_sub`) or, where the model's memory is
   injective, two ranges apart as numbers (`Model.ap_of_lt`, `Model.ap_of_injOn`), each numeric
   side goal by `refine_arith`'s arithmetic (`closeArith`: `omega` on the hypotheses that share an
   atom with the goal) with the bounds of those facts (`Model.rd_low`). Only the facts that share
   an atom with the goal's addresses are tried (`addrAtoms`: `fr.rsp` and `x` of
   `fr.rsp - 312 + x + 1`). Of the goals that
   are not a model's predicates, only a bound below the model's limit (`a.toNat + n ≤ limit`) is
   tried this way.

The bare machine's model is registered in `Refine/Sep/Ram.lean`, a LinuxUser process's in
`LinuxUserProofs/Lift/Sep.lean`.

`sep_simp [lemmas] (at h)?`: loads after stores read through the stores with the registered
models' lemmas (`memLoad_memStore_of_rangeApart`, `memLoad_memStore_same` on the bare machine),
each side goal by `decide` or `sep`.
-/

namespace X86Proofs.Refine.Sep

open Lean Meta Elab Tactic

/-- `x86_refine`'s state, for its arithmetic. -/
abbrev Shared := X86Proofs.Refine.Tactic.Shared

/-- `t` with the model's limits as literals, for `omega`. -/
def literalLimits (cs : Consts) (t : Expr) : Expr :=
  t.replace fun e =>
    if e.isAppOfArity ``Model.limit 1 then some (mkNatLit cs.limit)
    else if e.isAppOfArity ``Model.apLimit 1 then some (mkNatLit cs.apLimit)
    else none

/-- The atoms of an address: the terms its sums and differences add, literals left out (`fr.rsp`
and `x` of `fr.rsp - 312 + x + 1`), a field of a structure literal read as the field's value.
Only the facts that share an atom with the goal are tried, as `x86_refine`'s `partOf?` tries its
base's regions first, so that a failure costs what the goal's atoms hold, not the context. -/
partial def addrAtoms (e : Expr) : MetaM (Array Expr) := do
  let e ← instantiateMVars e
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, x, y]) | (``HSub.hSub, #[_, _, _, _, x, y]) =>
    return (← addrAtoms x) ++ (← addrAtoms y)
  | _ =>
    if (← bvLit? e).isSome then return #[]
    let e' ← whnfR e
    if e' != e then return ← addrAtoms e'
    return #[e]

/-- The atom that absolute addresses (literals, sums of literals) share, as the reflected checker
compares them (`Addr.lit`). -/
def absoluteRoot : Expr := mkConst `X86Proofs.Refine.Sep.absoluteAddress

/-- The atoms of the addresses `xs`, an absolute address's `absoluteRoot`. -/
def atomsOf (xs : Array Expr) : MetaM (Array Expr) :=
  xs.foldlM (init := #[]) fun acc x => do
    let as ← addrAtoms x
    return acc ++ (if as.isEmpty then #[absoluteRoot] else as)

/-- A model fact of the context: its kind, its memory (none if it names none), the addresses it
is about, and its type's arguments. -/
def factShape (info : ModelInfo) (t : Expr) : MetaM (Option (Kind × Option Expr × Array Expr)) := do
  let args := t.getAppArgs
  let some c := t.getAppFn.constName? | return none
  if c == info.rd && args.size == 3 then return some (.rd, some args[0]!, #[args[1]!])
  if c == info.wr && args.size == 4 then return some (.wr, some args[1]!, #[args[2]!])
  if c == info.ap && info.apMem && args.size == 5 then
    return some (.ap, some args[0]!, #[args[1]!, args[3]!])
  if c == info.ap && !info.apMem && args.size == 4 then
    return some (.ap, none, #[args[0]!, args[2]!])
  if c == ``Model.injOn && args.size == 4 && args[0]!.isConstOf info.model then
    return some (.injOn, some args[1]!, #[args[2]!])
  if let some hm ← info.injHyp? t then return some (.inj, some hm, #[])
  return none

/-- The context's facts that share an atom with `roots` (at any length), and its `inj` facts,
carried to the memory `m` (as they are if `m` is none): kind, proof, and type. -/
def regionHyps (info : ModelInfo) (m : Option Expr) (roots : Array Expr) :
    MetaM (Array (Kind × Expr × Expr)) := do
  let anc ← match m with
    | some m => ancestors info m
    | none => pure #[]
  let mut out := #[]
  for (t, h) in ← contextFacts do
    let some (k, hm?, addrs) ← factShape info t | continue
    unless k == .inj || (← atomsOf addrs).any roots.contains do continue
    match m, hm? with
    | some _, some hm =>
      let some (_, l) := anc.find? (·.1 == hm) | continue
      let h ← l k h
      out := out.push (k, h, ← instantiateMVars (← inferType h))
    | _, _ => out := out.push (k, h, t)
  return out

/-- The bound of every readable, writable and `injOn` fact that shares an atom with `roots`, as
hypotheses of `g` (`a.toNat + n ≤ limit`, the limit a literal). -/
def withBounds (info : ModelInfo) (cs : Consts) (roots : Array Expr) (g : MVarId) :
    MetaM MVarId := g.withContext do
  let M := mkConst info.model
  let mut g := g
  let mut seen : Std.HashSet Expr := {}
  for (k, h, t) in ← regionHyps info none roots do
    let args := t.getAppArgs
    let bound? : Option (Expr × Expr × Expr) := match k with
      | .rd => some (mkAppN (mkConst ``Model.rd_low) #[M, args[0]!, args[1]!, args[2]!, h],
          args[1]!, args[2]!)
      | .wr => some
          (mkAppN (mkConst ``Model.wr_low) #[M, args[0]!, args[1]!, args[2]!, args[3]!, h],
          args[2]!, args[3]!)
      | .injOn => some (mkAppN (mkConst ``Model.injOn_low) #[M, args[1]!, args[2]!, args[3]!, h],
          args[2]!, args[3]!)
      | _ => none
    let some (pf, a, n) := bound? | continue
    let ty ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[← mkAppM ``BitVec.toNat #[a], n],
      mkNatLit cs.limit]
    if seen.contains ty then continue
    seen := seen.insert ty
    let (_, g') ← (← g.assert `sep_bound ty (← mkExpectedTypeHint pf ty)).intro1P
    g := g'
  return g

/-- Apply `e` to `g`, each new goal by arithmetic (`closeArith`), or fail with `g` unchanged. -/
def applyArith (cs : Consts) (S : Shared) (g : MVarId) (e : Expr) : MetaM Bool := do
  let s ← saveState
  try
    let gs ← g.apply e
    for g' in gs do
      if ← g'.isAssigned then continue
      let g' ← g'.replaceTargetDefEq (literalLimits cs (← instantiateMVars (← g'.getType)))
      unless ← X86Proofs.Refine.Tactic.closeArith S g' do throwError "sep: arithmetic"
    return true
  catch _ =>
    s.restore
    return false

/-- The goal from the facts about its atoms, by arithmetic (see the module's doc), on `g`. -/
def fallbackOn (info : ModelInfo) (cs : Consts) (S : Shared) (g : MVarId) : MetaM Bool :=
    return ← g.withContext do
  let t ← instantiateMVars (← g.getType)
  let args := t.getAppArgs
  let M := mkConst info.model
  let head := t.getAppFn.constName?
  if head == some info.rd && args.size == 3 then
    let (m, b, k) := (args[0]!, args[1]!, args[2]!)
    let roots ← atomsOf #[b]
    let g ← withBounds info cs roots g
    return ← g.withContext do
      for (kd, h, ht) in ← regionHyps info (some m) roots do
        let ha := ht.getAppArgs
        let rd? := match kd with
          | .rd => some (h, ha[1]!, ha[2]!)
          | .wr => if cs.wrReadable then
              some (mkAppN (mkConst ``Model.wr_rd) #[M, ha[0]!, m, ha[2]!, ha[3]!,
                mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true), h],
                ha[2]!, ha[3]!)
            else none
          | _ => none
        let some (h, a, n) := rd? | continue
        if ← applyArith cs S g (mkAppN (mkConst ``Model.rd_sub) #[M, m, a, n, b, k, h]) then
          return true
      return false
  if head == some info.wr && args.size == 4 then
    let (c, m, b, k) := (args[0]!, args[1]!, args[2]!, args[3]!)
    let roots ← atomsOf #[b]
    let g ← withBounds info cs roots g
    return ← g.withContext do
      for (kd, h, ht) in ← regionHyps info (some m) roots do
        unless kd == .wr do continue
        let ha := ht.getAppArgs
        -- the code unified with this fact's alone (an open code is bound by the comparison)
        let s ← saveState
        if ← withReducible (isDefEq ha[0]! c) then
          if ← applyArith cs S g
              (mkAppN (mkConst ``Model.wr_sub) #[M, c, m, ha[2]!, ha[3]!, b, k, h]) then
            return true
        s.restore
      return false
  if head == some info.ap && args.size == (if info.apMem then 5 else 4) then
    let (m?, a, n, b, k) :=
      if info.apMem then (some args[0]!, args[1]!, args[2]!, args[3]!, args[4]!)
      else (none, args[0]!, args[1]!, args[2]!, args[3]!)
    let m ← match m? with
      | some m => pure m
      | none => info.defaultMem
    let roots ← atomsOf #[a, b]
    let g ← withBounds info cs roots g
    return ← g.withContext do
      let hs ← regionHyps info m? roots
      -- apart as numbers, where the memory is injective
      let inj? := if info.injAuto then some (mkConst ``True.intro) else
        hs.findSome? fun (kd, h, _) => if kd == .inj then some h else none
      if let some hi := inj? then
        if ← applyArith cs S g (mkAppN (mkConst ``Model.ap_of_lt) #[M, m, a, n, b, k, hi]) then
          return true
      -- inside a range on which the memory is injective
      for (kd, h, ht) in hs do
        unless kd == .injOn do continue
        let ha := ht.getAppArgs
        if ← applyArith cs S g
            (mkAppN (mkConst ``Model.ap_of_injOn) #[M, m, ha[2]!, ha[3]!, a, n, b, k, h]) then
          return true
      -- parts of the ranges of an apart fact, either way round
      for (kd, h, ht) in hs do
        unless kd == .ap do continue
        let ha := ht.getAppArgs
        let (x, p, y, q) := if info.apMem then (ha[1]!, ha[2]!, ha[3]!, ha[4]!)
          else (ha[0]!, ha[1]!, ha[2]!, ha[3]!)
        if ← applyArith cs S g
            (mkAppN (mkConst ``Model.ap_sub) #[M, m, x, y, a, b, p, q, n, k, h]) then
          return true
        let hs := mkAppN (mkConst ``Model.ap_symm) #[M, m, x, p, y, q, h]
        if ← applyArith cs S g
            (mkAppN (mkConst ``Model.ap_sub) #[M, m, y, x, a, b, q, p, n, k, hs]) then
          return true
      return false
  -- a bound below the model's limit (`a.toNat + n ≤ limit`, the limit by its name or a literal)
  let_expr LE.le _ _ l r := t | return false
  unless (← natLit? r) == some cs.limit do return false
  let_expr HAdd.hAdd _ _ _ _ x _ := l | return false
  let_expr BitVec.toNat _ a := x | return false
  let g ← g.replaceTargetDefEq (mkApp t.appFn! (mkNatLit cs.limit))
  let g ← withBounds info cs (← atomsOf #[a]) g
  X86Proofs.Refine.Tactic.closeArith S g

/-- `fallbackOn` on a copy of `g`, whose proof, its metavariables instantiated and stated as `g`,
closes `g`: the bounds it introduces leave delayed assignments, and a lemma's conclusion states the
model's predicate, both of which a caller such as `simp`'s discharger (at reducible transparency)
does not see through. -/
def fallback (info : ModelInfo) (cs : Consts) (S : Shared) (g : MVarId) : MetaM Bool :=
    return ← g.withContext do
  let c ← mkFreshExprSyntheticOpaqueMVar (← g.getType)
  unless ← fallbackOn info cs S c.mvarId! do return false
  let pf ← instantiateMVars c
  if pf.hasExprMVar then return false
  -- stated as the goal: the model's predicates unfold only at default transparency
  g.assign (← mkExpectedTypeHint pf (← g.getType))
  return true

/-- Whether `t` is one of the goals `sep` proves for the model `info`: its predicates, a reduction's
conclusion, a bound (`_ ≤ _`) or two addresses equal. -/
def ModelInfo.covers (info : ModelInfo) (t : Expr) : MetaM Bool := do
  let some c := t.getAppFn.constName? | return false
  if c == info.rd || c == info.wr || c == info.ap || c == ``LE.le || c == ``Eq then return true
  info.reductions.anyM fun lem => do
    return (← getConstInfo lem).type.getForallBody.getAppFn.constName? == some c

/-- `sep` on the goal `g` for the model `info` (see the module's doc). -/
partial def sepCore (info : ModelInfo) (cs : Consts) (S : IO.Ref (Option Shared)) (g : MVarId) :
    TacticM Unit := withDefault do
  if ← reflect? info g then return
  for lem in info.reductions do
    let s ← saveState
    try
      let gs ← g.apply (← mkConstWithFreshMVarLevels lem)
      for g' in gs do
        unless ← g'.isAssigned do sepCore info cs S g'
      return
    catch _ => s.restore
  let S ← match ← S.get with
    | some S => pure S
    | none => do
      -- built on `g`: under a reduction the main goal is already assigned, and `Shared.new`
      -- elaborates its simp sets against the main goal
      let gs ← getGoals
      setGoals [g]
      let s ← try X86Proofs.Refine.Tactic.Shared.new #[] finally setGoals gs
      S.set (some s)
      pure s
  if ← fallback info cs S g then return
  throwError "sep: cannot prove{indentExpr (← g.getType)}"

/-- `sep`: a separation goal from the context's facts, by each registered model in turn (see the
module's doc). -/
syntax (name := sepTac) "sep" : tactic

elab_rules : tactic
  | `(tactic| sep) => do
    let g ← getMainGoal
    let t ← instantiateMVars (← g.getType)
    let S ← IO.mkRef none
    for info in ← models do
      unless ← info.covers t do continue
      let s ← saveState
      try
        g.withContext do sepCore info (← info.consts) S g
        replaceMainGoal []
        return
      catch _ => s.restore
    throwError "sep: no registered model proves{indentExpr t}"

/-- `sep_simp [lemmas] (at h)?`: loads after stores read through them with the registered models'
lemmas (`ModelInfo.simpLemmas`) and `lemmas`, each side goal by `decide` or `sep`. -/
syntax (name := sepSimp) "sep_simp" (" [" Lean.Parser.Tactic.simpLemma,* "]")?
  (Lean.Parser.Tactic.location)? : tactic

elab_rules : tactic
  | `(tactic| sep_simp $[[$ls,*]]? $[$loc]?) => do
    let mut lemmas : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[]
    for info in ← models do
      for n in info.simpLemmas do
        lemmas := lemmas.push (← `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident))
    lemmas := lemmas ++ (ls.map (·.getElems) |>.getD #[])
    evalTactic (← `(tactic| simp (disch := first | decide | sep) only [$lemmas,*] $[$loc]?))

end X86Proofs.Refine.Sep
