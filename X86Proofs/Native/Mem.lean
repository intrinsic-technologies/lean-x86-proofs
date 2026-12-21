import X86Proofs.Native
import X86Proofs.Refine.Lemma.NativeMem

/-!
# The native memory model: Lean's side

The native tactics `mem_load`, `mem_guard`, `mem_frame` (lemmas in
`Refine/Lemma/NativeMem.lean`) as a Lean tactic calls them:

- `NativeMem.Session.new` reads the goal's context once (the hypotheses as arrays, the kernel's
  services); `Session.call name target` runs a native tactic on a target in that context, without
  reading the context again (a normal form asks for hundreds of loads in one context);
  `Session.inContext` moves the session to another goal of the same proof (the next guard's).
- `Session.load? e`: `e = memLoad M a w` read through the stores of `M`: the value `v` and a proof
  of `e = v`. The goal given to the native library is the subtype `{ v // memLoad M a w = v }`:
  the library returns `⟨v, proof⟩`, a term whose two parts Lean reads off.
- `Session.guard? ty` (`LoadOk m a n`, `StoreOk code m a n p k`) and `Session.frame? ty`
  (`RamWriteFrame o M regions`): a proof of `ty`. A guard's proof carries its region hypothesis
  through the stores of its memory; the session keeps the carried region (`Carried`) and gives it
  to the next guard as a hypothesis, so that a block's guards in order each add the steps of the
  stores since the last one and share the rest (the proofs' total size is linear in the stores).
- `NativeMem.loadSimproc`: `load?` as a `simp` procedure on `memLoad`; the tactics
  `native_mem_load` (the goal's loads read), `native_mem_guard`, `native_mem_frame`.

An obligation a native tactic leaves (`RangeApart a n p k`: a store apart from its instruction
when no placement hypothesis gives it; `NativeMem.RegionsApart r l₁ s l₂`: two regions apart when no
hypothesis states it) is proved by the `close` given to the session (default: none, the call
fails).
-/

namespace X86Proofs.NativeMem

open Lean Meta Elab Tactic
open X86Proofs.Native (callChecked Services)

/-- A region carried to a later memory by a guard's proof (`Readable m s len` or
`Writable code m s len`, `m` the guard's memory): the hypothesis it comes from, the proof and its
type. The next guard's region is carried on from it, so that the guards of a block's stores each
add one step and share the rest. -/
structure Carried where
  base : FVarId
  proof : Expr
  type : Expr

/-- A goal's context as the native tactics read it. -/
structure Session where
  fvars : Array Expr
  types : Array Expr
  services : Services
  /-- Proves an obligation a native tactic leaves. -/
  close : MVarId → MetaM Bool := fun _ => pure false
  /-- Proofs given as further hypotheses (see `Session.new`). -/
  facts : Array Expr := #[]
  /-- The regions the guards proved so far carried (one per region hypothesis: the latest). -/
  carried : IO.Ref (Array Carried)

/-- The hypotheses of the current context, and the kernel's services in it. -/
private def readContext (facts : Array Expr) : MetaM (Array Expr × Array Expr × Services) := do
  let mut fvars := #[]
  let mut types := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    fvars := fvars.push d.toExpr
    types := types.push (← instantiateMVars d.type)
  for h in facts do
    fvars := fvars.push h
    types := types.push (← instantiateMVars (← inferType h))
  -- the kernel does not read a context whose types hold assigned metavariables
  let lctx ← instantiateLCtxMVars (← getLCtx)
  return (fvars, types, Services.of (← getEnv) lctx)

/-- The session of the current local context; `none` if the library does not load. `facts` are
proofs given to the native tactics as further hypotheses (a fact the caller has and the context
does not state: `n ≤ fc.bytes.length`, which `mem_guard` otherwise has the kernel count). -/
def Session.new (close : MVarId → MetaM Bool := fun _ => pure false) (facts : Array Expr := #[]) :
    MetaM (Option Session) := do
  unless ← X86Proofs.Refine.Rust.load do return none
  let (fvars, types, services) ← readContext facts
  return some { fvars, types, services, close, facts, carried := ← IO.mkRef #[] }

/-- The session in the current context (another goal of the same proof: the next guard's): the
context read again, the carried regions kept where their hypothesis is still in the context. -/
def Session.inContext (S : Session) : MetaM Session := do
  let (fvars, types, services) ← readContext S.facts
  let lctx ← getLCtx
  S.carried.modify (·.filter (lctx.contains ·.base))
  return { S with fvars, types, services }

/-- The native tactic `name` on `target`: a proof of it (the obligations proved by `S.close`). -/
def Session.call (S : Session) (name : String) (target : Expr) : MetaM (Option Expr) := do
  let carried ← S.carried.get
  match ← callChecked name target (S.fvars ++ carried.map (·.proof))
      (S.types ++ carried.map (·.type)) S.services with
  | .error msg =>
    trace[native] "{name}: {msg}"
    return none
  | .ok (term, obligations) =>
    let mut proof := term
    for o in obligations do
      let m ← mkFreshExprMVar o
      unless ← S.close m.mvarId! do
        trace[native] "{name}: an obligation not proved: {o}"
        if X86Proofs.Refine.Rust.timing then
          X86Proofs.Refine.Rust.debug s!"  native {name}: an obligation not proved: {(((← ppExpr o).pretty 200).take 300).toString}"
        return none
      proof := (mkApp proof (← instantiateMVars m)).headBeta
    if X86Proofs.Native.native.check.get (← getOptions) then
      Meta.check proof
      let ty ← inferType proof
      unless ← isDefEq ty target do
        throwError "native tactic `{name}`: its term proves{indentExpr ty}\nnot{indentExpr target}"
    return some proof

/-- `{ v : BitVec w // e = v }` for `e : BitVec w`. -/
def answerType (e w : Expr) : Expr :=
  let ty := mkApp (mkConst ``BitVec) w
  mkApp2 (mkConst ``Subtype [1]) ty (.lam `v ty (mkApp3 (mkConst ``Eq [1]) ty e (.bvar 0)) .default)

/-- `e = memLoad M a w` read through the stores of `M`: the value and a proof of `e = value`. -/
def Session.load? (S : Session) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  unless e.isAppOfArity ``X86Proofs.memLoad 5 do return none
  let some r ← S.call "mem_load" (answerType e e.appArg!) | return none
  let r := r.headBeta
  unless r.isAppOfArity ``Subtype.mk 4 do return none
  return some (r.getArg! 2, r.getArg! 3)

/-- The region a guard's proof carried to the guard's memory (`mem_guard`'s term: `loadOk`,
`storeOk`, `storeOk_placed`, under `loadOk_at` or `storeOk_at`): its proof and its type. -/
partial def carriedOf? (p : Expr) : Option (Expr × Expr) :=
  let a := p.getAppArgs
  let readable (m s len : Expr) := mkApp3 (mkConst ``X86Proofs.Refine.Readable) m s len
  let writable (c m s len : Expr) := mkApp4 (mkConst ``X86Proofs.Refine.Writable) c m s len
  if p.isAppOfArity ``X86Proofs.Refine.NativeMem.loadOk_at 6 then carriedOf? a[5]!
  else if p.isAppOfArity ``X86Proofs.Refine.NativeMem.storeOk_at 9 then carriedOf? a[8]!
  else if p.isAppOfArity ``X86Proofs.Refine.NativeMem.loadOk 12 then
    let h := a[8]!
    if h.isAppOfArity ``X86Proofs.Refine.NativeMem.writable_readable 5 then
      some (h.appArg!, writable (h.getArg! 0) a[0]! a[1]! a[7]!)
    else some (h, readable a[0]! a[1]! a[7]!)
  else if p.isAppOfArity ``X86Proofs.Refine.NativeMem.storeOk 16 then
    some (a[11]!, writable a[0]! a[1]! a[2]! a[8]!)
  else if p.isAppOfArity ``X86Proofs.Refine.NativeMem.storeOk_placed 22 then
    some (a[15]!, writable a[0]! a[1]! a[2]! a[8]!)
  else none

/-- The hypothesis a carried region's proof starts from (under `readable_store`, …). -/
partial def carriedBase? (h : Expr) : Option FVarId :=
  if h.isFVar then some h.fvarId!
  else if h.isAppOf ``X86Proofs.Refine.NativeMem.readable_store ||
      h.isAppOf ``X86Proofs.Refine.NativeMem.writable_store then carriedBase? h.appArg!
  else if h.isAppOf ``X86Proofs.Refine.NativeMem.readable_frame ||
      h.isAppOf ``X86Proofs.Refine.NativeMem.writable_frame then carriedBase? h.appFn!.appArg!
  else none

/-- A proof of the guard `ty` (`LoadOk m a n`, `StoreOk code m a n p k`). The region its proof
carried to the guard's memory is kept for the guards after it. -/
def Session.guard? (S : Session) (ty : Expr) : MetaM (Option Expr) := do
  let some p ← S.call "mem_guard" ty | return none
  if let some (h, hty) := carriedOf? p then
    let known ← S.carried.get
    -- a region is carried from a hypothesis, or on from an earlier guard's
    let base? := carriedBase? h <|> (known.find? (·.proof == h)).map (·.base)
    if let some base := base? then
      unless h.isFVar do
        let same (c : Carried) := c.base == base && c.type.getAppFn == hty.getAppFn
        S.carried.set ((known.filter (!same ·)).push { base, proof := h, type := hty })
  return some p

/-- A proof of the frame `ty` (`RamWriteFrame o M regions`). -/
def Session.frame? (S : Session) (ty : Expr) : MetaM (Option Expr) := S.call "mem_frame" ty

/-- `load?` as a `simp` procedure: a load after stores is the value it reads. -/
def loadSimproc (S : Session) : Simp.Simproc := fun e => do
  let some (v, p) ← S.load? e | return .continue
  return .visit { expr := v, proof? := p }

/-- The pattern of a load: the keys `loadSimproc` is registered under. -/
simproc_decl loadKeys (X86Proofs.memLoad _ _ _) := fun _ => return .continue

/-- A `simp` run with `loadSimproc` alone, on `e`. -/
def readLoads (S : Session) (e : Expr) : MetaM Simp.Result := do
  let some keys ← Simp.getSimprocDeclKeys? ``loadKeys | throwError "readLoads"
  let procs := ({} : Simp.Simprocs).addCore keys ``loadKeys false (.inl (loadSimproc S))
  let ctx ← Simp.mkContext (config := { failIfUnchanged := false })
  return (← Meta.simp e ctx (simprocs := #[procs])).1

/-- Closes an obligation the native tactics leave, for the tactics below: an assumption, else
`RegionsApart` unfolded and `omega`. -/
def closeObligation (m : MVarId) : MetaM Bool := do
  let s ← saveState
  try
    m.assumption
    return true
  catch _ => s.restore
  try
    let m ← m.withContext do
      m.change (← whnfR (← m.getType))
    if let some m ← m.falseOrByContra then
      m.withContext do Lean.Elab.Tactic.Omega.omega (← getLocalHyps).toList m
    return true
  catch _ =>
    s.restore
    return false

/-- `native_mem_load`: every load of the goal read through its stores. An obligation (two regions
apart, when no hypothesis states it) is tried by `assumption` and `omega`. -/
elab "native_mem_load" : tactic => withMainContext do
  X86Proofs.Refine.Rust.requireLoaded "native_mem_load"
  let some S ← Session.new closeObligation | throwError "native_mem_load: the library does not load"
  let g ← getMainGoal
  let r ← readLoads S (← instantiateMVars (← g.getType))
  replaceMainGoal [← applySimpResultToTarget g (← g.getType) r]

/-- `native_mem_guard`: the goal, a load's or a store's guard, inside a region of the context. An
obligation is tried by `assumption` and `omega`. -/
elab "native_mem_guard" : tactic => withMainContext do
  X86Proofs.Refine.Rust.requireLoaded "native_mem_guard"
  let some S ← Session.new closeObligation | throwError "native_mem_guard: the library does not load"
  let g ← getMainGoal
  let some p ← S.guard? (← instantiateMVars (← g.getType))
    | throwError "native_mem_guard failed (set_option trace.native true)"
  g.assign p
  replaceMainGoal []

/-- `native_mem_guards`: every goal, a guard, in one session: each guard's region is carried on
from the guard before it. -/
elab "native_mem_guards" : tactic => do
  let gs ← getGoals
  let some g0 := gs.head? | return
  X86Proofs.Refine.Rust.requireLoaded "native_mem_guards"
  let some S0 ← g0.withContext Session.new | throwError "native_mem_guards: the library does not load"
  for g in gs do
    g.withContext do
      let S ← S0.inContext
      let some p ← S.guard? (← instantiateMVars (← g.getType))
        | throwError "native_mem_guards failed (set_option trace.native true)"
      g.assign p
  setGoals []

/-- `native_mem_frame`: the goal `RamWriteFrame o M regions`, by the frame of the memory under the
stores of `M`. -/
elab "native_mem_frame" : tactic => withMainContext do
  X86Proofs.Refine.Rust.requireLoaded "native_mem_frame"
  let some S ← Session.new | throwError "native_mem_frame: the library does not load"
  let g ← getMainGoal
  let some p ← S.frame? (← instantiateMVars (← g.getType))
    | throwError "native_mem_frame failed (set_option trace.native true)"
  g.assign p
  replaceMainGoal []

end X86Proofs.NativeMem
