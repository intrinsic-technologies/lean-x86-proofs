import X86Proofs.Refine.Sep.Core
import X86Proofs.Core.Operand

/-!
# Separation facts by reflection: reading a goal and its context

`reflect? info g` proves a separation goal `g` of a memory model (`ModelInfo`: the model's
predicates by their heads, how a fact on one memory holds on a later one) by `check_sound`
(`Refine/Sep/Core.lean`):

- **the goal** read as a `Goal`: `rd`, `wr`, `ap` at literal lengths, `a.toNat + n ≤ limit`, or
  two 64-bit addresses equal; each address a sum or difference of an atom and literals (`x + 8`,
  `x - 16 + 4`), or a literal, atoms numbered as they come (two atoms are one if they are equal at
  reducible transparency);
- **the facts**: the context's `rd`, `wr`, `ap` and `inj` hypotheses at literal lengths, on the
  goal's memory or one before it, carried to it (`ModelInfo.liftStore` through a store `memStore p b
  v`, `ModelInfo.link?` through a hypothesis relating two memories: a call's write frame on the
  bare machine, an equation of address spaces on a LinuxUser process), and the model's facts that
  hold of every memory (`diff`, `inj` on the bare machine);
- **the witnesses**: the fewest facts `check` needs (none, one, or `inj` and one range), found by
  running `check` on them, so that the proof term holds only those;
- **the proof**: `check_sound` applied to the facts' proofs and `Eq.refl true`, which the kernel
  checks by evaluating `check` on the literals.

**The registry.** A model is registered by `@[sep_model]` on its `ModelInfo`; `sep` and `sep_simp`
(`Refine/Sep/Tactic.lean`) try every registered model. A project's own predicates join by
`@[sep_derive]` on a `Derive`, which reads a hypothesis as facts of a model (an object a function
owns as readable bytes, writable bytes, and a range on which memory is injective). What the checker
computes with (`wrReadable`, `limit`) is read off the `Model` itself (`ModelInfo.consts`).
-/

namespace X86Proofs.Refine.Sep

open Lean Meta

/-- The kinds of facts a memory carries. -/
inductive Kind where
  | rd | wr | ap | inj | injOn
  deriving BEq, Inhabited

/-- The empty code map `[] : List (BitVec 64 × UInt8)`, for goals that name no code. -/
def codeMapNil : Expr :=
  mkApp (mkConst ``List.nil [Level.zero])
    (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkApp (mkConst ``BitVec) (mkRawNatLit 64))
      (mkConst ``UInt8))

/-- A model's facts as they appear in a context. -/
structure ModelInfo where
  /-- The `Model` constant. -/
  model : Name
  /-- The heads of `rd m a n`, `wr code m a n`, `ap m a n b k` (`ap a n b k` if not `apMem`). -/
  rd : Name
  wr : Name
  ap : Name
  apMem : Bool
  /-- `diff m` and `inj m` hold of every memory, by `True.intro`. -/
  diffAuto : Bool
  injAuto : Bool
  /-- The memory `m` of a hypothesis that states `inj m`. -/
  injHyp? : Expr → MetaM (Option Expr) := fun _ => pure none
  /-- A fact of a kind on memory `p` (its proof), as one on `memStore p b v`. -/
  liftStore : Kind → Expr → Expr → Expr → MetaM Expr
  /-- A hypothesis (type, proof) relating two memories: the later one, the earlier one, and a
  fact of a kind on the earlier one as one on the later one. -/
  link? : Expr → Expr → MetaM (Option (Expr × Expr × (Kind → Expr → MetaM Expr))) :=
    fun _ _ => pure none
  /-- Goals `sep` reduces to others: lemmas whose conclusion is such a goal and whose hypotheses
  are the model's goals (a load's guard from readable bytes). -/
  reductions : List Name := []
  /-- The lemmas `sep_simp` reads loads after stores with, their side goals by `sep`. -/
  simpLemmas : Array Name := #[]
  /-- A memory and a code, for goals that name none. -/
  defaultMem : MetaM Expr
  defaultCode : MetaM Expr := pure codeMapNil

/-- What the checker computes with, read off the `Model`: `wrReadable`, `limit`, `apLimit`. -/
structure Consts where
  wrReadable : Bool
  limit : Nat
  apLimit : Nat

/-- A project's reading of a hypothesis (type, proof) as facts of a model (type, proof). -/
def Derive := Expr → Expr → MetaM (Array (Expr × Expr))

/-! ## The registry -/

/-- The registered models (`@[sep_model]`) and readings (`@[sep_derive]`), by name. -/
initialize sepModelExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push, addImportedFn := fun as => as.foldl (· ++ ·) #[] }

initialize sepDeriveExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push, addImportedFn := fun as => as.foldl (· ++ ·) #[] }

initialize
  registerBuiltinAttribute {
    name := `sep_model
    descr := "a `ModelInfo` that `sep` and `sep_simp` try"
    add := fun decl _ _ => modifyEnv (sepModelExt.addEntry · decl) }
  registerBuiltinAttribute {
    name := `sep_derive
    descr := "a `Derive` whose facts `sep` reads with the context's"
    add := fun decl _ _ => modifyEnv (sepDeriveExt.addEntry · decl) }

private unsafe def evalModelInfoImpl (n : Name) : MetaM ModelInfo :=
  evalConstCheck ModelInfo ``ModelInfo n

@[implemented_by evalModelInfoImpl]
private opaque evalModelInfo (n : Name) : MetaM ModelInfo

private unsafe def evalDeriveImpl (n : Name) : MetaM Derive :=
  evalConstCheck Derive ``Derive n

@[implemented_by evalDeriveImpl]
private opaque evalDerive (n : Name) : MetaM Derive

/-- The registered models, in the order they were registered (one that cannot be evaluated, such as
a declaration with an error, left out). -/
def models : MetaM (Array ModelInfo) := do
  (sepModelExt.getState (← getEnv)).filterMapM fun n =>
    try some <$> evalModelInfo n catch _ => pure none

/-- The registered readings of a project's predicates (as `models`). -/
def derives : MetaM (Array Derive) := do
  (sepDeriveExt.getState (← getEnv)).filterMapM fun n =>
    try some <$> evalDerive n catch _ => pure none

/-! ## Terms -/

instance : ToExpr Addr where
  toExpr := go
  toTypeExpr := mkConst ``Addr
where go : Addr → Expr
  | .var i => mkApp (mkConst ``Addr.var) (mkRawNatLit i)
  | .add a c => mkApp2 (mkConst ``Addr.add) (go a) (mkRawNatLit c)
  | .sub a c => mkApp2 (mkConst ``Addr.sub) (go a) (mkRawNatLit c)
  | .lit c => mkApp (mkConst ``Addr.lit) (mkRawNatLit c)

def rngE (r : Rng) : Expr := mkApp2 (mkConst ``Rng.mk) (toExpr r.a) (mkRawNatLit r.n)

def factE : Fact → Expr
  | .rd r => mkApp (mkConst ``Fact.rd) (rngE r)
  | .wr r => mkApp (mkConst ``Fact.wr) (rngE r)
  | .ap r s => mkApp2 (mkConst ``Fact.ap) (rngE r) (rngE s)
  | .diff => mkConst ``Fact.diff
  | .inj => mkConst ``Fact.inj
  | .injOn r => mkApp (mkConst ``Fact.injOn) (rngE r)

def goalE : Goal → Expr
  | .rd r => mkApp (mkConst ``Goal.rd) (rngE r)
  | .wr r => mkApp (mkConst ``Goal.wr) (rngE r)
  | .ap r s => mkApp2 (mkConst ``Goal.ap) (rngE r) (rngE s)
  | .bnd r => mkApp (mkConst ``Goal.bnd) (rngE r)
  | .eq a b => mkApp2 (mkConst ``Goal.eq) (toExpr a) (toExpr b)

/-! ## Reading -/

/-- The atoms read so far. -/
abbrev RM := StateRefT (Array Expr) MetaM

def atom (e : Expr) : RM Nat := do
  let as ← get
  for h : i in [:as.size] do
    if as[i] == e then return i
  for h : i in [:as.size] do
    if ← withReducible (isDefEq as[i] e) then return i
  modify (·.push e)
  return as.size

/-- The value of a 64-bit literal: `OfNat.ofNat k` at `BitVec 64` (or a type that unfolds to it at
reducible transparency) or `BitVec.ofNat 64 k`, `k` a closed number. Read off the term, never
evaluated: a closed address may be a load from a whole image. -/
def bvLit? (e : Expr) : MetaM (Option Nat) := do
  let e ← instantiateMVars e
  if e.hasFVar || e.hasMVar then return none
  if let some ⟨64, v⟩ ← getBitVecValue? e then return some v.toNat
  match_expr e with
  | OfNat.ofNat ty k _ =>
    let ty ← whnfR ty
    unless ty.isAppOfArity ``BitVec 1 && (← evalNat ty.appArg!) == some 64 do return none
    return (← evalNat k).map (· % 2 ^ 64)
  | BitVec.ofNat w k =>
    unless (← evalNat w) == some 64 do return none
    return (← evalNat k).map (· % 2 ^ 64)
  | _ => return none

/-- Whether `inst` is the standard instance of the heterogeneous operation `cls` (`HAdd` or
`HSub`) at 64-bit vectors, `ofCls` (`instHAdd`, `instHSub`) of `op` (`BitVec.instAdd`, …). -/
def isBvOp (cls ofCls op : Name) (inst : Expr) : MetaM Bool := do
  let bv := mkApp (mkConst ``BitVec) (mkRawNatLit 64)
  let std := mkApp2 (mkConst ofCls [Level.zero]) bv (mkApp (mkConst op) (mkRawNatLit 64))
  let ty ← inferType inst
  unless ty.isAppOfArity cls 3 do return false
  isDefEq inst std

/-- An address as an atom plus or minus literals, or a literal: a sum or difference only by the
standard operations on 64-bit vectors (`isBvOp`), another an atom. -/
partial def reifyAddr (e : Expr) : RM Addr := do
  let e ← instantiateMVars e
  match_expr e with
  | HAdd.hAdd _ _ _ inst x c =>
    if let some k ← bvLit? c then
      if ← isBvOp ``HAdd ``instHAdd ``BitVec.instAdd inst then return .add (← reifyAddr x) k
  | HSub.hSub _ _ _ inst x c =>
    if let some k ← bvLit? c then
      if ← isBvOp ``HSub ``instHSub ``BitVec.instSub inst then return .sub (← reifyAddr x) k
  | _ => pure ()
  if let some k ← bvLit? e then return .lit k
  return .var (← atom e)

/-- The value of a closed natural number: arithmetic on literals (`64 / 8`, `evalNat`), or a
constant whose definition is one (`Memory.userLimit`, unfolded once and its value computed). No
other term is evaluated. -/
def natLit? (e : Expr) : MetaM (Option Nat) := do
  let e ← instantiateMVars e
  if let some k ← evalNat e then return some k
  if e.isConst then
    if let some e' ← unfoldDefinition? e then
      if let some k ← evalNat e' then return some k
      if let .lit (.natVal k) ← whnfD e' then return some k
  return none

/-- `wrReadable`, `limit` and `apLimit` of the model, as the kernel computes them. -/
def ModelInfo.consts (info : ModelInfo) : MetaM Consts := do
  let M := mkConst info.model
  let num (f : Name) : MetaM Nat := do
    let e ← whnfD (mkApp (mkConst f) M)
    match ← natLit? e, e with
    | some k, _ => return k
    | none, .lit (.natVal k) => return k
    | _, _ => throwError "sep: {f} of {info.model} is not a literal"
  let wr ← whnfD (mkApp (mkConst ``Model.wrReadable) M)
  return { wrReadable := wr.isConstOf ``Bool.true, limit := ← num ``Model.limit,
           apLimit := ← num ``Model.apLimit }

def reifyRng (a n : Expr) : RM (Option Rng) := do
  let some k ← natLit? n | return none
  return some ⟨← reifyAddr a, k⟩

/-- A read goal: what it states, its memory and its code, if any. -/
structure GoalOf where
  goal : Goal
  mem : Option Expr
  code : Option Expr

/-- The goal `t` as a `Goal`, if it is one of the model's. -/
def readGoal (info : ModelInfo) (limit : Nat) (t : Expr) : RM (Option GoalOf) := do
  let t ← instantiateMVars t
  let args := t.getAppArgs
  let some c := t.getAppFn.constName? | return none
  if c == info.rd && args.size == 3 then
    let some r ← reifyRng args[1]! args[2]! | return none
    return some ⟨.rd r, some args[0]!, none⟩
  if c == info.wr && args.size == 4 then
    let some r ← reifyRng args[2]! args[3]! | return none
    -- a code left open (a reduction's, `Accessible .Memory_Write` from `Writable`): the witness's
    let code := if args[0]!.isMVar then none else some args[0]!
    return some ⟨.wr r, some args[1]!, code⟩
  if c == info.ap && info.apMem && args.size == 5 then
    let some r ← reifyRng args[1]! args[2]! | return none
    let some s ← reifyRng args[3]! args[4]! | return none
    return some ⟨.ap r s, some args[0]!, none⟩
  if c == info.ap && !info.apMem && args.size == 4 then
    let some r ← reifyRng args[0]! args[1]! | return none
    let some s ← reifyRng args[2]! args[3]! | return none
    return some ⟨.ap r s, none, none⟩
  match_expr t with
  | LE.le _ _ l r =>
    unless (← natLit? r) == some limit do return none
    let_expr HAdd.hAdd _ _ _ _ x n := l | return none
    let_expr BitVec.toNat _ a := x | return none
    let some r ← reifyRng a n | return none
    return some ⟨.bnd r, none, none⟩
  | Eq ty a b =>
    let ty ← whnfR ty
    unless ty.isAppOfArity ``BitVec 1 do return none
    unless (← natLit? ty.appArg!) == some 64 do return none
    return some ⟨.eq (← reifyAddr a) (← reifyAddr b), none, none⟩
  | _ => return none

/-- A hypothesis read as a fact: the fact, its kind, its memory (none if the fact names none) and
code, and its proof. -/
structure Hyp where
  fact : Fact
  kind : Kind
  mem : Option Expr
  code : Option Expr
  pf : Expr

/-- The hypothesis `h : t` as a fact, if it is one of the model's. -/
def readHyp (info : ModelInfo) (t h : Expr) : RM (Option Hyp) := do
  let args := t.getAppArgs
  let some c := t.getAppFn.constName? | return none
  if c == info.rd && args.size == 3 then
    let some r ← reifyRng args[1]! args[2]! | return none
    return some ⟨.rd r, .rd, some args[0]!, none, h⟩
  if c == info.wr && args.size == 4 then
    let some r ← reifyRng args[2]! args[3]! | return none
    return some ⟨.wr r, .wr, some args[1]!, some args[0]!, h⟩
  if c == info.ap && info.apMem && args.size == 5 then
    let some r ← reifyRng args[1]! args[2]! | return none
    let some s ← reifyRng args[3]! args[4]! | return none
    return some ⟨.ap r s, .ap, some args[0]!, none, h⟩
  if c == info.ap && !info.apMem && args.size == 4 then
    let some r ← reifyRng args[0]! args[1]! | return none
    let some s ← reifyRng args[2]! args[3]! | return none
    return some ⟨.ap r s, .ap, none, none, h⟩
  if let some m ← info.injHyp? t then
    return some ⟨.inj, .inj, some m, none, h⟩
  -- `M.injOn m o len`, as a project states it (`ModelInfo.derive`)
  if c == ``Model.injOn && args.size == 4 && args[0]!.isConstOf info.model then
    let some r ← reifyRng args[2]! args[3]! | return none
    return some ⟨.injOn r, .injOn, some args[1]!, none, h⟩
  return none

/-- The context's hypotheses, with the facts the registered `Derive`s give of them: type and
proof. A `Derive` is not trusted: a fact whose proof does not type-check (`Meta.check`, every
argument of every application) or is not of the type it claims is left out, so that `sep` fails on
it rather than the kernel on its proof. -/
def contextFacts : MetaM (Array (Expr × Expr)) := do
  let ds ← derives
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    out := out.push (t, d.toExpr)
    for f in ds do
      for (ft, fp) in ← f t d.toExpr do
        let ok ← try
            Meta.check fp
            isDefEq (← inferType fp) ft
          catch _ => pure false
        if ok then out := out.push (ft, fp)
  return out

/-- The model's facts that hold of every memory. -/
def autoHyps (info : ModelInfo) : Array Hyp := Id.run do
  let mut out := #[]
  if info.diffAuto then out := out.push ⟨.diff, .ap, none, none, mkConst ``True.intro⟩
  if info.injAuto then out := out.push ⟨.inj, .inj, none, none, mkConst ``True.intro⟩
  return out

/-- The model's hypotheses in context, with the facts that hold of every memory. -/
def readHyps (info : ModelInfo) : RM (Array Hyp) := do
  let mut out := autoHyps info
  for (t, h) in ← contextFacts do
    if let some h ← readHyp info t h then out := out.push h
  return out

/-- How a fact on an earlier memory holds on a later one. -/
abbrev Lift := Kind → Expr → MetaM Expr

/-- The memories before `m` (through stores and the model's links), each with how a fact on it
holds on `m`; `m` itself first. -/
def ancestors (info : ModelInfo) (m : Expr) : MetaM (Array (Expr × Lift)) := do
  let mut links := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some l ← info.link? (← instantiateMVars d.type) d.toExpr then links := links.push l
  let mut out : Array (Expr × Lift) := #[]
  let mut queue : Array (Expr × Lift) := #[(← instantiateMVars m, fun _ h => pure h)]
  let mut seen : Std.HashSet Expr := {}
  let mut n := 0
  while h : n < queue.size do
    let (x, lift) := queue[n]
    n := n + 1
    if seen.contains x then continue
    seen := seen.insert x
    out := out.push (x, lift)
    if x.isAppOfArity ``X86Proofs.memStore 6 then
      let p := x.getArg! 2
      let b := x.getArg! 3
      let v := x.getArg! 5
      queue := queue.push (p, fun k h => do lift k (← info.liftStore k h b v))
    for (child, parent, l) in links do
      if child == x then queue := queue.push (parent, fun k h => do lift k (← l k h))
  return out

/-- The hypotheses usable for a goal on memory `m` (`m` none: as they are) and code `code`, carried
to `m`. -/
def usable (info : ModelInfo) (m code : Option Expr) (hs : Array Hyp) :
    MetaM (Array (Hyp × Option Lift)) := do
  let mut hs := hs
  if let some c := code then
    hs ← hs.filterM fun h => match h.code with
      | some hc => pure (hc == c) <||> withReducible (isDefEq hc c)
      | none => pure true
  let some m := m | return hs.map (·, none)
  let anc ← ancestors info m
  let mut out := #[]
  for h in hs do
    match h.mem with
    | none => out := out.push (h, none)
    | some hm =>
      if let some (_, l) := anc.find? (·.1 == hm) then out := out.push (h, some l)
  return out

/-! ## The atoms a proof names

The atoms of the goal and of the witnesses alone, renumbered from 0, so that the proof term names
no address of a fact it does not use. -/

def Addr.vars : Addr → Array Nat → Array Nat
  | .var i, acc => if acc.contains i then acc else acc.push i
  | .add a _, acc | .sub a _, acc => a.vars acc
  | .lit _, acc => acc

def Addr.renum (f : Nat → Nat) : Addr → Addr
  | .var i => .var (f i)
  | .add a c => .add (a.renum f) c
  | .sub a c => .sub (a.renum f) c
  | .lit c => .lit c

def Rng.renum (f : Nat → Nat) (r : Rng) : Rng := ⟨r.a.renum f, r.n⟩

def Fact.vars : Fact → Array Nat → Array Nat
  | .rd r, acc | .wr r, acc | .injOn r, acc => r.a.vars acc
  | .ap r s, acc => s.a.vars (r.a.vars acc)
  | .diff, acc | .inj, acc => acc

def Fact.renum (f : Nat → Nat) : Fact → Fact
  | .rd r => .rd (r.renum f)
  | .wr r => .wr (r.renum f)
  | .ap r s => .ap (r.renum f) (s.renum f)
  | .injOn r => .injOn (r.renum f)
  | .diff => .diff
  | .inj => .inj

def Goal.vars : Goal → Array Nat → Array Nat
  | .rd r, acc | .wr r, acc | .bnd r, acc => r.a.vars acc
  | .ap r s, acc => s.a.vars (r.a.vars acc)
  | .eq a b, acc => b.vars (a.vars acc)

def Goal.renum (f : Nat → Nat) : Goal → Goal
  | .rd r => .rd (r.renum f)
  | .wr r => .wr (r.renum f)
  | .bnd r => .bnd (r.renum f)
  | .ap r s => .ap (r.renum f) (s.renum f)
  | .eq a b => .eq (a.renum f) (b.renum f)

/-- The fewest of `hs` that `check` needs for `g`: none, one, or two (`inj` and a range). -/
def witnesses (wrReadable : Bool) (hs : Array (Hyp × Option Lift)) (g : Goal) :
    Option (Array (Hyp × Option Lift)) := Id.run do
  if check wrReadable [] g then return some #[]
  for h in hs do
    if check wrReadable [h.1.fact] g then return some #[h]
  let .ap .. := g | return none
  for i in hs do
    unless i.1.fact.isInj do continue
    for c in hs do
      if c.1.fact.cov?.isNone then continue
      if i.2.isNone && c.2.isNone && i.1.mem.isSome && c.1.mem.isSome && i.1.mem != c.1.mem then
        continue
      if check wrReadable [i.1.fact, c.1.fact] g then return some #[i, c]
  return none

/-- `g` by reflection, if the checker decides it from the context (from the model's facts that hold
of every memory alone, if not `context`). At default transparency, as `simp` calls its discharger
at reducible transparency, at which a literal behind a definition (`Memory.userLimit`) is not
one. -/
def reflect? (info : ModelInfo) (g : MVarId) (context := true) : MetaM Bool :=
    withDefault <| g.withContext do
  let cs ← info.consts
  let t ← instantiateMVars (← g.getType)
  -- no metavariable but a writable goal's code (`readGoal`)
  let open? := t.isAppOfArity info.wr 4 && t.getAppArgs[0]!.isMVar
  if (if open? then (t.getAppArgs.extract 1 4).any (·.hasExprMVar) else t.hasExprMVar) then
    return false
  let act : RM (Option (GoalOf × Array (Hyp × Option Lift))) := do
    let some gl ← readGoal info cs.limit t | return none
    -- what needs no hypothesis (two offsets of one base, on the bare machine) reads no context
    if let some ws := witnesses cs.wrReadable ((autoHyps info).map (·, none)) gl.goal then
      return some (gl, ws)
    unless context do return none
    let hs ← readHyps info
    let hs ← usable info gl.mem gl.code hs
    let some ws := witnesses cs.wrReadable hs gl.goal | return none
    return some (gl, ws)
  let (some (gl, ws), atoms) ← act.run #[] | return false
  -- the memory and code the facts are stated of
  let mem ← match gl.mem with
    | some m => pure m
    | none => match ws.findSome? (·.1.mem) with
      | some m => pure m
      | none => info.defaultMem
  let code ← match gl.code with
    | some c => pure c
    | none => match ws.findSome? (·.1.code) with
      | some c => pure c
      | none => info.defaultCode
  let M := mkConst info.model
  -- only the atoms the goal and the witnesses name, renumbered in that order
  let used := ws.foldl (fun acc h => h.1.fact.vars acc) (gl.goal.vars #[])
  let renum (i : Nat) : Nat := (used.idxOf? i).getD 0
  let ws := ws.map fun (h, l) => ({ h with fact := h.fact.renum renum }, l)
  let gl := { gl with goal := gl.goal.renum renum }
  let env ← mkListLit (← mkAppM ``BitVec #[mkRawNatLit 64]) (used.toList.map (atoms[·]!))
  let mut allPf := mkConst ``True.intro
  let mut rest := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Fact)
  for (h, lift?) in ws.reverse do
    let f := factE h.fact
    let pf ← match lift? with
      | some l => l h.kind h.pf
      | none => pure h.pf
    let A := mkAppN (mkConst ``Fact.denote) #[M, code, mem, env, f]
    -- the witness is the fact it was read as (a misread hypothesis fails here, not in the kernel)
    unless ← isDefEq (← inferType pf) A do return false
    let B := mkAppN (mkConst ``Fact.All) #[M, code, mem, env, rest]
    allPf := mkAppN (mkConst ``And.intro) #[A, B, pf, allPf]
    rest := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Fact) f rest
  let gE := goalE gl.goal
  let pf := mkAppN (mkConst ``check_sound)
    #[M, code, mem, env, rest, gE, allPf, ← mkEqRefl (mkConst ``Bool.true)]
  let gty := mkAppN (mkConst ``Goal.denote) #[M, code, mem, env, gE]
  unless ← withDefault (isDefEq gty t) do return false
  g.assign (← mkExpectedTypeHint pf t)
  return true

end X86Proofs.Refine.Sep
