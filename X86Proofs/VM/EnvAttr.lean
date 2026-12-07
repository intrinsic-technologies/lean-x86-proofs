import X86Proofs.VM.Env
import X86Proofs.VM.Registry

/-!
# `@[vm_env "f"]`: a fragment, checked at elaboration

A registered theorem about `f` assumes the rest of the image through a fragment `Γ`
(`VM/Env.lean`): its binders
`(hlinked : Γ.Linked π img.code) (henv : Γ.Holds img π)`, and no binder about another function
(`@[vm_spec]` refuses one, `VM/Registry.lean`). `Γ` is a declaration tagged `@[vm_env "f"]`, which
records it (`EnvRecord`, `envExt`: its shape and sources, evaluated) and checks, at elaboration:

- **Each callee's `source`** is a contract registered `@[vm_spec "g"]` for the callee's `g`, and
  its spec is the callee's. Its contract is the proposition the fragment assumes and the binary's
  `M.Specs` supplies with the source itself: `Satisfies` for a callee without `calls` (a
  `SatisfiesK` source is refused, whatever its kernel relation: register its `Satisfies`
  corollary, e.g. by `SatisfiesK.satisfies_of_empty`), `SatisfiesCalls` for one with `calls`. The
  two specs are compared (`isDefEq`, default transparency) at two
  placements of one image, which share their symbols and differ in their base, as a callee's and
  the theorem's do: the conclusion `Satisfies img "g" S` of the contract instantiated at the image
  `img` and the placement `⟨b₁, s⟩` (its entry hypothesis's, else its one `Placement` binder),
  against `spec img ⟨b₂, s⟩`, for fresh `img`, `s`, `b₁`, `b₂`. A spec that reads its placement's
  `base` fails, with its own error. For a callee with `calls`, the comparison uses its effective
  proposition and the whole conclusion `SatisfiesCalls img "g" S` of its source. A weaker
  assumption names a registered corollary.
- **The shape** (`VmEnvironmentFragment.shape`: callees' symbols and signatures, slots, constants)
  is the one of `f`'s frozen fragment, when the environment has one: a declaration tagged
  `@[vm_env "f" frozen]`, the fragment of `f`'s code (R5 writes it beside a frozen lift, its
  callees' specs placeholders, no sources, no callee ranked).
- **Ranked callees** (plan R10, `Callee.ranked`). A source may be a **ranked step**, a contract
  concluding `Satisfies img "g" (S.atRank rank n)` for its binder `n` (`FnSpec.atRank`): its spec
  is then `S`, which the callee's must be, ranked or not; and a ranked callee's `rank` must be the
  step's `rank`, compared as the specs are. A ranked callee's source may also be a whole contract
  (`Satisfies.below` gives it below every rank, whatever the rank). The steps of a recursive group
  name one another, so one of them names a step declared after it: a ranked callee's source that
  is not declared yet (written `` `Full.name ``) is not checked here; the binary's `M.Specs`, which
  closes the group (`VM/EnvAt.lean`), checks that the steps fit together.

Errors name the fragment's callee and say why. `@[vm_spec]` reads a fragment binder's record here
(`linked`, `env`), so the registry carries each theorem's fragment with its sources.
-/

namespace X86Proofs.VM.Registry

open Lean Meta Elab

/-- `@[vm_env "f"]`: a fragment theorems about `f` assume (checked); `@[vm_env "f" frozen]`: the
fragment of `f`'s code, which theorems' fragments' shapes must be. -/
syntax (name := vm_env) "vm_env" ppSpace str (ppSpace &"frozen")? : attr

open Lean.Elab.ConfigEval

private ensure_eval_expr_instance EnvShape

/-- Read the shape and flags from the fragment's closed projections. -/
def evalEnv (σ Γ : Expr) : MetaM (EnvShape × List (Option Name) × List Bool × List Bool) := do
  let field (n : Name) := mkApp2 (mkConst n) σ Γ
  return (← EvalExpr.evalExpr (field ``VmEnvironmentFragment.shape),
    ← EvalExpr.evalExpr (field ``VmEnvironmentFragment.sources),
    ← EvalExpr.evalExpr (field ``VmEnvironmentFragment.ranks),
    ← EvalExpr.evalExpr (field ``VmEnvironmentFragment.calls))

/-- Compatibility name for the original fragment reader. -/
abbrev evalEnvUnsafe := evalEnv

/-- A fragment's record from its shape, sources and ranked callees. -/
def EnvRecord.ofShape (decl : Name) (f : String) (frozen : Bool) (sh : EnvShape)
    (sources : List (Option Name)) (ranks calls : List Bool) : EnvRecord where
  decl := decl
  fn := f
  frozen := frozen
  callees := (sh.callees.zip (sources.zip (ranks.zip calls))).map fun (c, s, r, k) =>
    ⟨c.name, c.sig.args, c.sig.ret, s, r, k⟩
  slots := sh.slots.map fun s => (s.sym, s.target)
  constants := sh.constants.map fun d => (d.sym, d.bytes.map UInt8.toNat)

/-- The callees of a fragment as expressions: `Γ.callees` reduced (default transparency) to a
literal list. -/
partial def calleeExprs (σ Γ : Expr) : MetaM (Array Expr) :=
  go (mkApp2 (mkConst ``VmEnvironmentFragment.callees) σ Γ) #[]
where
  /-- The rest of the list `e`, after `acc`. -/
  go (e : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
    let e ← whnfD e
    match e.getAppFnArgs with
    | (``List.cons, #[_, c, rest]) => go rest (acc.push c)
    | (``List.nil, _) => return acc
    | _ => throwError "@[vm_env]: the callees do not reduce to a literal list:{indentExpr e}"

/-- The spec of the registered contract `src` of `g`, at the image `img` and the placement `π`:
the conclusion `Satisfies img "g" S` (or `SatisfiesK img K "g" S`) of `src`, its image binder
`img`, its placement `π` (its entry hypothesis's for `g`, else its one `Placement` binder); for a
ranked step, concluding `Satisfies img "g" (S.atRank rank n)`, `S` and its `rank`. For
`SatisfiesCalls`, return the full proposition consumed by a callee's `calls` field. -/
def sourceSpecAt (f g : String) (src : Name) (img π : Expr) : MetaM (Expr × Option Expr) := do
  let info ← getConstInfo src
  let ty := info.instantiateTypeLevelParams (← info.levelParams.mapM fun _ => mkFreshLevelMVar)
  let (xs, _, body) ← forallMetaTelescope ty
  let some (_, kind, S, _) := contract? body
    | throwError "@[vm_env \"{f}\"]: callee `{g}`: its source `{src}` is not a contract"
  let args := body.getAppArgs
  let imgArg := args[args.size - (if kind == "SatisfiesK" then 4 else 3)]!
  unless ← isDefEq imgArg img do
    throwError "@[vm_env \"{f}\"]: callee `{g}`: its source `{src}` is a contract in\
      {indentExpr imgArg}\nnot in an image of the fragment's memory"
  let mut placed := false
  for x in xs do
    let t ← instantiateMVars (← inferType x)
    if let some (h, _) := entry? t then
      if h == g then
        if let some (_, _, rhs) := t.eq? then
          if let some e := rhs.getAppArgs.back? then
            if e.isAppOf ``Entry.mk then
              placed ← isDefEq e.getAppArgs.back! π
  unless placed do
    let ps ← xs.filterM fun x => return (← instantiateMVars (← inferType x)).isConstOf ``Placement
    match ps with
    | #[p] => placed ← isDefEq p π
    | _ => pure ()
  unless placed do
    throwError "@[vm_env \"{f}\"]: callee `{g}`: its source `{src}` has no placement of `{g}` \
      (an entry hypothesis `img.entry \"{g}\" = some ⟨_, π⟩`, or one `Placement` binder)"
  let S ← instantiateMVars (if kind == "SatisfiesCalls" then body else S)
  -- a ranked step: its spec at its rank binder `n`, `S.atRank rank n`
  let (S, rank) := if S.isAppOf ``FnSpec.atRank then
      let a := S.getAppArgs
      (a[a.size - 3]!, some a[a.size - 2]!)
    else (S, none)
  if S.hasExprMVar || rank.any (·.hasExprMVar) then
    throwError "@[vm_env \"{f}\"]: callee `{g}`: the spec of its source `{src}` depends on more \
      than its image and placement:{indentExpr S}"
  return (S, rank)

/-- Check that callee `c` (of symbol `g`) of a fragment of `f`, of memory `σ`, has the contract
kind and the spec of its source `src`, a contract registered `@[vm_spec "g"]` (`Satisfies` for a
callee without `calls`, `SatisfiesCalls` for one with), and if it is `ranked` and the source a
ranked step, the step's rank (module docstring). -/
def checkSource (f : String) (σ c : Expr) (g : String) (src : Name) (ranked calls : Bool) :
    MetaM Unit := do
  let specs := allEntries specExt (← getEnv)
  let some spec := specs.find? (fun s => s.thm == src && s.fn == g) |
    match specs.find? (·.thm == src) with
    | some s => throwError "@[vm_env \"{f}\"]: callee `{g}`: its source `{src}` is a contract of \
        `{s.fn}` (`@[vm_spec \"{s.fn}\"]`), not of `{g}`"
    | none => throwError "@[vm_env \"{f}\"]: callee `{g}`: its source `{src}` is not a contract \
        registered `@[vm_spec \"{g}\"]`"
  unless calls == (spec.contract == "SatisfiesCalls") do
    throwError "@[vm_env \"{f}\"]: callee `{g}`: its source `{src}` is a `{spec.contract}` contract, \
      but the callee {if calls then "supplies" else "does not supply"} a `calls` proposition"
  -- a pure callee's premise (`Callee.holds`) is `Satisfies img g S`, which the emitter supplies
  -- with the source itself: a `SatisfiesK` source has another type, whatever its spec
  unless calls || spec.contract == "Satisfies" do
    throwError "@[vm_env \"{f}\"]: callee `{g}`: its source `{src}` is a `{spec.contract}` contract, \
      but the callee, with no `calls` proposition, assumes `Satisfies img \"{g}\" S`: name a \
      `Satisfies` corollary registered `@[vm_spec \"{g}\"]` (for an empty kernel relation, \
      `SatisfiesK.satisfies_of_empty`)"
  let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let symTy ← mkArrow (mkConst ``Sym) bv64
  withLocalDeclD `img (mkApp (mkConst ``Image) σ) fun img =>
  withLocalDeclD `s symTy fun s =>
  withLocalDeclD `b₁ bv64 fun b₁ =>
  withLocalDeclD `b₂ bv64 fun b₂ => do
    let π₁ := mkApp2 (mkConst ``Placement.mk) b₁ s
    let π₂ := mkApp2 (mkConst ``Placement.mk) b₂ s
    let calleeAt (π : Expr) : MetaM Expr := do
      if calls then
        let opt ← whnfD (mkApp2 (mkConst ``Callee.calls) σ c)
        let (``Option.some, #[_, pred]) := opt.getAppFnArgs
          | throwError "@[vm_env \"{f}\"]: callee `{g}`: could not reduce its `calls` proposition"
        return (mkApp2 pred img π).headBeta
      withReducible <| whnf (mkAppN (mkConst ``Callee.spec) #[σ, c, img, π])
    let (S₁, r₁) ← sourceSpecAt f g src img π₁
    let S₂ ← calleeAt π₂
    if ← isDefEq S₁ S₂ then
      if let (true, some r₁) := (ranked, r₁) then
        let r₂ ← withReducible <| whnf (mkAppN (mkConst ``Callee.rank) #[σ, c, img, π₂])
        unless ← isDefEq r₁ r₂ do
          throwError "@[vm_env \"{f}\"]: callee `{g}`: its rank{indentExpr r₂}\nis not the rank \
            of its source `{src}`, a ranked step{indentExpr r₁}\n(at two placements of one image: \
            the same symbols `s`, the bases `b₂` and `b₁`)"
      return
    let srcBase := !(← isDefEq S₁ (← sourceSpecAt f g src img π₂).1)
    let calleeBase := !(← isDefEq (← calleeAt π₁) S₂)
    if srcBase || calleeBase then
      let whose := if calleeBase then "its spec" else s!"the spec of its source `{src}`"
      throwError "@[vm_env \"{f}\"]: callee `{g}`: {whose} reads the placement's `base`: the \
        theorem's placement and `{g}`'s share their symbols (`π.sym`), not their base, so it \
        cannot state `{g}`'s contract at the theorem's placement"
    throwError "@[vm_env \"{f}\"]: callee `{g}`: its spec{indentExpr S₂}\nis not the spec of its \
      source `{src}`{indentExpr S₁}\n(at two placements of one image: the same symbols `s`, the \
      bases `b₂` and `b₁`)"

/-- A list of names as `a, b, c` (`none` if it is empty). -/
def showList (l : List String) : String :=
  if l.isEmpty then "none" else ", ".intercalate l

/-- Check that a fragment of `f` has the shape of `f`'s frozen fragment, if the environment has
one (module docstring). -/
def checkShape (f : String) (r : EnvRecord) : MetaM Unit := do
  let some fz := (allEntries envExt (← getEnv)).find? fun e => e.fn == f && e.frozen | return
  let why := s!"@[vm_env \"{f}\"]: the shape is not that of `{f}`'s frozen fragment `{fz.decl}`"
  let names (e : EnvRecord) := showList (e.callees.map (·.name))
  unless r.callees.map (·.name) == fz.callees.map (·.name) do
    throwError "{why}: its callees are {names r}, the code's {names fz}"
  for a in r.callees, b in fz.callees do
    unless a.args == b.args && a.ret == b.ret do
      throwError "{why}: callee `{a.name}`'s signature is ({hex a.args}, {hex a.ret}), the \
        code's ({hex b.args}, {hex b.ret})"
  let slots (e : EnvRecord) := showList (e.slots.map fun (s, t) => s!"{s} → {t}")
  unless r.slots == fz.slots do
    throwError "{why}: its slots are {slots r}, the code's {slots fz}"
  let consts (e : EnvRecord) := showList (e.constants.map fun (s, b) => s!"{s} ({b.length} bytes)")
  unless r.constants == fz.constants do
    throwError "{why}: its constants are {consts r}, the code's {consts fz}"

/-- The record of a `@[vm_env "f"]` declaration (`frozen`: `@[vm_env "f" frozen]`), checked
(module docstring). -/
def envRecord (decl : Name) (f : String) (frozen : Bool) : MetaM EnvRecord := do
  let info ← getConstInfo decl
  let some σ := (match (← whnfR info.type).getAppFnArgs with
    | (``VmEnvironmentFragment, #[σ]) => some σ
    | _ => none) | throwError "@[vm_env]: `{decl}` is not a `VmEnvironmentFragment`"
  let Γ := mkConst decl (info.levelParams.map mkLevelParam)
  let (shape, sources, ranks, calls) ← try evalEnv σ Γ catch e =>
    throwError "@[vm_env]: `{decl}` cannot be evaluated (its shape and sources): {e.toMessageData}"
  let flag ← whnfD (mkApp2 (mkConst ``VmEnvironmentFragment.hasCallsDeployment) σ Γ)
  let hasDeployment ← match flag.getAppFn.constName? with
    | some ``Bool.true => pure true
    | some ``Bool.false => pure false
    | _ => throwError "@[vm_env]: cannot determine the deployment obligations of `{decl}`"
  let r := { EnvRecord.ofShape decl f frozen shape sources ranks calls with
    callsDeployment := hasDeployment }
  if frozen then
    if let some e := (allEntries envExt (← getEnv)).find? fun e => e.fn == f && e.frozen then
      throwError "@[vm_env \"{f}\" frozen]: `{f}` has a frozen fragment already, `{e.decl}`"
    if let some c := r.callees.find? (·.source.isSome) then
      throwError "@[vm_env \"{f}\" frozen]: callee `{c.name}`: a frozen fragment (of the code) \
        names no contract"
    if let some c := r.callees.find? (·.ranked) then
      throwError "@[vm_env \"{f}\" frozen]: callee `{c.name}`: a frozen fragment (of the code) \
        ranks no callee"
    return r
  let cs ← calleeExprs σ Γ
  unless cs.size == r.callees.length do
    throwError "@[vm_env]: `{decl}`'s callees reduce to {cs.size} terms, not \
      {r.callees.length}"
  for c in cs, cr in r.callees do
    if cr.calls && cr.ranked then
      throwError "@[vm_env \"{f}\"]: callee `{cr.name}`: ranking requires a plain contract"
    if let some src := cr.source then
      -- a ranked callee's step declared later (a recursive group's): not checked here
      unless cr.ranked && !(← getEnv).contains src do
        checkSource f σ c cr.name src cr.ranked cr.calls
  checkShape f r
  return r

initialize registerBuiltinAttribute {
  name := `vm_env
  descr := "a fragment of a function's environment (`VmEnvironmentFragment`), checked against \
    its sources' contracts and the function's frozen fragment"
  applicationTime := .afterCompilation
  add := fun decl stx kind => do
    unless kind == .global do throwError "@[vm_env] is global"
    let some f := stx[1].isStrLit? | throwError "@[vm_env \"f\"]: the function's symbol"
    let frozen := !stx[2].isNone
    let record ← (envRecord decl f frozen).run' {} {}
    modifyEnv (envExt.addEntry · record)
}

end X86Proofs.VM.Registry
