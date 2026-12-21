import Lean.Elab.ConfigEval
import X86Proofs.VM.Contract
import X86Proofs.VM.RegistryExt

/-!
# Library functions: the attributes `vm_fn` and `vm_spec`

A proof library ships lifted functions and the contracts it proves of them
:

- `@[vm_fn]` (or `@[vm_fn "VERSION"]`, the lifter's version) on a `LiftedFn σ`, as
  the lifter writes it for a library: records the function (`FnRecord`): its symbol,
  its memory model, its signature, and its code, evaluated (the bytes with every relocation's field
  zero, the instructions, the blocks' first instructions, `NatTable.toList` of its `firsts`, the
  relocations, the links).
- `@[vm_spec "f"]` on a contract of `f`, a theorem whose conclusion is `Satisfies img "f" S` or
  `SatisfiesK img K "f" S` (`VM/Contract.lean`), or a contract through the kernel
  `SatisfiesCalls img "f" S` (`LinuxUserProofs/VM/CallContract.lean`, named, not imported), of
  the shape
  `(img) (π) (h : img.entry "f" = some ⟨Lib.f.fn, π⟩) (hplaced) (hlinked : Γ.Linked π img.code)
  (henv : Γ.Holds img π)` (or `Γ.HoldsCalls img π`, a callee through the kernel among its
  callees), or for a ranked step
  `… (n : Nat) (henv : Γ.HoldsBelow img π n)` concluding `Satisfies img "f" (S.atRank rank n)`:
  records the contract (`SpecRecord`), with each binder's kind: the image, the placement, the
  function's entry, its code placed in the image's (`FuncCode.Placed`), its fragment linked
  (`linked`) and holding (`env`, `Holds`, `HoldsCalls` or `HoldsBelow`), with the fragment's
  record (its ranked callees marked), a ranked step's rank `n` (`rank`), anything else.
  Errors: a conclusion that is not a contract of `f`; a fragment `Γ` not declared
  `@[vm_env "f"]` (`VM/EnvAttr.lean`, which checks it); a binder assuming another function's
  contract (`Satisfies img "g" _`, `SatisfiesK img _ "g" _`, `SatisfiesCalls img "g" _`, `g ≠ f`),
  which a theorem assumes through its fragment instead.
  An explicit binder that assumes a contract of `f` itself is recorded with the kind `callee`.

`lake exe lift-registry <Lib>` (`VM/LiftRegistry.lean`) writes the records of a library as its
registry (`Registry.json`, `VM/RegistryExt.lean`).
-/

namespace X86Proofs.VM.Registry

open Lean Meta Elab

/-- `@[vm_fn]`, `@[vm_fn "VERSION"]`: a library's lifted function, with the lifter's version. -/
syntax (name := vm_fn) "vm_fn" (ppSpace str)? : attr

/-- `@[vm_spec "f"]`: a library's contract of function `f`. -/
syntax (name := vm_spec) "vm_spec" ppSpace str : attr

/-- A relocation's kind, as the registry names it. -/
def RelocKind.name : RelocKind → String
  | .pc32 => "pc32"
  | .plt32 => "plt32"
  | .abs32 => "abs32"
  | .abs64 => "abs64"
  | .abs32s => "abs32s"

/-- A function's code as the registry records it. -/
def CodeRecord.ofCode (c : FuncCode) : CodeRecord where
  bytes := c.bytes.map UInt8.toNat
  instrs := c.instrs
  blocks := c.firsts.toList
  relocs := c.relocs.map fun r => ⟨r.offset, r.kind.size, RelocKind.name r.kind, r.sym, r.addend⟩
  links := c.links

/-- The fields of a `LiftedFn` the registry reads, as terms: the name, code and signature its
definition `⟨name, code, sig, ir⟩` gives, which the registry reduces independently of `fn` itself (a
process's `fn` is `noncomputable`, its blocks' guards classical, while its `code` and `sig` are
data); else their projections of `fn`. -/
def fnFields (σ fn : Expr) : MetaM (Expr × Expr × Expr) := do
  let proj (f : Name) := mkApp2 (mkConst f) σ fn
  let fallback := (proj ``LiftedFn.name, proj ``LiftedFn.code, proj ``LiftedFn.sig)
  let .const decl _ := fn | return fallback
  let some v := (← getConstInfo decl).value? | return fallback
  match v.getAppFnArgs with
  | (``LiftedFn.mk, #[_, name, code, sig, _]) => return (name, code, sig)
  | _ => return fallback

open Lean.Elab.ConfigEval

/-- Read a byte from its numeric literal or reduce its natural-number projection. -/
instance : EvalExpr UInt8 where
  evalExpr e := do
    if let some b ← getUInt8Value? e then return b
    return UInt8.ofNat (← reduceEval (mkApp (mkConst ``UInt8.toNat) e))
  expectedType? := some (mkConst ``UInt8)

private instance [EvalExpr α] [EvalExpr β] : EvalExpr (α × β) where
  evalExpr e := do
    let_expr Prod.mk _ _ a b := ← whnfD e | throwError "Expected a registry data pair"
    return (← EvalExpr.evalExpr a, ← EvalExpr.evalExpr b)
  expectedType? := none

ensure_eval_expr_instance FnSig
private ensure_eval_expr_instance FuncCode

/-- Read the function's closed metadata by reducing its fields to constructors. -/
def evalFnData (σ fn : Expr) : MetaM (FuncCode × FnSig × String) := do
  let (nameE, codeE, sigE) ← fnFields σ fn
  return (← EvalExpr.evalExpr codeE, ← EvalExpr.evalExpr sigE, ← EvalExpr.evalExpr nameE)

/-- Another name for `evalFnData`. -/
abbrev evalFnDataUnsafe := evalFnData

/-- An expression printed with full names, for the registry. -/
def ppFull (e : Expr) : MetaM String :=
  withOptions (fun o => o.setBool `pp.fullNames true) do
    return (← ppExpr e).pretty 100000

/-- The record of a `@[vm_fn]` declaration: it must be a `LiftedFn σ`. -/
def fnRecord (decl : Name) (lifter : Option String) : MetaM FnRecord := do
  let info ← getConstInfo decl
  let ty ← whnfR info.type
  let some σ := (match ty.getAppFnArgs with
    | (``LiftedFn, #[σ]) => some σ
    | _ => none) | throwError "@[vm_fn]: `{decl}` is not a `LiftedFn`"
  let (code, sig, name) ← evalFnData σ (mkConst decl (info.levelParams.map mkLevelParam))
  let σs ← ppFull σ
  let modName := (← getEnv).mainModule
  return ⟨decl, modName, name, σs, lifter, sig.args, sig.ret, CodeRecord.ofCode code⟩

/-- A string literal's value. -/
def strLit? (e : Expr) : Option String :=
  match e.consumeMData with
  | .lit (.strVal s) => some s
  | _ => none

/-- A contract's function, kind, spec and kernel relation, if `e` is `Satisfies img "f" S`,
`SatisfiesK img K "f" S` or a contract through the kernel, `SatisfiesCalls img "f" S`
(`LinuxUserProofs.VM.SatisfiesCalls`, `LinuxUserProofs/VM/CallContract.lean`, named here, not
imported, as `fragment?` names `VM/Env.lean`'s predicates; its spec a `CallsSpec`, no kernel
relation). -/
def contract? (e : Expr) : Option (String × String × Expr × Option Expr) :=
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``Satisfies =>
    if args.size < 3 then none else
    (strLit? args[args.size - 2]!).map fun f => (f, "Satisfies", args[args.size - 1]!, none)
  | some ``SatisfiesK =>
    if args.size < 4 then none else
    (strLit? args[args.size - 2]!).map fun f =>
      (f, "SatisfiesK", args[args.size - 1]!, some args[args.size - 3]!)
  | some `LinuxUserProofs.VM.SatisfiesCalls =>
    if args.size < 3 then none else
    (strLit? args[args.size - 2]!).map fun f => (f, "SatisfiesCalls", args[args.size - 1]!, none)
  | _ => none

private def entryRhs? (ty : Expr) : Option (String × Expr) := do
  let (_, lhs, rhs) ← ty.eq?
  guard (lhs.getAppFn.constName? == some ``Image.entry)
  let f ← strLit? lhs.getAppArgs.back!
  return (f, rhs)

/-- The function an entry hypothesis `img.entry "f" = some ⟨fn, π⟩` is about, and its
syntactic `LiftedFn` declaration. -/
def entry? (ty : Expr) : Option (String × Option Name) := do
  let (f, rhs) ← entryRhs? ty
  let fn := rhs.getAppArgs.back?.bind fun entry =>
    if entry.isAppOf ``Entry.mk then entry.getAppArgs[1]? else none
  return (f, fn.bind (·.getAppFn.constName?))

/-- Read the lift and placement together, including entries packaged by a transparent helper.
An entry premise whose fields cannot be read still constrains the contract's owner. -/
private def entryFields? (ty : Expr) : MetaM (Option (String × Option (Expr × Expr))) := do
  let some (g, rhs) := entryRhs? (← whnfR ty) | return none
  let_expr Option.some _ entry := ← whnfD rhs | return some (g, none)
  let_expr Entry.mk _ fn placement := ← whnfD entry | return some (g, none)
  return some (g, some (fn, placement))

/-- Record the heads reached by reducing an entry's transparent aliases. Export picks
the first head tagged `@[vm_fn]`, including attributes applied after the theorem. -/
private partial def entryHeads (e : Expr) : MetaM (List Name) := do
  let e ← whnfCore e
  let some head := e.getAppFn.constName? | return []
  let some rhs ← unfoldDefinition? e | return [head]
  return head :: (← entryHeads rhs)

/-- A fragment binder's kind and fragment, if `ty` is `Γ.Linked π code` (`linked`),
`Γ.Holds img π`, `Γ.HoldsCalls img π` (callees through the kernel included) or a ranked step's
`Γ.HoldsBelow img π n` (`env`) (`VM/Env.lean`, named here, not imported: `Γ` is the third argument
from the end of the first three, the fourth of `HoldsBelow`). -/
def fragment? (ty : Expr) : Option (String × Expr) := do
  let n ← ty.getAppFn.constName?
  let (kind, back) ← if n == `X86Proofs.VM.VmEnvironmentFragment.Holds then some ("env", 3)
    else if n == `X86Proofs.VM.VmEnvironmentFragment.HoldsCalls then some ("envCalls", 3)
    else if n == `X86Proofs.VM.VmEnvironmentFragment.HoldsBelow then some ("env", 4)
    else if n == `X86Proofs.VM.VmEnvironmentFragment.Linked then some ("linked", 3) else none
  let args := ty.getAppArgs
  guard (args.size ≥ back)
  return (kind, args[args.size - back]!)

/-- The rank a ranked step's fragment binder `Γ.HoldsBelow img π n` is below: `n`. -/
def rankBound? (ty : Expr) : Option Expr := do
  guard (ty.getAppFn.constName? == some `X86Proofs.VM.VmEnvironmentFragment.HoldsBelow)
  ty.getAppArgs.back?

/-- The record of the fragment `Γ` a binder of `decl`, a contract of `f`, names: `Γ` must be a
declaration tagged `@[vm_env "f"]`. -/
def fragmentRecord (decl : Name) (f : String) (Γ : Expr) : MetaM EnvRecord := do
  let some n := Γ.getAppFn.constName?
    | throwError "@[vm_spec \"{f}\"]: the fragment{indentExpr Γ}\nof `{decl}` is not a \
        declaration: declare it `@[vm_env \"{f}\"]`"
  let some r := (allEntries envExt (← getEnv)).find? fun r => r.decl == n && !r.frozen
    | throwError "@[vm_spec \"{f}\"]: the fragment `{n}` of `{decl}` is not declared \
        `@[vm_env \"{f}\"]`"
  unless r.fn == f do
    throwError "@[vm_spec \"{f}\"]: the fragment `{n}` of `{decl}` is `@[vm_env \"{r.fn}\"]`, \
      a fragment of `{r.fn}`, not of `{f}`"
  return r

/-- The record of a binder of `decl`, a contract of `f`, of type `ty`, given the functions whose
`LiftedFn`s the entry hypotheses before it name (by their declarations' namespaces), and whether
a fragment binder `Γ.HoldsBelow img π n` is below it (`below`: it is `n`, a ranked step's rank). -/
def hypRecord (decl : Name) (f : String) (bi : BinderInfo) (ty : Expr)
    (entries : List (String × Name)) (below : Bool := false) : MetaM HypRecord := do
  let ex := bi.isExplicit
  let ty ← instantiateMVars ty
  let tys ← ppFull ty
  if !ex then return { kind := "implicit", explicit := ex, type := some tys }
  if below && ty.isConstOf ``Nat then return { kind := "rank", explicit := ex, type := some tys }
  if ty.getAppFn.constName? == some ``Image then return { kind := "image", explicit := ex }
  if ty.constName? == some ``Placement then return { kind := "placement", explicit := ex }
  if let some (g, fields) ← entryFields? ty then
    let heads ← if g == f then pure [] else fields.elim (pure []) (fun (fn, _) => entryHeads fn)
    return { kind := "entry", explicit := ex, fn := some g, entryDecls := heads }
  if ty.getAppFn.constName? == some ``FuncCode.Placed then
    let code := ty.getAppArgs[0]?.bind (·.constName?)
    let g := code.bind fun c => (entries.find? fun (_, fn) => c == fn.getPrefix ++ `code).map (·.1)
    return { kind := "placed", explicit := ex, fn := g, type := some tys }
  if let some (kind, Γ) := fragment? ty then
    return { kind, explicit := ex, env := some (← fragmentRecord decl f Γ) }
  if let some (g, kd, spec, _) := contract? ty then
    return { kind := "callee", explicit := ex, fn := some g, contract := some kd,
             spec := some (← ppFull spec) }
  return { kind := "other", explicit := ex, type := some tys }

/-- The record of a `@[vm_spec "f"]` theorem: its conclusion must be a contract of `f`, and no
binder may assume another function's contract (a theorem assumes its callees through its
fragment, `@[vm_env "f"]`). -/
def specRecord (decl : Name) (f : String) : MetaM SpecRecord := do
  let info ← getConstInfo decl
  forallTelescope info.type fun xs body => do
    let some (g, kind, spec, kernel) := contract? body
      | throwError "@[vm_spec]: the conclusion of `{decl}` is not `Satisfies`, `SatisfiesK` or \
          `SatisfiesCalls`"
    unless g == f do
      throwError "@[vm_spec \"{f}\"]: `{decl}` is a contract of `{g}`"
    let mut hyps := #[]
    let mut entries : List (String × Name) := []
    let mut ownEntries := []
    let functions := fnExt.getState (← getEnv)
    -- a ranked step's rank: the binder its fragment binder `Γ.HoldsBelow img π n` is below
    let mut bounds : Array FVarId := #[]
    let mut placements : List (FVarId × String) := []
    for x in xs do
      let ty ← instantiateMVars (← inferType x)
      if let some (g, some (_, .fvar p)) ← entryFields? ty then
        placements := (p, g) :: placements
      if let some (.fvar b) := rankBound? ty then
        bounds := bounds.push b
    for x in xs do
      let ldecl ← x.fvarId!.getDecl
      if let some (g, fields) ← entryFields? ldecl.type then
        let heads ← fields.elim (pure []) (fun (fn, _) => entryHeads fn)
        if g == f then ownEntries := heads :: ownEntries
        let candidates := match heads.find? (fun n => functions.any (·.decl == n)) with
          | some decl => [decl]
          | none => heads
        entries := candidates.map (g, ·) ++ entries
      if let some (g, kd, _, _) := contract? (← instantiateMVars ldecl.type) then
        unless g == f do
          throwError "@[vm_spec \"{f}\"]: `{decl}`'s binder `{ldecl.userName}` assumes \
            `{g}`'s contract (`{kd}`): assume `{g}` through the fragment instead, \
            `(hlinked : Γ.Linked π img.code) (henv : Γ.Holds img π)` with `Γ` declared \
            `@[vm_env \"{f}\"]` and its callee `{g}`'s `source` the registered contract"
      let h ← hypRecord decl f ldecl.binderInfo ldecl.type entries (bounds.contains x.fvarId!)
      -- Only foreign entries need an explicit symbol: by default a placement is the caller's.
      if h.kind == "placement" then
        let other := (placements.lookup x.fvarId!).filter (· != f)
        hyps := hyps.push { h with fn := other }
      else
        hyps := hyps.push h
    let ks ← kernel.mapM ppFull
    let ss ← ppFull spec
    return ⟨decl, f, kind, ss, ks, hyps, ownEntries⟩

initialize registerBuiltinAttribute {
  name := `vm_fn
  descr := "a library's lifted function (`LiftedFn`), for its registry"
  applicationTime := .afterCompilation
  add := fun decl stx kind => do
    unless kind == .global do throwError "@[vm_fn] is global"
    let lifter := stx[1].getOptional?.bind (·.isStrLit?)
    let record ← (fnRecord decl lifter).run' {} {}
    modifyEnv (fnExt.addEntry · record)
}

initialize registerBuiltinAttribute {
  name := `vm_spec
  descr := "a library's contract of a function (`Satisfies`, `SatisfiesK`, `SatisfiesCalls`), \
    for its registry"
  add := fun decl stx kind => do
    unless kind == .global do throwError "@[vm_spec] is global"
    let some f := stx[1].isStrLit? | throwError "@[vm_spec \"f\"]: the function's symbol"
    let record ← (specRecord decl f).run' {} {}
    modifyEnv (specExt.addEntry · record)
}

end X86Proofs.VM.Registry
