import X86Proofs.Refine.Rust

/-!
# Native tactics: proof terms built natively

A *native tactic* is a function in the native library that receives a goal as Lean's own objects
(the target `Expr` and each local hypothesis's free variable and type: nothing is serialized),
reads them in place, and builds the proof term with Lean's own `Expr` constructors. `Native.run`
calls one by its registered name and assigns what it returns to the goal; the kernel checks the
term when the declaration is added, as it checks any tactic's. A native tactic may leave
*obligations*: propositions its term takes proofs of as arguments, which `run`'s `close` proves
(a Lean closer on what the native code does not do itself).

`native_tactic "name"` runs one on the main goal. `set_option native.check true` type-checks the
term at once (`Meta.check`), so that a mistake in a tactic under development is reported where it
is made and not by the kernel at the end of the declaration.

The library is `x86_refine`'s (`libx86tac.so`, loaded by `Rust.load` from `.lake/build/lib` or
`$X86TAC_LIB`, `X86Proofs/Refine/Rust.lean`), which registers its tactics by name. Without the
library `native_tactic` is an error that says why it is not there; `Native.run` from a tactic
returns `false`.
-/

namespace X86Proofs.Native

open Lean Meta Elab Tactic

/-- Type-check a native tactic's term when it returns (for developing one). -/
register_option native.check : Bool := {
  defValue := false
  descr := "type-check each native tactic's proof term when it returns (Meta.check)"
}

initialize registerTraceClass `native

/-- Lean's kernel and environment for a native tactic: closures over the goal's environment and
local context, since native code has no copy of either. -/
structure Services where
  /-- The kernel's weak head normal form. -/
  whnf : Expr → Option Expr
  /-- The kernel's definitional equality. -/
  defeq : Expr → Expr → Bool
  /-- A term's type, by the kernel's checker. -/
  infer : Expr → Option Expr
  /-- A constant's type. -/
  constType : Name → Option Expr
  /-- A definition's value. -/
  constValue : Name → Option Expr

/-- The services over `env` and `lctx`. -/
def Services.of (env : Environment) (lctx : LocalContext) : Services where
  whnf e := (Kernel.whnf env lctx e).toOption
  defeq a b := (Kernel.isDefEq env lctx a b).toOption.getD false
  infer e := (Kernel.check env lctx e).toOption
  constType n := (env.find? n).map (·.type)
  constValue n := (env.find? n).bind (·.value? (allowOpaque := true))

/-- The library's entry point: the tactic `name` on the target
and the hypotheses (free variables and their types); its proof term and its obligations, or an
error. Private: every call goes through `callChecked`. -/
@[extern "x86tac_native_call"]
private opaque callRaw (name : @& String) (target : @& Expr) (fvars : @& Array Expr)
    (types : @& Array Expr) (services : @& Services) : Except String (Expr × Array Expr)

/-- `e` with every reducible definition (an `abbrev`) expanded at each subterm's head: what a
native tactic reads. Only Lean has the environment needed for expansion. Projections of structures
and instances are left as they are (`whnfR` would write `img.code` as a primitive projection, which no
hypothesis is stated with). -/
def unfoldReducible (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    let .const n _ := e.getAppFn | return .continue
    unless ← isReducible n do return .continue
    if (← getProjectionFnInfo? n).isSome || (← isInstance n) then return .continue
    match ← withReducible (unfoldDefinition? e) with
    | some e' => return .visit e'.headBeta
    | none => return .continue)

/-- An error if a native function's terms use `sorryAx` where none of the terms it was given
does: a native function never assumes a step, whatever its environment (a measuring switch, a
bug). -/
def refuseSorry (name : String) (inputs terms : Array Expr) : MetaM Unit := do
  if !inputs.any (·.hasSorry) && terms.any (·.hasSorry) then
    throwError "native `{name}`: its term uses `sorryAx`; refused"

/-- What a native function returned, given `inputs`: an error if its term or any term it returned
in the place of obligations uses `sorryAx` (`refuseSorry`). `callChecked` applies it to every
call, so that no proof built from a native answer can hold an axiom the native code slipped in. -/
def checkResult (name : String) (inputs : Array Expr) :
    Except String (Expr × Array Expr) → MetaM (Except String (Expr × Array Expr))
  | .ok (term, out) => do
    refuseSorry name inputs (out.push term)
    return .ok (term, out)
  | .error msg => return .error msg

/-- The native function `name` on `target` and the hypotheses `fvars` of the types `types`: its
term and the terms in the place of its obligations, or its error; `checkResult` on what it
returns. The one way to call the library: call it only once `Rust.load` succeeded. -/
def callChecked (name : String) (target : Expr) (fvars types : Array Expr) (services : Services) :
    MetaM (Except String (Expr × Array Expr)) :=
  checkResult name (#[target] ++ fvars ++ types) (callRaw name target fvars types services)

/-- Run the native tactic `name` on `g`: `true` and `g` assigned if it returned a proof and
`close` proved each of its obligations; else `false` (its error in `trace.native`), the state
restored. `unfold`: the goal is given with its reducible definitions unfolded. -/
def run (name : String) (g : MVarId) (close : MVarId → MetaM Bool := fun _ => pure false)
    (unfold := false) : MetaM Bool := g.withContext do
  unless ← X86Proofs.Refine.Rust.load do return false
  let s ← saveState
  let target ← instantiateMVars (← g.getType)
  let target ← if unfold
    then unfoldReducible target else pure target
  let mut fvars := #[]
  let mut types := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    fvars := fvars.push d.toExpr
    types := types.push (← instantiateMVars d.type)
  -- the kernel does not read a context whose types hold assigned metavariables
  match ← callChecked name target fvars types
      (Services.of (← getEnv) (← instantiateLCtxMVars (← getLCtx))) with
  | .error msg =>
    trace[native] "{name}: {msg}"
    X86Proofs.Refine.Rust.debug s!"  native {name}: {msg}"
    return false
  | .ok (term, obligations) =>
    let mut proof := term
    for o in obligations do
      let m ← mkFreshExprMVar o
      unless ← close m.mvarId! do
        trace[native] "{name}: an obligation not proved: {o}"
        s.restore
        return false
      proof := mkApp proof (← instantiateMVars m)
    if native.check.get (← getOptions) then
      Meta.check proof
      let ty ← inferType proof
      unless ← isDefEq ty target do
        throwError "native tactic `{name}`: its term proves{indentExpr ty}\nnot{indentExpr target}"
    g.assign proof
    return true

/-- The native function `name` on the term `e`, with no hypotheses: what it returns (a term, and
the terms in the place of the obligations), or `none` (an error, in `trace.native`, or the library
is not loaded). What it proves holds of the term alone. -/
def call (name : String) (e : Expr) : MetaM (Option (Expr × Array Expr)) := do
  unless ← X86Proofs.Refine.Rust.load do return none
  match ← callChecked name e #[] #[] (Services.of (← getEnv) {}) with
  | .error msg =>
    trace[native] "{name}: {msg}"
    return none
  | .ok r => return some r

/-- The native rewriter `name` on the term `e` (`bv_norm`): the term it rewrites `e` to and the
proof of the equation, or `none` (it rewrites nothing). The term comes back in the place of the
obligations. -/
def rewrite (name : String) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let some (proof, out) ← call name e | return none
  let some e' := out[0]? | return none
  if native.check.get (← getOptions) then
    Meta.check proof
    let ty ← inferType proof
    unless ← isDefEq ty (← mkEq e e') do
      throwError "native rewriter `{name}`: its term proves{indentExpr ty}"
  return some (e', proof)

/-- The equations `gs` (goals `l = r`) aligned natively together (`bv_align_all`: the sides of a
target's atoms share most of their subterms, which one call reads once): each goal it proves is
assigned. -/
def alignAll (gs : Array MVarId) : MetaM Unit := do
  if gs.size < 2 then return
  let tys ← gs.mapM fun g => do instantiateMVars (← g.getType)
  let conj := tys.pop.foldr (fun a b => mkApp2 (mkConst ``And) a b) tys.back!
  let some (_, proofs) ← call "bv_align_all" conj | return
  unless proofs.size == gs.size do return
  for g in gs, p in proofs, ty in tys do
    if p.isConstOf ``False then continue
    if native.check.get (← getOptions) then
      unless ← isDefEq (← inferType p) ty do
        throwError "native tactic `bv_align_all`: its term proves{indentExpr (← inferType p)}"
    g.assign p

/-- `native_tactic "name"`: the native tactic `name` on the main goal (its obligations must be
none); `native_tactic (unfold) "name"` gives it the goal with reducible definitions unfolded. -/
syntax "native_tactic " ("(" &"unfold" ") ")? str : tactic

elab_rules : tactic
  | `(tactic| native_tactic $[( unfold%$u )]? $name:str) => do
    let g ← getMainGoal
    X86Proofs.Refine.Rust.requireLoaded s!"native_tactic \"{name.getString}\""
    unless ← run name.getString g (unfold := u.isSome) do
      throwError "native tactic `{name.getString}` failed (set_option trace.native true)"
    replaceMainGoal []

end X86Proofs.Native
