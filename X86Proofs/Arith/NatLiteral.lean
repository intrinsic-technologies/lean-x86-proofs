import Lean

/-!
# Closed Nat arithmetic for the word tactics

Evaluation of closed `Nat` expressions for `bv_nat` and `bv_wide`, within a size budget.
-/

namespace X86Proofs.NatLiteral

open Lean Meta

def fitsBits (n bits : Nat) : Bool := n == 0 || n.log2 < bits

/-- Check the product before multiplying. Only the one-bit borderline needs a division. -/
def productFits (a b bits : Nat) : Bool :=
  if a == 0 || b == 0 then true
  else
    let minBits := a.log2 + b.log2 + 1
    minBits < bits || (minBits == bits && a ≤ ((1 <<< bits) - 1) / b)

private inductive Op where
  | succ | mul | pow | shiftLeft | other

private def operation? (e : Expr) : Option Op :=
  match e.getAppFn.constName with
  | ``Nat.succ => some .succ
  | ``Nat.mul | ``Mul.mul | ``HMul.hMul => some .mul
  | ``Nat.pow | ``NatPow.pow | ``Pow.pow | ``HPow.hPow => some .pow
  | ``Nat.shiftLeft | ``HShiftLeft.hShiftLeft => some .shiftLeft
  | ``Nat.add | ``Add.add | ``HAdd.hAdd | ``Nat.sub | ``Sub.sub | ``HSub.hSub
  | ``Nat.div | ``Div.div | ``HDiv.hDiv | ``Nat.mod | ``Mod.mod | ``HMod.hMod => some .other
  | _ => none

private abbrev EvalM := MonadCacheT Expr (Option Nat) MetaM

/-- Only pass a single operation on checked numerals to Lean's instance-aware evaluator.
Report size refusals separately from symbolic terms and Lean's own exponent refusals. -/
private partial def visit (bits : Nat) (overflow : Expr → MetaM Unit) (warn : Bool) (e : Expr) :
    EvalM (Option Nat) := checkCache e fun _ => do
  let e := e.consumeMData
  let child := visit bits overflow warn
  let tooLarge : EvalM (Option Nat) := do overflow e; return none
  let checked (n : Nat) := if fitsBits n bits then pure (some n) else tooLarge
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, i]) =>
    unless ← Structural.isInstOfNatNat i do return none
    child n
  | (``Nat.zero, #[]) => return some 0
  | _ =>
    let some op := operation? e | return getRawNatValue? e
    if let .succ := op then
      let .app _ a := e | return none
      let some n ← child a | return none
      return ← checked (n + 1)
    let .app (.app f a) b := e | return none
    let some x ← child a | return none
    let some y ← child b | return none
    match op with
    | .pow =>
      unless ← checkExponent y (warning := warn) do return none
      -- With x ≥ 2 this lower bound keeps the temporary below twice the bit budget.
      if x > 1 && x.log2 * y ≥ bits then return ← tooLarge
    | .mul =>
      unless productFits x y bits do return ← tooLarge
    | .shiftLeft =>
      -- Conversion can compute a primitive shift. The tactics do not fold shifts here.
      if x != 0 && x.log2 + y ≥ bits then return ← tooLarge
      return none
    | _ => pure ()
    let some n ← (evalNat (mkApp2 f (mkRawNatLit x) (mkRawNatLit y))).run | return none
    checked n

/-- Evaluate literal arithmetic within `exponentiation.threshold` bits plus one for a radix.
Existing numerals are available for comparisons even when an inferred bound cannot be that large. -/
def groundNat? (e : Expr) (warning := true) : MetaM (Option Nat) := do
  let e ← instantiateMVars e
  if e.hasFVar || e.hasMVar || e.hasLooseBVars then return none
  (visit ((← getRecordedOption exponentiation.threshold) + 1) (fun _ => pure ()) warning e).run

/-- Matching rewrite rules can also invoke conversion, for example to match the two sides
of `eq_self` or a fixed word width. Keep oversized computations in their original form. -/
def oversizedTerms (e : Expr) : MetaM (Std.HashSet Expr) := do
  let candidate (t : Expr) := t.isApp && !t.hasFVar && !t.hasMVar && !t.hasLooseBVars &&
    (operation? t).isSome
  let redex (t : Expr) := t.isLet || t.isHeadBetaTarget
  if (e.find? fun t => candidate t || redex t).isNone then return {}
  let found ← IO.mkRef ({} : Std.HashSet Expr)
  let bits := (← getRecordedOption exponentiation.threshold) + 1
  let scan (t : Expr) : EvalM Unit := t.forEach fun a => do
    if candidate a then discard <| visit bits (fun x => found.modify (·.insert x)) false a
  MonadCacheT.run do
    scan e
    if (e.find? redex).isSome && (e.find? (fun t => (operation? t).isSome)).isSome then
      -- See the arguments that simp's beta/zeta substitutions would expose, even when
      -- the redex supplies the base of an enclosing power. This pass only substitutes syntax.
      let redexes ← IO.mkRef ({} : Std.HashSet Expr)
      let expanded ← Core.transform e (post := fun t => do
        if let .letE _ _ v b _ := t then
          redexes.modify (·.insert t)
          return .visit (b.instantiate1 v)
        if t.isHeadBetaTarget then
          redexes.modify (·.insert t)
          return .visit t.headBeta
        return .done t)
      scan expanded
      let large ← found.get
      if !large.isEmpty && (expanded.find? large.contains).isSome then
        e.forEach fun t => do if redex t then redexes.modify (·.insert t)
        let rs ← redexes.get
        found.modify (·.union rs)
  found.get

/-- Skip rewrites that could force a refused computation. Congruence can still visit
independent operands, including other shifts in the same goal. -/
private def protect (terms : Std.HashSet Expr) (methods : Simp.Methods) : Simp.Methods :=
  if terms.isEmpty then methods else
  let contains (e : Expr) := (e.find? terms.contains).isSome
  { methods with
    pre := fun e => if terms.contains e then return .done { expr := e }
      else if contains e then return .continue else methods.pre e
    post := fun e => do
      if contains e then
        -- Reflexivity on identical operands needs no numeric conversion.
        unless (e.isAppOfArity ``Eq 3 || e.isAppOfArity ``Iff 2) &&
            e.appFn!.appArg! == e.appArg! do return .done { expr := e }
      methods.post e
    dpre := fun e => if terms.contains e then return .done e
      else if contains e then return .continue else methods.dpre e
    dpost := fun e => if contains e then return .done e else methods.dpost e }

/-- Simplify the safe subterms with the caller's rewrites and discharger. -/
def simp (e : Expr) (ctx : Simp.Context) (methods : Simp.Methods) : MetaM Simp.Result := do
  let guarded := protect (← oversizedTerms e) methods
  return (← Simp.main e ctx (methods := guarded)).1

end X86Proofs.NatLiteral
