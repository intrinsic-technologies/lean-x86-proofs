import Lean.Elab.Tactic.Basic
import Lean.Elab.Term
import Lean.Meta.AppBuilder

/-!
# Literals and closed side conditions of generated certificates

A lifted function's lockstep (`Lift/InstrOn.lean`, `tools/lift`) states hundreds of instructions,
each with its register maps and a dozen side conditions on literals: the library's hypotheses on
an encoding's bytes, `refusalFree` and `notRepString` on a process, the rules' Boolean checks
(`operandsOk`, `remapOk`, `maskLe`), an address equation. `decide` and `rfl` evaluate each in the
elaborator (`whnf`, the unifier), and the kernel evaluates it again when the theorem is added; the
elaborator's evaluation is the slower (a `remapOk` of 25 registers: 20 ms by `rfl`, 3.5 ms by
`kernel_rfl`). And the elaborator elaborates a register map literal pair by pair (3.4 ms for 25
pairs), at each of its occurrences. What here does neither and trusts nothing: the kernel still
checks every proof.

- `kernel_decide`: closes a decidable goal by `of_decide_eq_true rfl` without evaluating it, so the
  kernel alone evaluates the instance, when the theorem is added (`decide +kernel` without its
  auxiliary lemma, whose `addDecl` costs more than the evaluation here). A false goal fails there,
  as an error of the theorem.
- `kernel_rfl`: closes an equation `a = b` by `rfl`, `a` and `b` checked definitionally equal by
  the kernel alone, likewise.
- `rmap%[(i, j), …]`: a register map literal (`RegMap`, `List (Nat × Nat)`) built directly, the
  same term as the elaborated `[(i, j), …]`.
-/

namespace X86Proofs.Lift

open Lean Elab Meta

/-- The goal `t` with each field of type `Nat` read from a term with free variables that reduces to
a literal (a function's signature read through its placement, `(ir π).sig.ret`, say) replaced by
that literal. The kernel computes on `Nat` literals (`Nat.beq`, `Nat.land`, …) only in closed
terms; on a term with a free variable it unfolds the operation's definition, digit by digit of a
50-bit mask. Only structure fields are read, which reduce at once. -/
def foldNatLits (t : Expr) : MetaM Expr := do
  if !t.hasFVar then return t
  Meta.transform t (pre := fun e => do
    if !e.hasFVar || !e.isApp then return .continue
    let some f := e.getAppFn.constName? | return .continue
    if (← getProjectionFnInfo? f).isNone then return .continue
    let some ty ← observing? (inferType e) | return .continue
    unless (← whnfR ty).isConstOf ``Nat do return .continue
    let w ← whnfD e
    if let some n := w.rawNatLit? then return .done (mkNatLit n)
    if let some n := (← instantiateMVars w).nat? then return .done (mkNatLit n)
    return .continue)

/-- `kernel_decide`: `decide` with the instance evaluated by the kernel alone (module docstring).
Subterms with free variables that reduce to `Nat` literals are first replaced by them
(`foldNatLits`), which the kernel checks by definitional unfolding alone. -/
elab "kernel_decide" : tactic => Tactic.withMainContext do
  let g ← Tactic.getMainGoal
  let t ← instantiateMVars (← g.getType)
  if t.hasMVar then
    throwError "kernel_decide: the goal has metavariables{indentExpr t}"
  let t' ← foldNatLits t
  if t' == t then
    g.assign (← mkDecideProof t)
  else
    g.assign (← mkExpectedTypeHint (← mkDecideProof t') t)
  Tactic.replaceMainGoal []

/-- `kernel_rfl`: `rfl` checked by the kernel alone (module docstring). -/
elab "kernel_rfl" : tactic => Tactic.withMainContext do
  let g ← Tactic.getMainGoal
  let t ← instantiateMVars (← g.getType)
  if t.hasMVar then
    throwError "kernel_rfl: the goal has metavariables{indentExpr t}"
  let some (_, a, _) := t.eq? | throwError "kernel_rfl: not an equation{indentExpr t}"
  g.assign (← mkExpectedTypeHint (← mkEqRefl a) t)
  Tactic.replaceMainGoal []

/-- An entry `(i, j)` of a register map literal. -/
declare_syntax_cat rmapEntry
syntax "(" num ", " num ")" : rmapEntry

/-- `rmap%[(i, j), …]`: the register map `[(i, j), …] : List (Nat × Nat)`, built directly. -/
syntax (name := rmapLit) "rmap%" "[" rmapEntry,* "]" : term

/-- Elaborates `rmap%[(i, j), …]` (`rmapLit`). -/
@[term_elab rmapLit]
def elabRMapLit : Term.TermElab := fun stx _ => do
  let nat := Lean.mkConst ``Nat
  let pair := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) nat nat
  let mut out := mkApp (Lean.mkConst ``List.nil [.zero]) pair
  for e in stx[2].getSepArgs.reverse do
    let some i := e[1].isNatLit? | throwErrorAt e "rmap%: expected a numeral"
    let some j := e[3].isNatLit? | throwErrorAt e "rmap%: expected a numeral"
    let p := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) nat nat (mkNatLit i) (mkNatLit j)
    out := mkApp3 (Lean.mkConst ``List.cons [.zero]) pair p out
  return out

end X86Proofs.Lift
