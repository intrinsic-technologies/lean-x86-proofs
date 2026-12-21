import X86Proofs.Native
import X86Proofs.Refine.Lemma.NativeUir

/-!
# `uir_eval`: a block of a CFG IR program run natively

The Lean side of the native tactic `uir_eval`, and its tests.

`Native.uirEval lhs`, for `lhs = program.runBlock dialect ⟨label, #v[…], store⟩`, returns the
transfer `t` the block makes and a proof of `lhs = t`: the native tactic is run on the goal
`{ t // lhs = t }` and returns `⟨t, proof⟩`. The tactic `uir_eval` rewrites the goal's first
`Program.runBlock` with it (`uir_eval at h`: the hypothesis's), and closes a goal
`program.runBlock dialect location = ?t` by assigning `?t`.
`uir_eval (rfl)` proves the equation by `Eq.refl` instead (the kernel runs the block): for
comparison only, it is slow.
-/

namespace X86Proofs.Native

open Lean Meta Elab Tactic X86Proofs.CFG

/-- The transfer `t` of `lhs = program.runBlock dialect location`, and a proof of `lhs = t`
(`byRfl`: the proof is `Eq.refl`, and the kernel runs the block). -/
def uirEval (lhs : Expr) (byRfl := false) : MetaM (Expr × Expr) := do
  let ty ← inferType lhs
  let goalTy ← mkAppM ``Subtype #[← withLocalDeclD `t ty fun t => do
    mkLambdaFVars #[t] (← mkEq lhs t)]
  let m ← mkFreshExprMVar goalTy
  let name := if byRfl then "uir_eval_rfl" else "uir_eval"
  unless ← run name m.mvarId! do
    throwError "uir_eval: the native evaluator failed (set_option trace.native true) on{indentExpr lhs}"
  -- maximal sharing: the evaluator instantiates a template per operation, so equal subterms are
  -- separate objects, and Lean's structural comparisons of the result (`Expr.equal` when a later
  -- `simp only` replaces the target) follow them as a tree
  let r := ShareCommon.shareCommon' (← instantiateMVars m)
  unless r.isAppOfArity ``Subtype.mk 4 do throwError "uir_eval: not a `Subtype.mk`"
  let t := r.getArg! 2
  return (t, ← mkExpectedTypeHint (r.getArg! 3) (← mkEq lhs t))

/-- The first `Program.runBlock` application in `e`. -/
def findRunBlock? (e : Expr) : Option Expr :=
  e.find? fun s => s.isAppOfArity ``Program.runBlock 9 && !s.hasLooseBVars

/-- `uir_eval` (`at h`): rewrite the first `program.runBlock dialect location` of the goal (of
`h`) to the transfer its block makes. -/
syntax "uir_eval" (" (" &"rfl" ")")? (" at " ident)? : tactic

elab_rules : tactic
  | `(tactic| uir_eval $[( rfl%$r )]? $[at $h]?) => withMainContext do
    let g ← getMainGoal
    let uirEval := (uirEval · r.isSome)
    match h with
    | none =>
      let target ← instantiateMVars (← g.getType)
      -- `program.runBlock dialect location = ?t`: `?t` is the transfer, the goal is closed
      if let some (_, lhs, rhs) := target.eq? then
        if lhs.isAppOfArity ``Program.runBlock 9 && rhs.isMVar then
          let (t, proof) ← uirEval lhs
          rhs.mvarId!.assign t
          g.assign proof
          replaceMainGoal []
          return
      let some lhs := findRunBlock? target | throwError "uir_eval: no `Program.runBlock`"
      let t0 ← IO.monoMsNow
      let (_, proof) ← uirEval lhs
      X86Proofs.Refine.Rust.debug s!"  uir_eval: native call {(← IO.monoMsNow) - t0} ms"
      let r ← g.rewrite target proof
      X86Proofs.Refine.Rust.debug s!"  uir_eval: rewrite {(← IO.monoMsNow) - t0} ms"
      replaceMainGoal [← g.replaceTargetEq r.eNew r.eqProof]
    | some h =>
      let fvar ← getFVarId h
      let ty ← instantiateMVars (← fvar.getType)
      let some lhs := findRunBlock? ty | throwError "uir_eval: no `Program.runBlock`"
      let (_, proof) ← uirEval lhs
      let r ← g.rewrite ty proof
      let res ← g.replaceLocalDecl fvar r.eNew r.eqProof
      replaceMainGoal [res.mvarId]

end X86Proofs.Native
