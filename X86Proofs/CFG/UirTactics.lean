import X86Proofs.CFG.Eval

/-!
# `uir_jumps` and `uir_exec`: a user program's steps and runs

A proof by refinement (`VM/Refine/`) runs a user program (a UIR, `CFG/IR.lean`) beside the lifted
function, and states the program's steps: `Layout.exec_until` (`VM/Refine/Until.lean`) asks that
each block before its stop labels jump (its `hjumps`), a proof states a block's step
(`program.step dialect s = .next s'`), and the program's execution from a known state
(`Program.Exec`) is a chain `.next h₁ (.next h₂ … (.done hₖ))` of steps. Each step is one block
evaluated (`cfg_eval`, `CFG/Eval.lean`); these tactics make the case analysis and the chain.

- `uir_jumps [defs]` proves
  - `P.runBlock D u = t` or `P.step D s = t`: the block evaluated, the conditions of its `condBr`s
    and guards split until it is a transfer or an outcome (a step's `match` of `Transfer.next` on
    the transfer reduced, which `cfg_eval` leaves), then each case closed by `cfg_close` (`rfl`,
    `t`'s conditions split, a contradiction);
  - `∃ u', P.runBlock D u = .jump u'`: the block evaluated, its conditions split, each case a jump
    (`⟨_, rfl⟩`) or contradictory (`simp_all [defs]`, `omega`);
  - `∀ u : CFG.Location …, H u → ∃ u', P.runBlock D u = .jump u'` (`Layout.exec_until`'s
    `hjumps`, `H` such as `¬ stop u.label` or `u.label ≠ s`): one case per label, a label `H`
    excludes closed by `simp_all [defs]`, each other one as the previous form;
  - with any other `∀` or `→` in front introduced.

  It fails naming the label whose block does not jump, with the case.
- `uir_exec [defs]` proves `P.Exec D s o` a step at a time from `s`: each step evaluated
  (`cfg_eval [defs]` on `P.step D s`), each condition of the step decided (by evaluation when it is
  closed, else `assumption`, `simp_all [defs]` or `omega` proves it or its negation), then
  `Program.Exec.next` while the step goes on and `Program.Exec.done` when it returns `o`. A
  hypothesis `P.Exec D s' o` at a state `s'` it reaches closes the goal there. It stops at a step
  whose condition it cannot decide, or after `uir_exec.maxSteps` steps, and leaves `P.Exec D s' o`
  at that state (for a loop's lemma); it fails if it takes no step, at a step that is stuck, and
  when the program returns other than `o`.
-/

/-- How many steps `uir_exec` takes at most; past them it leaves the execution as a goal. -/
register_option uir_exec.maxSteps : Nat := {
  defValue := 256
  descr := "how many steps of the user program `uir_exec` takes at most before it leaves the \
    execution as a goal"
}

namespace X86Proofs.CFG.Uir

open Lean Meta Elab Tactic

/-- The user's definitions and lemmas, as `cfg_eval` takes them. -/
abbrev Defs := Array (TSyntax ``Lean.Parser.Tactic.simpLemma)

/-- Run `tac` on goal `g` alone: the goals it leaves. The other goals are kept. -/
def runOn (g : MVarId) (tac : TacticM Unit) : TacticM (List MVarId) := do
  let saved ← getGoals
  try
    setGoals [g]
    tac
    getUnsolvedGoals
  finally
    setGoals saved

/-- Whether `tac` closes `g`; if it does not, the state as before. -/
def closes (g : MVarId) (tac : TacticM Unit) : TacticM Bool := do
  let s ← saveState
  try
    if (← runOn g tac).isEmpty then return true
    s.restore
    return false
  catch _ =>
    s.restore
    return false

/-- A contradiction between the hypotheses: `simp_all [defs]`, else `omega`. -/
def contra (ls : Defs) : TacticM Unit := do
  evalTactic (← `(tactic| first | (exfalso; simp_all [$ls,*]; done) | (exfalso; omega)))

/-- `cfg_eval [defs]` on `g`: the goal it leaves. -/
def evalStep (ls : Defs) (g : MVarId) (who : String) : TacticM MVarId := do
  let gs ← try runOn g (evalTactic (← `(tactic| cfg_eval [$ls,*])))
    catch e => throwError "{who}: the step does not evaluate: {e.toMessageData}"
  let [g'] := gs | throwError "{who}: `cfg_eval` closed or split the step"
  return g'

/-! ### Conditions -/

/-- The outermost condition of `e` (an `ite` or a `dite` that mentions no bound variable): a
`condBr`'s or a guard's. -/
def findCond (e : Expr) : Option Expr :=
  e.find? fun x => (x.isAppOfArity ``ite 5 || x.isAppOfArity ``dite 5) && !x.hasLooseBVars

/-- `e` with the condition `it` (`findCond`) rewritten to its branch, `h` a proof of its condition
(`pos`) or of its negation: the new term, and a proof that `e` is it (`congrArg`). -/
def rewriteCond (e it : Expr) (pos : Bool) (h : Expr) : MetaM (Expr × Expr) := do
  let args := it.getAppArgs
  let (α, c, inst, a, b) := (args[0]!, args[1]!, args[2]!, args[3]!, args[4]!)
  let (thm, it') :=
    if it.isAppOf ``ite then (if pos then (``if_pos, a) else (``if_neg, b))
    else if pos then (``dif_pos, (mkApp a h).headBeta) else (``dif_neg, (mkApp b h).headBeta)
  let p ← mkAppOptM thm #[c, inst, h, α, a, b]
  let q ← withLocalDeclD `x α fun x => do
    let motive ← mkLambdaFVars #[x] (e.replace fun u => if u == it then some x else none)
    mkCongrArg motive p
  return (e.replace fun u => if u == it then some it' else none, q)

/-- `e` with each `match` on a constructor reduced (a `Transfer.next` on a decided transfer). -/
def reduceMatches (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    match ← reduceMatcher? e with
    | .reduced e' => return .visit e'.headBeta
    | _ => return .done e)

/-- `g` split on the outermost condition of `e` (a part of its goal): a goal per case, the case's
hypothesis `h` in context and the condition rewritten in the goal to its branch, its `match`es
reduced; `none` if `e` has no condition. -/
def splitCond (g : MVarId) (e : Expr) : MetaM (Option (List MVarId)) := g.withContext do
  let some it := findCond e | return none
  let t ← instantiateMVars (← g.getType)
  let (s₁, s₂) ← g.byCasesDec (it.getArg! 1) (it.getArg! 2)
  let mut out := []
  for (sg, pos) in [(s₁, true), (s₂, false)] do
    let g' ← sg.mvarId.withContext do
      let (t', p) ← rewriteCond t it pos (mkFVar sg.fvarId)
      let g' ← sg.mvarId.replaceTargetEq t' p
      g'.replaceTargetDefEq (← reduceMatches t')
    out := out ++ [g']
  return some out

/-- Whether `e` is an application of a constructor. -/
def isCtorApp (e : Expr) : MetaM Bool := do
  let .const n _ := e.getAppFn | return false
  return (← getEnv).find? n matches some (.ctorInfo _)

/-! ### `uir_jumps` -/

/-- `g : ∃ u', t = .jump u'`, `t` evaluated: a jump, or its conditions split and each case a jump
or contradictory. -/
partial def closeJump (ls : Defs) (g : MVarId) (what : MessageData) : TacticM Unit := do
  if ← closes g (evalTactic (← `(tactic| exact ⟨_, rfl⟩))) then return
  if let some gs ← splitCond g (← instantiateMVars (← g.getType)) then
    for g' in gs do closeJump ls g' what
    return
  unless ← closes g (contra ls) do
    throwError m!"uir_jumps: {what} does not jump, in the case{indentD (MessageData.ofGoal g)}"

/-- `g : ∀ u : CFG.Location …, H u → ∃ u', P.runBlock D u = .jump u'`: one case per label; a
label the hypotheses exclude closed by a contradiction, each other one evaluated. -/
def byLabel (ls : Defs) (g : MVarId) : TacticM Unit := do
  let (u, g) ← g.intro1
  let (hs, g) ← g.intros
  let #[c] ← g.cases u | throwError "uir_jumps: a location is not one structure"
  let some lab := c.fields[0]? | throwError "uir_jumps: a location has no label"
  for lg in ← c.mvarId.cases lab.fvarId! do
    let what := m!"the block of `{lg.ctorName.getD `label}`"
    if !hs.isEmpty then
      if ← closes lg.mvarId (contra ls) then continue
    closeJump ls (← evalStep ls lg.mvarId "uir_jumps") what

/-- `g : t = rhs`, `t` a step evaluated: the conditions of `t` split until it is a transfer or an
outcome, then each case closed by `cfg_close` (`rfl`, `rhs`'s conditions split, a contradiction). -/
partial def closeStep (ls : Defs) (g : MVarId) : TacticM Unit := g.withContext do
  let some (_, lhs, _) := (← instantiateMVars (← g.getType)).eq?
    | throwError "uir_jumps: the goal is not an equation"
  unless ← isCtorApp (← whnfR lhs) do
    if let some gs ← splitCond g lhs then
      for g' in gs do closeStep ls g'
      return
  unless ← closes g (evalTactic (← `(tactic| cfg_close [$ls,*]))) do
    throwError m!"uir_jumps: the step, evaluated, is closed neither by `rfl` nor by a split of \
      its conditions, in the case{indentD (MessageData.ofGoal g)}"

/-- `g : P.runBlock D u = t` or `P.step D s = t`: `defs` unfolded, the step evaluated, its cases
closed (`closeStep`). -/
def stepEq (ls : Defs) (g : MVarId) : TacticM Unit := do
  let g ← if ls.isEmpty then pure g else do
    let [g] ← runOn g (evalTactic (← `(tactic| try dsimp only [$ls,*]))) | return
    pure g
  closeStep ls (← evalStep ls g "uir_jumps")

/-- `uir_jumps`' goal `g`, by its form. -/
partial def jumps (ls : Defs) (g : MVarId) : TacticM Unit := g.withContext do
  let t ← whnfR (← instantiateMVars (← g.getType))
  if t.isForall then
    if (← whnfR t.bindingDomain!).isAppOf ``CFG.Location then byLabel ls g
    else jumps ls (← g.intro1).2
  else if t.isAppOf ``Exists then
    closeJump ls (← evalStep ls g "uir_jumps") m!"the block"
  else if t.isAppOfArity ``Eq 3 then
    stepEq ls g
  else
    throwError "uir_jumps: the goal is neither a step `P.runBlock D u = t`, a jump \
      `∃ u', P.runBlock D u = .jump u'` nor jumps at every label{indentExpr t}"

/-! ### `uir_exec` -/

/-- A proof of `c` (`true`) or of `¬c` (`false`): by evaluation if `c` is closed, else from the
context (`assumption`, `simp_all [defs]`, `omega`); `none` if neither holds so. -/
def decideCond (ls : Defs) (c : Expr) : TacticM (Option (Bool × Expr)) := do
  if !c.hasFVar && !c.hasMVar then
    try
      let v ← whnfD (← mkDecide c)
      if v.isConstOf ``Bool.true then return some (true, ← mkDecideProof c)
      if v.isConstOf ``Bool.false then
        let inst ← synthInstance (mkApp (mkConst ``Decidable) c)
        return some (false,
          ← mkAppOptM ``of_decide_eq_false #[c, inst, ← mkEqRefl (mkConst ``Bool.false)])
    catch _ => pure ()
  for (b, p) in [(true, c), (false, mkNot c)] do
    let g ← mkFreshExprSyntheticOpaqueMVar p
    if ← closes g.mvarId! (evalTactic (← `(tactic|
        first | assumption | (simp_all [$ls,*]; done) | omega))) then
      return some (b, ← instantiateMVars g)
  return none

/-- Whether `e` is an outcome's constructor: the step decided. -/
def isOutcome (e : Expr) : Bool :=
  e.isAppOf ``Outcome.next || e.isAppOf ``Outcome.done || e.isAppOf ``Outcome.stuck

/-- The step `e` evaluated (a `match` of `Transfer.next` on the block's transfer, under the
conditions of its `condBr`s and guards), its conditions decided one at a time, outermost first, each
rewritten to its branch (`rewriteCond`), the `match` reduced: the outcome, and a proof that `e` is
it (`none`: by reduction); or the first condition not decided. -/
partial def resolve (ls : Defs) (e : Expr) (proof : Option Expr := none) :
    TacticM (Except Expr (Expr × Option Expr)) := do
  let e ← whnfR e
  if isOutcome e then return .ok (e, proof)
  let some it := findCond e | return .ok (e, proof)
  let c := it.getArg! 1
  let some (pos, h) ← decideCond ls c | return .error c
  let (next, q) ← rewriteCond e it pos h
  let proof ← match proof with
    | some p₀ => mkEqTrans p₀ q
    | none => pure q
  resolve ls next proof

/-- `g : P.Exec D s o`, at most `fuel` steps more, `steps` taken: the goals left. -/
partial def exec (ls : Defs) (g : MVarId) (fuel steps : Nat) : TacticM (List MVarId) :=
  g.withContext do
  let t ← whnfR (← instantiateMVars (← g.getType))
  unless t.isAppOf ``Program.Exec && t.getAppNumArgs ≥ 4 do
    throwError "uir_exec: the goal is not an execution `P.Exec D s o`{indentExpr t}"
  if ← g.assumptionCore then return []
  if fuel = 0 then return [g]
  let args := t.getAppArgs
  let n := args.size
  let (P, D, s, o) := (args[n - 4]!, args[n - 3]!, args[n - 2]!, args[n - 1]!)
  -- the step, evaluated: `e = ?R`
  let step ← mkAppM ``Program.step #[P, D, s]
  let R ← mkFreshExprMVar (← inferType step)
  let eqG ← mkFreshExprSyntheticOpaqueMVar (← mkEq step R)
  let g' ← evalStep ls eqG.mvarId! "uir_exec"
  let some (_, e, _) := (← instantiateMVars (← g'.getType)).eq?
    | throwError "uir_exec: the step evaluated is not an equation"
  match ← resolve ls e with
  | .error c =>
    if steps = 0 then
      throwError "uir_exec: cannot decide the condition{indentExpr c}\nof the step from\
        {indentExpr s}"
    return [g]
  | .ok (r, p) =>
    unless isOutcome r do
      throwError "uir_exec: the step from{indentExpr s}\nevaluates to{indentExpr r}"
    unless ← isDefEq R r do throwError "uir_exec: the step's outcome does not match"
    let p ← match p with | some p => pure p | none => mkEqRefl r
    g'.assign (← mkExpectedTypeHint p (← g'.getType))
    let h ← instantiateMVars eqG
    if r.isAppOf ``Outcome.next then
      let tail ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Program.Exec #[P, D, r.appArg!, o])
      g.assign (← mkAppM ``Program.Exec.next #[h, tail])
      exec ls tail.mvarId! (fuel - 1) (steps + 1)
    else if r.isAppOf ``Outcome.done then
      unless ← isDefEq r.appArg! o do
        throwError "uir_exec: the program returns{indentExpr r.appArg!}\nnot{indentExpr o}"
      g.assign (← mkAppM ``Program.Exec.done #[h])
      return []
    else
      throwError "uir_exec: the step from{indentExpr s}\nis stuck"

end X86Proofs.CFG.Uir

namespace X86Proofs.CFG

open Lean Elab Tactic

/-- `uir_jumps [defs]`: a user program's blocks jump. Closes `P.runBlock D u = t` and
`P.step D s = t` (the block evaluated, its conditions split, each case by `cfg_close`),
`∃ u', P.runBlock D u = .jump u'` (the block evaluated, each case of its conditions a jump or
contradictory), and `Layout.exec_until`'s `hjumps`,
`∀ u, H u → ∃ u', P.runBlock D u = .jump u'` (one case per label, those `H` excludes closed by
`simp_all [defs]`). `defs` unfold in the evaluation and the contradictions. -/
syntax (name := uirJumps) "uir_jumps" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| uir_jumps $[[$ls,*]]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    Uir.jumps ls (← getMainGoal)
    replaceMainGoal []

/-- `uir_exec [defs]`: `P.Exec D s o`, a step at a time from `s` (`cfg_eval [defs]`), each
condition decided by evaluation or the context, until the program returns `o`, or a hypothesis
`P.Exec D s' o` closes it. It leaves `P.Exec D s' o` at a state `s'` whose step it cannot decide, or
after `uir_exec.maxSteps` steps. -/
syntax (name := uirExec) "uir_exec" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| uir_exec $[[$ls,*]]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    let left ← Uir.exec ls (← getMainGoal) (uir_exec.maxSteps.get (← getOptions)) 0
    replaceMainGoal left

end X86Proofs.CFG
