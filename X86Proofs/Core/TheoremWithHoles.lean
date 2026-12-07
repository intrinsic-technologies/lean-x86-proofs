import Lean

/-!
# `theorem_by`: a theorem whose statement its proof completes

`theorem` elaborates its statement before its proof, so a statement with holes is an error.
`theorem_by` is a general proof tool for a statement whose right side a tactic computes: the lifter
(`tools/lift`), for one, states a block's step equation with its right side left for `cfg_eval` and
`rfl` (`program.runBlock … = _`), and an effect's value lemma with its right side left for
`lift_value` (`Lift/Eval.lean`). As a `def` such a statement keeps its proof as its value, which a
consumer that reads every definition's value (and prints terms without sharing) has to read in
full. `theorem_by` adds it as a theorem:

```lean
theorem_by block_l1000_eval (code : CodeMap) (rax … : BitVec 64) … (mem : Ram) :
    program.runBlock (dialect code) ⟨.l1000, #v[⟨64, rax⟩, …], mem⟩ = _ := by
  cfg_eval
  rfl
```

It elaborates the binders, then the statement with holes allowed, then the proof against the
statement, which assigns the holes. Before the proof, each hole is abstracted over the binders
and the section variables (`?h` becomes `?h' x₁ … xₙ`), as the statement of
`def f xs := show T by tac` is: unifying a hole with a metavariable the proof creates then assigns
the new one, so a `refine` in the proof finds no new hole left. With every
metavariable instantiated, the statement must be a proposition with nothing left unassigned (an
unassigned hole is an error). The binders, the section variables the statement or the proof
uses, and the universe parameters (named by `.{u}` or `universe`, or left as `Sort _` and turned
into parameters) are abstracted, and the result is added as a `Declaration.thmDecl`: its
statement is the completed one, and its proof is not a definition's value. Modifiers (a doc
comment, attributes, `private`) are as for `theorem`, and `set_option … in` applies. Unlike
`theorem`, the binders do not bind implicit variables automatically, and the proof cannot refer
to the theorem.
-/

namespace X86Proofs

open Lean Elab Command Term Meta

/-- `theorem_by name binders : statement := proof`: a theorem whose statement may have holes
(`_`), which elaborating `proof` fills; the theorem states the completed statement. -/
syntax (name := theoremBy)
  declModifiers "theorem_by " declId ppIndent(declSig) " := " ppIndent(term) : command

@[command_elab theoremBy]
def elabTheoremBy : CommandElab := fun stx => do
  let `($mods:declModifiers theorem_by $declId:declId $sig:declSig := $proof) := stx
    | throwUnsupportedSyntax
  let modifiers ← elabModifiers mods
  let (binders, typeStx) := expandDeclSig sig
  runTermElabM fun vars => do
    let scopeLevelNames ← Term.getLevelNames
    let ⟨_, declName, allUserLevelNames, docString?⟩ ←
      Term.expandDeclId (← getCurrNamespace) scopeLevelNames declId modifiers
    addDeclarationRangesFromSyntax declName stx declId
    Term.withDeclName declName <| Term.withLevelNames allUserLevelNames <|
      Term.elabBinders binders.getArgs fun xs => do
        Term.applyAttributesAt declName modifiers.attrs .beforeElaboration
        let type ← Term.elabType typeStx
        Term.synthesizeSyntheticMVarsNoPostponing
        let type ← elimMVarDeps (vars ++ xs) (← instantiateMVars type)
        let value ← Term.elabTermEnsuringType proof type
        Term.synthesizeSyntheticMVarsNoPostponing
        let type ← instantiateMVars type
        let value ← instantiateMVars value
        unless ← isProp type do
          throwErrorAt typeStx "theorem_by: the statement is not a proposition{indentExpr type}"
        let used := (collectFVars (collectFVars {} type) value)
        let (_, _, vars) ← removeUnused vars used
        let xs := vars ++ xs
        let type ← Term.levelMVarToParam (← mkForallFVars xs type)
        let value ← Term.levelMVarToParam (← mkLambdaFVars xs value)
        let type ← instantiateMVars type
        let value ← instantiateMVars value
        let usedParams := collectLevelParams (collectLevelParams {} type) value |>.params
        let levelParams ← match sortDeclLevelParams scopeLevelNames allUserLevelNames usedParams with
          | .ok ps => pure ps
          | .error msg => throwErrorAt stx msg
        let decl := Declaration.thmDecl { name := declName, levelParams, type, value }
        Term.ensureNoUnassignedMVars decl
        addDecl decl
        Term.applyAttributesAt declName modifiers.attrs .afterTypeChecking
        addDocString' declName binders docString?
        Term.applyAttributesAt declName modifiers.attrs .afterCompilation
        withSaveInfoContext do
          Term.addTermInfo' declId (← mkConstWithLevelParams declName) (isBinder := true)
        enableRealizationsForConst declName

end X86Proofs
