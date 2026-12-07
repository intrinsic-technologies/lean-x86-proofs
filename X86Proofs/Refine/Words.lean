import X86Proofs.Refine.Tactic

/-!
# `words_intro` and `words_close`: words in memory by hand

`x86_refine`'s handling of words (`WordsAt mem base w vals`, `Refine/Store.lean`: the `n` words of
`w` bits at `base` are `vals`), as two tactics for a proof by hand (a block evaluated without a
layout, an array of a cipher's state, limbs, key words):

- `words_intro h`, for `h : WordsAt m base w vals` (or a `words` atom's `Atom.Holds`): the words as
  facts, `h` kept. At a literal count `n`, one equation per word, `h_0` … `h_{n-1}`,
  `memLoad m a w = vals[i]`, each address as `x86_refine` normalizes one (`base`, `base + 4`,
  `rsp - 0xac`: `wordAddr` unfolded and the offsets folded) and a literal vector's word read
  (`normWords`). At any other count (a buffer of run-time length) one fact for every index,
  `h_i : ∀ i (hi : i < n), memLoad m (base + ofNat (k * i)) w = vals[i]`, `k` the word's bytes
  (`base + ofNat i` for bytes): the form `x86_refine` reads a load at a run-time index in
  (`wordsLoad?`).
- `words_close [lemmas]` proves `WordsAt m base w vals` (or a `words` atom's `Holds`) as
  `x86_refine` closes a `words` atom (`closeWords`): an assumption; from an earlier `WordsAt`
  along stores (`WordsAt.write_set'` for a store of a word, at a literal or a run-time index,
  `WordsAt.write_apart` for one apart) or a frame (`WordsAt.of_frame`); else word by word
  (`closeWordsEach`; at a count that is not a literal, for every index, `closeWordsAll`), each
  word's load in the normal form (`refine_norm`), read from the context's facts, and closed as a
  value. The facts: equations of loads (`memLoad m a w = v`, their addresses normalized as the
  words' are) and atoms (`Atom.All`, `Atom.Holds`, read with `refine_layout` and `lemmas`), split as
  `x86_refine` splits a location's (`introAtoms`: a `mem` atom an equation, a `words` atom its
  words). `lemmas` unfold `vals` (a definition of a vector literal) and the atoms' definitions, and
  rewrite the values. It fails, the state unchanged, if a word is left.
-/

namespace X86Proofs.Refine

open Lean Meta Elab Tactic
open Tactic

namespace Words

/-- Whether `t` is an equation of a load, `memLoad m a w = v`. -/
def isLoadEq (t : Expr) : Bool :=
  match t.eq? with
  | some (_, lhs, _) => lhs.isAppOfArity ``memLoad 5
  | none => false

/-- The context's hypotheses whose type satisfies `p`. -/
def hypsWhere (p : Expr → Bool) : MetaM (Array FVarId) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if p (← instantiateMVars d.type) then out := out.push d.fvarId
  return out

/-- The context's facts as `x86_refine` reads them (`introduced`, `.rewrite`): each hypothesis of
atoms (`Atom.All`, `Atom.Holds`) copied, read with `refine_layout` and `lemmas`, and split
(`introAtoms`, its hypotheses `wfact<j>_<k>` and `word<k>`); then each equation of a load, its
address normalized as a word's is (`Shared.words`), recorded as an equation the normal form rewrites
with. -/
def introFacts (S : Shared) (lemmas : SimpArgs) : TacticM Unit := do
  let atomHyps ← withMainContext <| hypsWhere fun t =>
    t.isAppOf ``Atom.All || t.isAppOf ``Atom.Holds
  let mut j := 0
  for fv in atomHyps do
    if (← getGoals).isEmpty then return
    let name ← withMainContext (freshName "wfacts")
    withMainContext do
      let d ← fv.getDecl
      let (_, g) ← (← getMainGoal).assertHypotheses
        #[{ userName := name, type := d.type, value := d.toExpr }]
      replaceMainGoal [g]
    evalTactic (← `(tactic| try simp only [refine_layout, $lemmas,*] at $(mkIdent name):ident))
    if (← getGoals).isEmpty then return
    withMainContext do
      let some d := (← getLCtx).findFromUserName? name | return
      let names ← introAtoms d.fvarId s!"wfact{j}_"
      withMainContext (registerNames .rewrite names)
    j := j + 1
  if (← getGoals).isEmpty then return
  withMainContext do
    let ids ← hypsWhere isLoadEq
    let (r, _) ← simpGoal (← getMainGoal) S.words.1 S.words.2 (simplifyTarget := false)
      (fvarIdsToSimp := ids)
    match r with
    | none => replaceMainGoal []
    | some (_, g) => replaceMainGoal [g]
  if (← getGoals).isEmpty then return
  withMainContext do
    let ids ← hypsWhere isLoadEq
    introduced.modify fun m => ids.foldl (fun m i => m.insert i .rewrite) m

end Words

/-- `words_intro h`: the words `h : WordsAt m base w vals` states, as facts beside `h`: at a literal
count, `h_0` … `h_{n-1}`, word `i`'s load `memLoad m a w = vals[i]`, its address normalized
(`base + 4`, `rsp - 0xac`) and a literal vector's word read; at another count, `h_i : ∀ i
(hi : i < n), memLoad m (base + ofNat (k * i)) w = vals[i]` (`k` the word's bytes; `base + ofNat i`
for bytes). -/
syntax (name := wordsIntro) "words_intro " ident : tactic

elab_rules : tactic
  | `(tactic| words_intro $h:ident) => do
    let d ← withMainContext <| getLocalDeclFromUserName h.getId
    if (← instantiateMVars d.type).isAppOf ``Atom.Holds then
      evalTactic (← `(tactic| simp only [refine_layout] at $h:ident))
    withMainContext do
      let d ← getLocalDeclFromUserName h.getId
      let t ← instantiateMVars d.type
      unless t.isAppOfArity ``WordsAt 5 do
        throwError "words_intro: `{h.getId}` is not a `WordsAt` fact{indentExpr t}"
      let (facts, perWord) ← wordFacts d.toExpr t
      let mut hs : Array Hypothesis := #[]
      for v in facts do
        let nm := h.getId.appendAfter (if perWord then s!"_{hs.size}" else "_i")
        hs := hs.push { userName := nm, type := ← inferType v, value := v }
      let (_, g) ← (← getMainGoal).assertHypotheses hs
      replaceMainGoal [g]
      if perWord then normWords (hs.map (·.userName))

/-- `words_close [lemmas]`: `WordsAt m base w vals` (or a `words` atom's `Holds`) as `x86_refine`
closes a `words` atom: an assumption, from an earlier `WordsAt` along stores or a frame, or word by
word (for every index at a count that is not a literal), each word's load read from the context's
equations of loads and atoms (`Words.introFacts`) and closed as a value; `lemmas` unfold `vals` and
the atoms' definitions. It fails, the state unchanged, if a word is left. -/
syntax (name := wordsClose) "words_close" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| words_close $[[$ls,*]]?) => do
    let lemmas := ls.map (·.getElems) |>.getD #[]
    let s ← saveState
    try
      let S ← Shared.new lemmas
      let some g ← simpShallow S.layout (← getMainGoal) | replaceMainGoal []
      replaceMainGoal [g]
      let ty ← withMainContext do return (← instantiateMVars (← getMainTarget)).consumeMData
      unless ty.isAppOfArity ``WordsAt 5 do
        throwError "words_close: not a `WordsAt` goal{indentExpr ty}"
      Words.introFacts S lemmas
      if (← getGoals).isEmpty then return
      let g ← getMainGoal
      unless ← closeWords S g do
        throwError "words_close: could not prove the words{indentExpr ty}"
      replaceMainGoal []
    catch ex =>
      s.restore
      throw ex

end X86Proofs.Refine
