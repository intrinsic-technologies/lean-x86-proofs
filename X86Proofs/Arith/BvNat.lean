import Lean
import X86Proofs.Arith.WideWords
import X86Proofs.Program.Compose
import X86Proofs.Refine.Lemma.Masks
import X86Proofs.Instructions.Setcc.Operation

/-!
# `bv_nat`: bit-vector arithmetic as natural numbers, where it does not wrap around

`bv_nat` rewrites a goal's bit-vector arithmetic as arithmetic on `toNat`, and drops each
`% 2 ^ w` whose dividend it can bound below `2 ^ w`. It bounds a term by its structure and by
hypotheses `a < c` or `a ≤ c` with a literal `c`. It reads the carries, borrows, high words and
double shifts of `X86Proofs/Arith/Carry.lean` as natural numbers. It is a best-effort normalizer
and leaves the rest of the goal to `omega`.

```lean
example (r g b : BitVec 32) (hr : r.toNat < 256) (hg : g.toNat < 256) (hb : b.toNat < 256) :
    ((r * 77 + g * 150 + b * 29) >>> 8).toNat = (r.toNat * 77 + g.toNat * 150 + b.toNat * 29) / 256 := by
  bv_nat
```
-/

namespace X86Proofs.BvNat

open Lean Meta Elab Tactic Simp

/-- An upper bound of a natural number: the bound as a term of literals (`bound`), its value, and a
proof that the number is at most the bound. -/
structure Bound where
  value : Nat
  bound : Expr
  proof : Expr
  deriving Inhabited

open X86Proofs.Refine.Masks (isLowMask maskRewrite)

open X86Proofs.NatLiteral (fitsBits productFits groundNat?)

private def fitsBound (n : Nat) : CoreM Bool :=
  return fitsBits n (← getRecordedOption exponentiation.threshold)

/-- Compare bounded terms using numerals for closed Nat arithmetic. Every replacement is
definitionally equal to the original, so a matching hypothesis supplies the proof directly. -/
private def literalKey (e : Expr) : MetaM Expr := do
  let oversized ← NatLiteral.oversizedTerms e
  Core.transform e (pre := fun t => do
    if oversized.contains t then return .done t
    if !t.hasFVar && !t.hasMVar && !t.hasLooseBVars then
      if let some n ← groundNat? t then return .done (mkNatLit n)
    return .continue)

private def sameBoundTerm (a b : Expr) : MetaM Bool := do
  if a == b then return true
  if a.hasFVar != b.hasFVar then return false
  if a.hasFVar && a.getAppFn.isConst && a.getAppFn != b.getAppFn then return false
  return (← literalKey a) == (← literalKey b)

simproc_decl reduceLiteralSub ((_ : Nat) - (_ : Nat)) := WideWords.reduceNatLiterals

/-- Canonicalize literal radices in operands as well as moduli (for example, in a quotient). -/
simproc_decl reduceLiteralPow ((_ : Nat) ^ (_ : Nat)) := fun e => do
  let some k ← groundNat? e (warning := false) | return .continue
  let rhs := mkNatLit k
  return .done { expr := rhs, proof? := ← mkExpectedTypeHint (← mkEqRefl rhs) (mkNatEq e rhs) }

/-- Prove a literal inequality already checked by the caller, using the standard Nat decider. -/
private def proveNatLT (a b : Expr) : Expr :=
  mkApp3 (mkConst ``of_decide_eq_true) (mkApp2 (mkConst ``Nat.lt) a b)
    (mkApp2 (mkConst ``Nat.decLt) a b) eagerReflBoolTrue

private def natHAndInst : Expr :=
  mkApp2 (mkConst ``instHAndOfAndOp [0]) Nat.mkType (mkConst ``Nat.instAndOp)

/-- Read a standard Nat bound whose left side is of interest to the caller. -/
private def localBound? (d : LocalDecl) (accept : Expr → MetaM Bool) : MetaM (Option (Expr × Bound)) := do
  if d.isImplementationDetail then return none
  match (← instantiateMVars d.type).getAppFnArgs with
  | (``LT.lt, #[_, inst, a, c]) =>
    unless (← accept a) && (← matchesInstance inst Nat.mkInstLT) do return none
    let some (k + 1) ← groundNat? c | return none
    unless ← fitsBound k do return none
    return some (a, ⟨k, mkNatSub c (mkNatLit 1),
      mkApp3 (mkConst ``Nat.le_sub_one_of_lt) a c d.toExpr⟩)
  | (``LE.le, #[_, inst, a, c]) =>
    unless (← accept a) && (← matchesInstance inst Nat.mkInstLE) do return none
    let some k ← groundNat? c | return none
    unless ← fitsBound k do return none
    return some (a, ⟨k, c, d.toExpr⟩)
  | _ => return none

/-- The least bound on `e` among the hypotheses `e < c` and `e ≤ c` with `c` a literal. -/
def hypBound (e : Expr) : MetaM (Option Bound) := do
  let mut best : Option Bound := none
  for d in ← getLCtx do
    let some (_, b) ← localBound? d (sameBoundTerm e) | continue
    if best.isNone || b.value < best.get!.value then best := some b
  return best

/-- The bounds found so far, by term. -/
abbrev BoundM := MonadCacheT Expr (Option Bound) MetaM

/-- An upper bound on the natural number `e`, from its literals, its operations and the
hypotheses on it or its subterms. Each term is bounded once. -/
partial def boundM (e : Expr) : BoundM (Option Bound) := checkCache e fun _ => do
  if let some k ← groundNat? e then
    if ← fitsBound k then
      return some ⟨k, e, mkApp (mkConst ``Nat.le_refl) e⟩
  return Option.merge (fun b h => if h.value < b.value then h else b)
    (← structuralBound e) (← hypBound e)
where
  structuralBound (e : Expr) : BoundM (Option Bound) := do
    match e.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, inst, a, b]) =>
      unless ← matchesInstance inst Nat.mkInstHAdd do return none
      let some ba ← boundM a | return none
      let some bb ← boundM b | return none
      let sum := ba.value + bb.value
      unless ← fitsBound sum do return none
      return some ⟨sum, mkNatAdd ba.bound bb.bound,
        ← mkAppM ``Nat.add_le_add #[ba.proof, bb.proof]⟩
    | (``HMul.hMul, #[_, _, _, inst, a, b]) =>
      unless ← matchesInstance inst Nat.mkInstHMul do return none
      let some ba ← boundM a | return none
      let some bb ← boundM b | return none
      unless productFits ba.value bb.value (← getRecordedOption exponentiation.threshold) do return none
      return some ⟨ba.value * bb.value, mkNatMul ba.bound bb.bound,
        ← mkAppM ``Nat.mul_le_mul #[ba.proof, bb.proof]⟩
    | (``HDiv.hDiv, #[_, _, _, inst, a, c]) =>
      unless ← matchesInstance inst Nat.mkInstHDiv do return none
      let some k ← groundNat? c | return none
      let some ba ← boundM a | return none
      return some ⟨ba.value / k, mkApp2 (mkConst ``Nat.div) ba.bound c,
        ← mkAppOptM ``Nat.div_le_div_right #[none, none, some c, some ba.proof]⟩
    | (``HMod.hMod, #[_, _, _, inst, a, c]) =>
      unless ← matchesInstance inst Nat.mkInstHMod do return none
      let some k ← groundNat? c | return none
      if k = 0 then return none
      if let some ba ← boundM a then
        if ba.value < k then
          return some ⟨ba.value, ba.bound,
            ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.mod_le #[a, c], ba.proof]⟩
      unless ← fitsBound (k - 1) do return none
      let pos := proveNatLT (mkNatLit 0) c
      return some ⟨k - 1, mkNatSub c (mkNatLit 1),
        ← mkAppM ``Nat.le_sub_one_of_lt #[← mkAppM ``Nat.mod_lt #[a, pos]]⟩
    | (``HSub.hSub, #[_, _, _, inst, a, b]) =>
      unless ← matchesInstance inst Nat.mkInstHSub do return none
      let some ba ← boundM a | return none
      return some ⟨ba.value, ba.bound,
        ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.sub_le #[a, b], ba.proof]⟩
    | (``BitVec.toNat, #[w, x]) =>
      let radix := mkNatPow (mkNatLit 2) w
      let some k ← groundNat? radix (warning := false) | return none
      return some ⟨k - 1, mkNatSub radix (mkNatLit 1),
        ← mkAppM ``Nat.le_sub_one_of_lt #[← mkAppM ``BitVec.isLt #[x]]⟩
    | (``Bool.toNat, #[b]) =>
      unless ← fitsBound 1 do return none
      return some ⟨1, mkNatLit 1, mkApp (mkConst ``Bool.toNat_le) b⟩
    | (``HAnd.hAnd, #[_, _, _, inst, a, b]) =>
      unless ← matchesInstance inst natHAndInst do return none
      let left := (← boundM a).map (·, ``Nat.and_le_left)
      let right := (← boundM b).map (·, ``Nat.and_le_right)
      let some (best, side) := Option.merge (fun l r => if l.1.value ≤ r.1.value then l else r)
        left right | return none
      let le ← mkAppOptM side #[some a, some b]
      return some { best with proof := ← mkAppM ``Nat.le_trans #[le, best.proof] }
    | _ => return none

/-- An upper bound on the natural number `e` (`boundM`). -/
def bound (e : Expr) : MetaM (Option Bound) := (boundM e).run

/-- A narrower remainder equals a wider one when the wider value fits. -/
theorem mod_eq_of_bounded_mod {a m n b : Nat} (dvd : n % m = 0) (h : a % n ≤ b) (lt : b < m) :
    a % m = a % n :=
  (Nat.mod_mod_of_dvd a (Nat.dvd_of_mod_eq_zero dvd)).symm.trans
    (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h lt))

private structure RemainderBound where
  term : Expr
  modulus : Nat
  upper : Bound
  deriving Inhabited

private def remainderBound? (d : LocalDecl) (accept : Expr → MetaM Bool) :
    MetaM (Option RemainderBound) := do
  let some (r, b) ← localBound? d (fun r => do
    let_expr HMod.hMod _ _ _ inst a _ := r | return false
    unless ← matchesInstance inst Nat.mkInstHMod do return false
    accept a) | return none
  let some j ← groundNat? r.appArg! | return none
  return some ⟨r, j, b⟩

private def RemainderBound.fits (r : RemainderBound) (k : Nat) : Bool :=
  r.upper.value < k && k < r.modulus && r.modulus % k == 0

/-- Proof that narrowing this remainder to the given divisor leaves its value unchanged. -/
private def RemainderBound.eqNarrow (r : RemainderBound) (m : Expr) : MetaM Expr := do
  return mkAppN (mkConst ``mod_eq_of_bounded_mod)
    #[r.term.getArg! 4, m, r.term.appArg!, r.upper.bound, ← mkEqRefl (mkNatLit 0),
      r.upper.proof, proveNatLT r.upper.bound m]

/-- Use the tightest bound on an equal wider remainder. Break ties in favor of the largest
modulus so successive narrowings share the same representative. -/
simproc_decl widenBoundedMod ((_ : Nat) % (_ : Nat)) := fun e => do
  let_expr HMod.hMod _ _ _ inst a m := e | return .continue
  unless ← matchesInstance inst Nat.mkInstHMod do return .continue
  let some k ← groundNat? m | return .continue
  let mut best : Option RemainderBound := none
  for d in ← getLCtx do
    let some r ← remainderBound? d (sameBoundTerm a) | continue
    unless r.fits k do continue
    if let some prev := best then
      if prev.upper.value < r.upper.value ||
          (prev.upper.value == r.upper.value && r.modulus ≤ prev.modulus) then continue
    best := some r
  let some r := best | return .continue
  return .done { expr := mkApp r.term.appFn! (mkNatLit r.modulus), proof? := ← r.eqNarrow m }

/-- Normalize the dividend of every remainder bound, retaining its outer modulus. Group these
facts by their new dividends and propagate improvements along exact narrowings. Keep the
sources in scope until further changes of dividend have also been accounted for. -/
private def shareRemainderBounds (g : MVarId) (hyps : Array FVarId) (normalize : Expr → MetaM Result) :
    MetaM (Array FVarId × MVarId) := g.withContext do
  let mut existing : Std.HashMap (Expr × Nat) Nat := {}
  let mut groups : Std.HashMap Expr (Std.HashMap Nat RemainderBound) := {}
  for h in hyps do
    let some r ← remainderBound? (← h.getDecl) (fun _ => pure true) | continue
    let dividend := r.term.getArg! 4
    let original := (← literalKey dividend, r.modulus)
    existing := existing.alter original (fun prev => some (min r.upper.value (prev.getD r.upper.value)))
    let d ← normalize dividend
    let key ← literalKey d.expr
    let group := groups[key]?.getD {}
    if let some prev := group[r.modulus]? then
      if prev.upper.value ≤ r.upper.value then continue
    let term ← Simp.mkCongrFun (← Simp.mkCongrArg r.term.appFn!.appFn! d) r.term.appArg!
    let mut upper := r.upper
    if let some eq := term.proof? then
      let le ← mkAppM ``Nat.le_of_eq #[← mkEqSymm eq]
      upper := { upper with proof := ← mkAppM ``Nat.le_trans #[le, upper.proof] }
    groups := groups.insert key (group.insert r.modulus { r with term := term.expr, upper })
  let mut extra : Array Hypothesis := #[]
  for (key, group) in groups do
    let mut bounds := group
    repeat
      let mut changed := false
      for (n, r) in bounds do
        let mut upper := r.upper
        for (m, source) in bounds do
          unless source.upper.value < upper.value do continue
          let eq ← if r.fits m then mkEqSymm (← r.eqNarrow source.term.appArg!)
            else if source.fits n then source.eqNarrow r.term.appArg!
            else continue
          let le ← mkAppM ``Nat.le_of_eq #[eq]
          upper := { source.upper with proof := ← mkAppM ``Nat.le_trans #[le, source.upper.proof] }
        if upper.value < r.upper.value then
          bounds := bounds.insert n { r with upper }
          changed := true
      unless changed do break
    for (n, r) in bounds do
      if let some prev := existing[(key, n)]? then
        if prev ≤ r.upper.value then continue
      extra := extra.push {
        userName := ← mkFreshUserName `hbound
        type := mkNatLE r.term r.upper.bound
        value := r.upper.proof }
  g.assertHypotheses extra

/-- Normalize a literal modulus and use any bound that makes the narrowing exact. -/
simproc_decl modOfBound ((_ : Nat) % (_ : Nat)) := fun e => do
  let_expr HMod.hMod _ _ _ inst a m := e | return .continue
  unless ← matchesInstance inst Nat.mkInstHMod do return .continue
  let some k ← groundNat? m | return .continue
  if let some ba ← bound a then
    if ba.value < k then
      let lt := proveNatLT ba.bound m
      let proof ← mkAppM ``Nat.mod_eq_of_lt #[← mkAppM ``Nat.lt_of_le_of_lt #[ba.proof, lt]]
      return .done { expr := a, proof? := proof }
  let numeral := mkNatLit k
  if m == numeral then return .continue
  let rhs := mkApp e.appFn! numeral
  return .visit { expr := rhs, proof? := ← mkExpectedTypeHint (← mkEqRefl rhs) (mkNatEq e rhs) }

/-- Use the shared low-mask rewrite when its exponent fits the tactic's limit.
A zero mask works at every threshold, on either side of the standard Nat AND. -/
simproc_decl andMask ((_ : Nat) &&& (_ : Nat)) := fun e => do
  let_expr HAnd.hAnd _ _ _ inst x y := e | return .continue
  unless ← matchesInstance inst natHAndInst do return .continue
  let lowMask? (e : Expr) : MetaM (Option Nat) := do
    let some m ← groundNat? e | return none
    unless (← fitsBound m) && isLowMask m do return none
    return some m
  let (x, mask, m, swap) ←
    if let some m ← lowMask? y then pure (x, y, m, false)
    else if let some m ← lowMask? x then pure (y, x, m, true)
    else return .continue
  if m == 0 then
    let p ← mkAppM (if swap then ``Nat.zero_and else ``Nat.and_zero) #[x]
    return .done { expr := mkNatLit 0, proof? := p }
  let some (rhs, p) ← maskRewrite x mask m swap | return .continue
  return .visit { expr := rhs, proof? := p }

/-- A byte that is `1` when `c` holds and `0` otherwise (what `setcc` writes) is `c` as a number.
Stated for any instance deciding `c = true`: a step equation's may still mention the condition in
the form it had before the condition itself was rewritten. -/
theorem toNat_ite_one_zero {n : Nat} (hn : 0 < n) (c : Bool) {d : Decidable (c = true)} :
    (@ite _ (c = true) d (BitVec.ofNat n 1) (BitVec.ofNat n 0)).toNat = c.toNat := by
  cases c <;> simp [BitVec.toNat_ofNat, Nat.one_mod_two_pow hn]

theorem setccSpec_toNat (c : Bool) : (setccSpec c).toNat = c.toNat := by
  cases c <;> rfl

/-- The low byte of a register whose low byte was written (`setcc`, an 8-bit move): the byte. -/
theorem toNat_mergeGPR8_mod (v : BitVec 8) (x : BitVec 64) :
    (mergeGPR 8 v x).toNat % 2 ^ 8 = v.toNat := by
  rw [← BitVec.toNat_setWidth, setWidth_mergeGPR8]

-- Also index the rule by the normalized modulus.
private theorem toNat_mergeGPR8_mod_256 (v : BitVec 8) (x : BitVec 64) :
    (mergeGPR 8 v x).toNat % 256 = v.toNat := toNat_mergeGPR8_mod v x

/-- `(if c = true then 1 else 0).toNat` (words of any positive literal width) is `c.toNat`, whatever
instance decides `c = true` (`toNat_ite_one_zero`; matched by shape, as a step equation's instance
may state the condition in an earlier form that is equal only by unfolding). -/
simproc_decl iteOneZero (BitVec.toNat _) := fun e => do
  let_expr BitVec.toNat n x := e | return .continue
  let_expr ite _ p d a b := x | return .continue
  let_expr Eq _ c t := p | return .continue
  unless t.isConstOf ``Bool.true do return .continue
  let_expr BitVec.ofNat _ one := a | return .continue
  let_expr BitVec.ofNat _ zero := b | return .continue
  unless (← groundNat? one) == some 1 && (← groundNat? zero) == some 0 do return .continue
  let some w ← groundNat? n | return .continue
  unless 0 < w do return .continue
  let hn := proveNatLT (mkNatLit 0) n
  return .done { expr := ← mkAppM ``Bool.toNat #[c],
                 proof? := mkAppN (mkConst ``toNat_ite_one_zero) #[n, hn, c, d] }

/-- Put commutative Nat operations in the same operand order in bounds and goals. -/
private def orderOperands (standardInst : Expr) (comm : Name) : Simp.Simproc := fun e => do
  let .app (.app (.app op inst) a) b := e | return .continue
  if a == b then return .continue
  unless ← matchesInstance inst standardInst do return .continue
  unless (← literalKey b).lt (← literalKey a) do return .continue
  return .visit { expr := mkApp3 op inst b a, proof? := mkApp2 (mkConst comm) a b }

simproc_decl addOrder ((_ : Nat) + (_ : Nat)) := orderOperands Nat.mkInstHAdd ``Nat.add_comm
simproc_decl mulOrder ((_ : Nat) * (_ : Nat)) := orderOperands Nat.mkInstHMul ``Nat.mul_comm
simproc_decl andOrder ((_ : Nat) &&& (_ : Nat)) := orderOperands natHAndInst ``Nat.and_comm

/-- The products of two non-literals in `e` that are in scope in the main goal.
`omega` takes each as an atom and needs a hypothesis about its size. -/
def products (e : Expr) (found : Array Expr := #[]) : MetaM (Array Expr) := do
  let acc ← IO.mkRef found
  -- Use the same literal keys as hypothesis lookup for products found in this call.
  (← literalKey e).forEach fun x => do
    let_expr HMul.hMul _ _ _ inst a b := x | return
    if x.hasLooseBVars then return
    unless ← matchesInstance inst Nat.mkInstHMul do return
    if (← groundNat? a).isSome || (← groundNat? b).isSome then return
    acc.modify fun xs => if xs.contains x then xs else xs.push x
  acc.get

/-- Whether a hypothesis bounds a word's or a natural number's value: `a < c` or `a ≤ c` on
`Nat` or on bit-vectors. -/
def isBoundHyp (t : Expr) : MetaM Bool := do
  match t.getAppFnArgs with
  | (``LT.lt, #[α, inst, _, _]) => standardOrder α inst Nat.mkInstLT ``instLTBitVec
  | (``LE.le, #[α, inst, _, _]) => standardOrder α inst Nat.mkInstLE ``instLEBitVec
  -- an equation of natural numbers (`(a - b).toNat = c.toNat`), so that it stays in the form the
  -- goal is put in and `omega` can use it with the goal
  | (``Eq, #[α, _, _]) => return (← whnfR α).isConstOf ``Nat
  | _ => return false
where
  standardOrder (α inst nat : Expr) (bv : Name) : MetaM Bool := do
    let α ← whnfR α
    if α.isConstOf ``Nat then return ← matchesInstance inst nat
    let some w := α.app1? ``BitVec | return false
    matchesInstance inst (mkApp (mkConst bv) w)

end X86Proofs.BvNat

open X86Proofs.BvNat in
/-- Normalize word arithmetic as `toNat`, dropping `% 2 ^ w` where bounds show the value fits.
Use `bv_nat` as a heuristic normalizer before a decision procedure such as `omega`. It targets
arithmetic left by a lifted block, with words up to a few hundred bits, literal shift counts,
and masks and divisors of ordinary size.

The size budget for closed numeric evaluation is best effort. Huge or deeply nested literal
expressions, such as towers of powers or nested shifts of literals, can still slow the tactic,
exhaust memory, or leave unrelated parts of the goal unnormalized. See `X86Proofs/Arith/BvNat.lean`. -/
syntax (name := bvNat) "bv_nat" : tactic

open Lean Elab Tactic Meta in
@[tactic bvNat] def X86Proofs.BvNat.evalBvNat : Tactic := fun _ => do
  -- Trying the word lemma on a Nat equality can reduce its operands during unification.
  withMainContext do
    if let some (α, _, _) := (← whnfR (← getMainTarget)).eq? then
      if (← whnfR α).isAppOf ``BitVec then
        evalTactic (← `(tactic| apply BitVec.eq_of_toNat_eq))
  withMainContext do
    -- Retain the rewrite lemmas in the proof. Reconstructing their equalities by
    -- definitional reduction can force a radix that bound inference left symbolic.
    let { ctx, simprocs, dischargeWrapper, .. } ← mkSimpContext (← `(tactic|
      simp -failIfUnchanged -implicitDefEqProofs (disch := decide) only [
        BitVec.toNat_add, BitVec.toNat_mul,
        BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_udiv, BitVec.toNat_umod,
        BitVec.toNat_setWidth, WideWords.toNat_append_add, BitVec.extractLsb'_toNat,
        BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat, BitVec.toNat_and,
        BitVec.lt_def, BitVec.le_def, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
        X86Proofs.addSpec_carry, X86Proofs.adcSpec_carry, BitVec.toNat_sub, X86Proofs.cmpSpec_borrow,
        X86Proofs.subSpec_borrow, X86Proofs.sbbSpec_borrow, X86Proofs.mulResult_snd_toNat,
        X86Proofs.shldResult_toNat, X86Proofs.shrdResult_toNat, iteOneZero, setccSpec_toNat,
        toNat_mergeGPR8_mod, toNat_mergeGPR8_mod_256, reduceLiteralSub, reduceLiteralPow,
        andMask, Nat.zero_mod, Nat.mod_zero, Nat.mod_mod_of_dvd, addOrder, andOrder, mulOrder,
        widenBoundedMod, modOfBound]))
      (eraseLocal := false)
    let lctx ← getLCtx
    let mut hyps := #[]
    for d in lctx do
      unless d.isImplementationDetail do
        if ← isBoundHyp (← instantiateMVars d.type) then
          hyps := hyps.push d.fvarId
    dischargeWrapper.with fun discharge? => liftMetaTactic fun g => do
      let discharge := WideWords.dischargeNatLiterals (discharge?.getD Simp.dischargeDefault?)
      let normalize (e : Expr) (active : Simp.SimprocsArray) :=
        NatLiteral.simp e ctx (Simp.mkMethods active discharge false)
      let mut g := g
      let mut current := hyps
      for active in #[simprocs.erase ``widenBoundedMod, simprocs] do
        repeat
          unless active.isErased ``widenBoundedMod do
            -- A newly shared fact can change the representative inside another dividend.
            -- Finish sharing before allowing any bound's outer remainder to be rewritten.
            repeat
              let (extra, next) ← shareRemainderBounds g current (normalize · active)
              if extra.isEmpty then break
              current := current ++ extra
              g := next
          let mut normalized := #[]
          for h in current do
            let lctx := (← g.getDecl).lctx
            let some (h', next) ← g.withContext (do
              let type ← instantiateMVars (← h.getType)
              applySimpResultToLocalDecl g h (← normalize type active) true) | return []
            g := next
            -- A replacement moves to the end of the context. Keep a hidden bound hidden.
            if h' != h && (lctx.getRoundtrippingUserName? h).isNone then
              g ← g.rename h' (← mkFreshUserName (lctx.get! h).userName)
            normalized := normalized.push h'
          -- A new bound can remove a remainder in an earlier hypothesis. Simplification
          -- preserves the FVarId exactly when the hypothesis type stays the same.
          if normalized == current then break
          current := normalized
      let some target ← g.withContext (do
        let type ← instantiateMVars (← g.getType)
        let r ← normalize type simprocs
        if r.expr.isTrue then
          g.assign (← mkOfEqTrue (← r.getProof))
          return none
        return some (← applySimpResultToTarget g type r)) | return []
      target.withContext do
        let mut ps ← products (← instantiateMVars (← target.getType))
        for h in current do
          ps ← products (← instantiateMVars (← h.getType)) ps
        let hs : Array Hypothesis ← MonadCacheT.run <| ps.filterMapM fun p => do
          let some b ← boundM p | return none
          if let some h ← hypBound p then
            if h.value ≤ b.value then return none
          return some { userName := ← mkFreshUserName `hprod,
                        type := mkNatLE p b.bound, value := b.proof }
        let (_, next) ← target.assertHypotheses hs
        return [next]
