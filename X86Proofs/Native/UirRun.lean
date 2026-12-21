import X86Proofs.Native
import X86Proofs.Uir.Refine.Eval

/-!
# `uir_run`, natively: a block of a UIR program run by the native library

The Lean side of the native tactic `uir_run`, a native
version of `UirEval.runBlock` (`Uir/Refine/Eval.lean`). `Native.uirRun? lhs discharge` has
`UirEval.runBlock`'s result (the transfer of
`lhs = program.runBlock Uir.dialect ⟨label, args, mem⟩`, a proof of `lhs = transfer`, the counts),
or `none` where the native evaluator fails (its message in `X86TAC_DEBUG`'s log and
`trace.native`): the caller then runs Lean's evaluator, which also reports what is the UIR's own
fault (a trap, a side condition that does not hold).

What Lean does here, and the native library does not:

* the location is read as `UirEval.runBlock` reads it: the arguments and the memory's objects in
  the evaluator's normal form (`UirEval.canonVal`, `memParts`: reducible definitions of the layout
  unfolded, which native code has no environment to do);
* the **templates**: every term the evaluator builds with an instance (`a + b` on `BitVec w`,
  `l[o]?`, `ite`, …) is elaborated once (`mkAppM`, as the Lean evaluator does), as a function of
  its operands, and given to the native library, which instantiates it. So the transfer is the
  term Lean's evaluator returns, instance for instance;
* the **side conditions** (where the UIR would trap) come back as propositions, and are proved as
  the Lean evaluator proves them (`UirEval.side`: decided if closed, else `discharge`); the
  native proof refers to proof `i` as the free variable `_uir_side.i`, replaced here (no `fun`
  around the proof, whose cost in the kernel is known). One that is not proved fails the native run.

The kernel checks the proof with the theorem, as any tactic's; `set_option native.check true`
checks it here.
-/

namespace X86Proofs.Native

open Lean Meta X86Proofs X86Proofs.CFG
open X86Proofs.Uir hiding Expr

/-- The terms `uir_run` builds with instances, each a function of its operands (the module doc). -/
def uirRunTemplates : MetaM (Array (Name × Expr)) := do
  let natT := mkConst ``Nat
  let valT := mkConst ``Val
  let bv (w : Expr) := mkApp (mkConst ``BitVec) w
  let lam (xs : Array Expr) (e : MetaM Expr) : MetaM Expr := do
    instantiateMVars (← mkLambdaFVars xs (← e))
  let mut out : Array (Name × Expr) := #[]
  -- two words of one width
  for (key, f) in [(`add, ``HAdd.hAdd), (`sub, ``HSub.hSub), (`mul, ``HMul.hMul),
      (`and, ``HAnd.hAnd), (`or, ``HOr.hOr), (`xor, ``HXor.hXor), (`udiv, ``HDiv.hDiv),
      (`urem, ``HMod.hMod), (`beq, ``BEq.beq), (`bne, ``bne)] do
    out := out.push (key, ← withLocalDeclD `w natT fun w => withLocalDeclD `a (bv w) fun a =>
      withLocalDeclD `b (bv w) fun b => lam #[w, a, b] (mkAppM f #[a, b]))
  for (key, f) in [(`not, ``Complement.complement), (`neg, ``Neg.neg)] do
    out := out.push (key, ← withLocalDeclD `w natT fun w => withLocalDeclD `a (bv w) fun a =>
      lam #[w, a] (mkAppM f #[a]))
  -- a word and a number
  for (key, f) in [(`shl, ``HShiftLeft.hShiftLeft), (`lshr, ``HShiftRight.hShiftRight)] do
    out := out.push (key, ← withLocalDeclD `w natT fun w => withLocalDeclD `a (bv w) fun a =>
      withLocalDeclD `n natT fun n => lam #[w, a, n] (mkAppM f #[a, n]))
  -- two numbers
  for (key, f) in [(`natMul, ``HMul.hMul), (`natShr, ``HShiftRight.hShiftRight), (`bneNat, ``bne)] do
    out := out.push (key, ← withLocalDeclD `a natT fun a => withLocalDeclD `b natT fun b =>
      lam #[a, b] (mkAppM f #[a, b]))
  out := out.push (`decLt, ← withLocalDeclD `a natT fun a => withLocalDeclD `b natT fun b =>
    lam #[a, b] (do mkDecide (← mkLt a b)))
  out := out.push (`append, ← withLocalDeclD `w natT fun w => withLocalDeclD `w' natT fun w' =>
    withLocalDeclD `a (bv w) fun a => withLocalDeclD `c (bv w') fun c =>
      lam #[w, w', a, c] (mkAppM ``HAppend.hAppend #[a, c]))
  let type := mkSort Level.one
  out := out.push (`ite, ← withLocalDeclD `α type fun α => withLocalDeclD `b (mkConst ``Bool) fun b =>
    withLocalDeclD `x α fun x => withLocalDeclD `y α fun y =>
      lam #[α, b, x, y] (do mkAppM ``ite #[← mkEq b (mkConst ``Bool.true), x, y]))
  out := out.push (`listAppend, ← withLocalDeclD `α type fun α =>
    withLocalDeclD `l (mkApp (mkConst ``List [Level.zero]) α) fun l =>
    withLocalDeclD `l' (mkApp (mkConst ``List [Level.zero]) α) fun l' =>
      lam #[α, l, l'] (mkAppM ``HAppend.hAppend #[l, l']))
  let optVal := mkApp (mkConst ``Option [Level.zero]) valT
  out := out.push (`getElem?, ← withLocalDeclD `l (mkApp (mkConst ``List [Level.zero]) optVal) fun l =>
    withLocalDeclD `o natT fun o => lam #[l, o] (mkAppM ``getElem? #[l, o]))
  let vec (n : Expr) := mkApp2 (mkConst ``Vector [Level.zero]) valT n
  out := out.push (`select, ← withLocalDeclD `n natT fun n => withLocalDeclD `arity natT fun arity =>
    withLocalDeclD `scope (vec n) fun scope =>
    withLocalDeclD `operands (mkApp2 (mkConst ``Vector [Level.zero]) (mkApp (mkConst ``Fin) n) arity)
      fun operands => lam #[n, arity, scope, operands] (mkAppM ``Values.select #[scope, operands]))
  out := out.push (`toList, ← withLocalDeclD `n natT fun n => withLocalDeclD `v (vec n) fun v =>
    lam #[n, v] (mkAppM ``Vector.toList #[v]))
  out := out.push (`push, ← withLocalDeclD `n natT fun n => withLocalDeclD `v (vec n) fun v =>
    withLocalDeclD `x valT fun x => lam #[n, v, x] (mkAppM ``Vector.push #[v, x]))
  out := out.push (`termEval, ← withLocalDeclD `Label type fun label =>
    withLocalDeclD `signature (mkForall `l .default label natT) fun sig =>
    withLocalDeclD `results natT fun results => withLocalDeclD `n natT fun n =>
    withLocalDeclD `t (mkApp4 (mkConst ``Terminator) label sig results n) fun t =>
    withLocalDeclD `scope (vec n) fun scope => withLocalDeclD `m (mkConst ``Mem) fun m =>
      lam #[label, sig, results, n, t, scope, m]
        (mkAppM ``Terminator.eval #[mkConst ``dialect, t, scope, m]))
  return out

/-- The templates, elaborated once. -/
initialize uirRunTemplatesRef : IO.Ref (Option (Array (Name × Expr))) ← IO.mkRef none

/-- The native run: `UirEval.runBlock`'s result, or the native evaluator's message. A side
condition that is not proved is an exception (`UirEval.side`'s). -/
def uirRunCore (lhs : Expr) (discharge : Expr → MetaM (Option Expr)) :
    MetaM (Except String (Expr × Expr × UirEval.Stats)) := do
  unless ← X86Proofs.Refine.Rust.load do return .error "the native library is not loaded"
  unless lhs.isAppOfArity ``Program.runBlock 9 do return .error "not a `Program.runBlock`"
  let args := lhs.getAppArgs
  let (labelTy, sig, results, program, loc) := (args[1]!, args[4]!, args[5]!, args[6]!, args[8]!)
  let loc ← whnfR loc
  unless loc.isAppOfArity ``Location.mk 7 do return .error "the location is not literal"
  let (label, argsE, memE) := (loc.getArg! 4, loc.getArg! 5, loc.getArg! 6)
  let some argVals ← Eval.vectorElements? argsE
    | return .error "the arguments are not a literal vector"
  let scope ← argVals.mapM UirEval.canonVal
  let m ← UirEval.memParts memE
  let block ← mkAppM ``Program.blocks #[program, label]
  let templates ← match ← uirRunTemplatesRef.get with
    | some t => pure t
    | none =>
      let t0 ← IO.monoNanosNow
      let t ← uirRunTemplates
      X86Proofs.Refine.Rust.debug s!"  native uir_run: templates elaborated in {((← IO.monoNanosNow) - t0) / 1000} us"
      uirRunTemplatesRef.set (some t)
      pure t
  let table : Array (Name × Expr) := #[(`label, labelTy), (`signature, sig), (`results, results),
    (`scope, UirEval.mkValList scope), (`mem, UirEval.mkMem m)] ++ templates
  let keys := table.map fun (k, _) => mkConst k
  let vals ← table.mapM fun (_, v) => instantiateMVars v
  let block ← instantiateMVars block
  let t0 ← IO.monoMsNow
  match ← callChecked "uir_run" block keys vals
      (Services.of (← getEnv) (← instantiateLCtxMVars (← getLCtx))) with
  | .error msg => return .error msg
  | .ok (p, out) =>
    let (some t, some stepsE) := (out[0]?, out[1]?) | return .error "a malformed result"
    let steps := stepsE.rawNatLit?.getD 0
    let whnf := s!"{(out[2]?.bind (·.rawNatLit?)).getD 0} calls of the kernel's whnf in {(out[3]?.bind (·.rawNatLit?)).getD 0 / 1000} ms"
    let sides := out.extract 4 out.size
    let t1 ← IO.monoMsNow
    -- the side conditions, as the Lean evaluator proves them
    let mut proofs := #[]
    for side in sides do
      let h ← ((UirEval.side side "a side condition").run { discharge }).run' {}
      proofs := proofs.push h
    let t2 ← IO.monoMsNow
    let holes := (Array.range sides.size).map fun i => mkFVar ⟨Name.mkNum `_uir_side i⟩
    let p := p.replaceFVars holes proofs
    let t3 ← IO.monoMsNow
    let (h, _) ← ((UirEval.app ``runBlock_of_blockExec #[(`Label, labelTy), (`signature, sig),
      (`results, results), (`program, program), (`location, loc), (`transfer, t), (`h, p)]).run
        { discharge }).run {}
    let transferTy := mkAppN (mkConst ``Transfer)
      #[UirEval.valTy, mkConst ``Mem, labelTy, sig, results]
    let proof := mkApp2 (mkConst ``id [Level.zero]) (mkApp3 (mkConst ``Eq [Level.one]) transferTy lhs t) h
    -- maximal sharing: Lean's later comparisons of the transfer follow separate objects as a tree
    let (t, proof) := (ShareCommon.shareCommon' (t, proof) : Expr × Expr)
    X86Proofs.Refine.Rust.debug s!"  native uir_run: {steps} lemma applications in {t1 - t0} ms ({whnf}), {sides.size} side conditions in {t2 - t1} ms, the side conditions' proofs put in in {t3 - t2} ms, shared in {(← IO.monoMsNow) - t3} ms"
    return .ok (t, proof, { steps, sides := sides.size })

/-- `UirEval.runBlock lhs discharge`, by the native evaluator (the module doc); `none` where it
fails. -/
def uirRun? (lhs : Expr) (discharge : Expr → MetaM (Option Expr)) :
    MetaM (Option (Expr × Expr × UirEval.Stats)) := do
  let s ← saveState
  let failed (msg : String) : MetaM (Option (Expr × Expr × UirEval.Stats)) := do
    trace[native] "uir_run: {msg}"
    X86Proofs.Refine.Rust.debug s!"  native uir_run: {msg}"
    s.restore
    return none
  let r? ← try uirRunCore lhs discharge catch e => pure (.error (← e.toMessageData.toString))
  match r? with
  | .error msg => failed msg
  | .ok (t, proof, stats) =>
    -- not inside the `try`: a term that does not check is the native evaluator's bug, an error
    -- (by the kernel, which follows the proof's sharing; `Meta.check` walks it as a tree)
    if native.check.get (← getOptions) then
      let env ← getEnv
      let lctx ← instantiateLCtxMVars (← getLCtx)
      match Kernel.check env lctx proof with
      | .error e =>
        throwError "native tactic `uir_run`: the kernel rejects its term: {e.toMessageData (← getOptions)}"
      | .ok ty =>
        unless (Kernel.isDefEq env lctx ty (← mkEq lhs t)).toOption.getD false do
          throwError "native tactic `uir_run`: its term proves{indentExpr ty}"
    return some (t, proof, stats)

end X86Proofs.Native
