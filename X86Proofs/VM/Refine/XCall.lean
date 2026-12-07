import X86Proofs.VM.Refine.XBlock
import X86Proofs.VM.CallSite
import X86Proofs.Refine.Regions

/-!
# `x86_call`: a frame contract at a call, with no layout

`x86_block` (`VM/Refine/XBlock.lean`) runs a lifted function's blocks to a call, a jump to another
function or a return, and leaves the thread there (`hfin : t.cursor.finish (dialect img.code) =
tr`). `x86_call hg` composes the call with the callee's contract with its frame
(`hg : Satisfies img g (FrameInfo.withFrame mg code coreG)`, or that contract under
`FnSpec.withAbiShape`), and `x86_ret` closes the return.
The frames come from the lift's call-site lemmas (`lift.py --call-frames`, `M.CallFrames`) and
`VM/CallSite.lean`; no frame atom is unpacked by hand.

**At a call** (`.call ⟨.fn g, A, M⟩ sf`, the goal `G t` an execution or a reach of the thread,
`Thread.call_framed`):
1. the callee's activation `NS.callAct_<j> fr ret A M` (instruction `j` the call, `ret` the frame's
   guard), else `Activation.ofCall`;
2. its entry atoms by `NS.call_<j>_entry`, from the caller's frame at the call
   (`frameAtoms callFrame_<j> fr`) and the pushed return address, closed in the normal form; with
   no call-site lemma (or the caller's frame given, `(frame := mf)`), by
   `FrameInfo.entryAtoms_ofCall` at the frame of the continuation 8 bytes deeper, its side
   conditions by `decide`;
3. the goals left: the core's `pre` (`pre`, unless the normal form closes it) and the footprint
   apart from the caller's slots (`apart`, `RegionsApart`, unless arithmetic closes it);
4. the continuation (`cont`): `o`, `hret : mg.Returned … o`, the thread `t'` entered at the
   continuation block (`ht'`), `hK` the caller's atoms there (`NS.call_<j>_resume`, else
   `FrameInfo.Returned.resume`; `NS.frameAt k fr`, with the core's `post` after them when that is
   atoms of the return), `hpost` (else), `hframe` the callee's write frame (recorded as a call's).

**At a tail jump** (`.jump ⟨.fn g, A, M⟩`, the thread with no frame, the goal
`∃ o, Thread.Exec img t o ∧ mf.Returned code coreF fr cf o`, `Thread.tail_returned`): the
callee's activation `Activation.tail`, its entry atoms by `NS.tail_<j>_entry` (else
`FrameInfo.entryAtoms_tail` at the jump block's frame, the registers the jump sets those it
changes), the write frame since the entry and the return slot apart closed; the caller's return by
`FrameInfo.Returned.ofTail`. Left: `pre`, the footprint inside the caller's (`foot`, unless
`regions` closes it), the post (`post`).

**`x86_ret`** at a return (`.returned o`, the thread with no frame): `Thread.exec_of_returned`,
and for a frame contract's return its tag, return atoms, write frame and core's `post` in the
normal form.

**The ABI's shape** (`AbiShape`, `VM/GprWidths.lean`; plan C8). A contract with the shape (its core
`FnCore.withAbiShape core`, as every registered frame contract states it) asks `AbiShape` of the
callee's registers at its entry and gives it of the returned values. `x86_call` passes it across a
call with no hypothesis beyond the caller's own entry shape (`hshape : AbiShape args`, from the
caller's core `pre`):
- the callee's entry shape, a conjunct of its core's `pre`, and the 64-bit registers its entry
  atoms need (`RegsWide`, `RegsWide.of_abiShape`), by `Widths.shapeProof?`: each register of the
  shape of the call's registers a value literal of its width or a register of a hypothesis
  `AbiShape v` (the caller's entry registers, which `x86_block` splits, the hypothesis with them);
  its error names a register whose width nothing gives;
- the continuation gets `hshape : AbiShape o.values` from the callee's `post`, which the next
  `x86_block` from the continuation carries (its registers split, the hypothesis with them);
- `x86_ret` closes a caller's `post` with the shape the same way.

**Entering.** `Satisfies.of_frameAt` states a frame contract's proof from its entry's thread, with
the entry's frame atoms as the frame module's `frameAt` (`x86_block`'s `h`).
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

/-! ## Threads at a call, a tail jump and a return -/

section Threads

variable {σ : Type} [PhysicalMemory σ] [WriteGuard σ]

/-- **A contract from its entry's thread**: function `f` (registered as `F`, its entry block
`body`) satisfies `S` if every thread entered at its entry block with no frame, from arguments and
a store satisfying `S.pre`, returns with an output satisfying `S.post`. The goal it leaves is one
`x86_block` takes (`ht : Thread.enter …`). -/
theorem Satisfies.of_enter {img : Image σ} {f : Sym} {S : FnSpec σ} {F : Func σ}
    (hF : img.func f = some F) {body : Body σ} (hb : F.blocks F.entry = some body)
    (h : ∀ c args m, S.pre c args m → ∀ t, Thread.enter img f F.entry args m [] = some t →
      ∃ o, Thread.Exec img t o ∧ S.post c o) :
    Satisfies img f S := by
  intro c args m hp
  have ht := Thread.enter_of_blocks hF hb args m []
  obtain ⟨o, he, hq⟩ := h c args m hp _ ht
  exact ⟨_, o, by rw [Thread.enterFn_of_func hF]; exact ht, he, hq⟩

/-- **A frame contract from its entry's thread**, the entry's frame atoms as the frame module's
`frameAt b` of the entry block `b` (`hentry`, `NS.frameAt_entry`): function `f` (registered as
`F`) satisfies the contract with frame `m` and core `core` if every thread entered at its entry
block with no frame, at an activation `fr` (its memory at entry `fr.original`), with the entry's
frame atoms and the core's `pre`, returns as the contract's `FrameInfo.Returned`. The goal it leaves
is one `x86_block` takes (`ht`, and `hat` its atoms). -/
theorem Satisfies.of_frameAt {img : Image Ram} {f : Sym} {F : Func Ram} (hF : img.func f = some F)
    {m : FrameInfo} {core : FnCore} {frameAt : Nat → Activation → List Refine.Atom} {b : Nat}
    (hentry : ∀ fr, frameAt b fr = m.entryAtoms fr) (hb : F.entry = b) {body : Body Ram}
    (hbody : F.blocks b = some body)
    (h : ∀ fr c args t, Thread.enter img f b args fr.original [] = some t →
      Refine.Atom.All img.code args fr.original (frameAt b fr) → core.pre c fr args fr.original →
      ∃ o, Thread.Exec img t o ∧ m.Returned img.code core fr c o) :
    Satisfies img f (m.withFrame img.code core) := by
  subst hb
  refine Satisfies.of_enter hF hbody fun ⟨fr, c⟩ args mem ⟨horig, hat, hpre⟩ t ht => ?_
  subst horig
  exact h fr c args t ht ((hentry fr).symm ▸ hat) hpre

/-- A thread with no frame whose block returns `o` (`hfin`, as `x86_block` leaves it) executes
to `o`. -/
theorem Thread.exec_of_returned {img : Image σ} {f : Sym} {F : Func σ} (hF : img.func f = some F)
    {b : Nat} {args : CFG.Values Value Reg.count} {m : σ} {t : Thread σ}
    (ht : Thread.enter img f b args m [] = some t) {o : CFG.Output Value σ Reg.count}
    (hfin : t.cursor.finish (dialect img.code) = .returned o) : Thread.Exec img t o := by
  obtain ⟨F', body, hF', hb, rfl⟩ := Thread.enter_eq_some ht
  exact .done (by rw [Thread.blockStep_of_func hF, hfin]; rfl)

end Threads

/-- **A call through a frame contract, from a thread.** A thread `t` of `f` entered under the
frames `s` (`ht`), whose block calls `g` (`hfin`) with continuation block `k` and a guard of the
callee's return address, calls `g`'s contract with frame `mg` and core `coreG` at the activation
`fr'` (its memory at entry the call's, its entry atoms, the core's `pre`); if every return of it
(`FrameInfo.Returned`) leads the thread entered at `k` to `G`, a predicate closed under reaching
(`Thread.ReachClosed`), `t` has `G`. -/
theorem Thread.call_framed {img : Image Ram} {g : Sym} {mg : FrameInfo} {coreG : FnCore}
    (hg : Satisfies img g (mg.withFrame img.code coreG)) {G : Thread Ram → Prop}
    (hG : Thread.ReachClosed img G) {f : Sym} {F : Func Ram} (hF : img.func f = some F) {b : Nat}
    {args₀ : CFG.Values Value Reg.count} {m₀ : Ram} {s : List (Frame Ram)} {t : Thread Ram}
    (ht : Thread.enter img f b args₀ m₀ s = some t) {args : CFG.Values Value Reg.count} {m : Ram}
    {sf : CFG.StackFrame Value Target Target.sig Reg.count}
    (hfin : t.cursor.finish (dialect img.code) = .call ⟨.fn g, args, m⟩ sf) {k : Nat}
    (hk : sf.target = .local k) {fr' : Activation} (hguard : sf.guard = some ⟨64, fr'.ret⟩)
    (horig : m = fr'.original) (hentry : Refine.Atom.All img.code args m (mg.entryAtoms fr'))
    {cg : coreG.Ctx} (hpre : coreG.pre cg fr' args m) {body : Body Ram}
    (hb : F.blocks k = some body)
    (hrest : ∀ o, mg.Returned img.code coreG fr' cg o →
      ∀ t', Thread.enter img f k o.values o.store s = some t' → G t') :
    G t := by
  obtain ⟨F', body₀, hF', hb₀, rfl⟩ := Thread.enter_eq_some ht
  have hpre' : (mg.withFrame img.code coreG).pre (fr', cg) args m := ⟨horig, hentry, hpre⟩
  have hrest' : ∀ o, (mg.withFrame img.code coreG).post (fr', cg) o →
      Frame.accepts sf.guard o.tag = true ∧
        ∃ t', Thread.enter img f k o.values o.store s = some t' ∧ G t' := fun o hr =>
    ⟨by rw [hr.tag]; exact Frame.accepts_self _ _ hguard, _, Thread.enter_of_blocks hF hb _ _ _,
      hrest o hr _ (Thread.enter_of_blocks hF hb _ _ _)⟩
  obtain ⟨t', hreach, hQ⟩ := hg.call_cont hF hk hfin hpre' hrest'
  exact hG _ _ hreach hQ

/-- **A tail call through a frame contract, from a thread.** A thread `t` of `f` with no frame
(`ht`), whose block jumps to `g` (`hfin`), calls `g`'s contract with frame `mg` and core `coreG` at
the activation `fr'`: it executes to an output with `Q` if every return of `g` has `Q`. -/
theorem Thread.tail_framed {img : Image Ram} {g : Sym} {mg : FrameInfo} {coreG : FnCore}
    (hg : Satisfies img g (mg.withFrame img.code coreG)) {f : Sym} {F : Func Ram}
    (hF : img.func f = some F) {b : Nat} {args₀ : CFG.Values Value Reg.count} {m₀ : Ram}
    {t : Thread Ram} (ht : Thread.enter img f b args₀ m₀ [] = some t)
    {args : CFG.Values Value Reg.count} {m : Ram}
    (hfin : t.cursor.finish (dialect img.code) = .jump ⟨.fn g, args, m⟩) {fr' : Activation}
    (horig : m = fr'.original) (hentry : Refine.Atom.All img.code args m (mg.entryAtoms fr'))
    {cg : coreG.Ctx} (hpre : coreG.pre cg fr' args m)
    {Q : CFG.Output Value Ram Reg.count → Prop}
    (hrest : ∀ o, mg.Returned img.code coreG fr' cg o → Q o) :
    ∃ o, Thread.Exec img t o ∧ Q o := by
  obtain ⟨F', body₀, hF', hb₀, rfl⟩ := Thread.enter_eq_some ht
  obtain ⟨o, hr, hexec⟩ := hg.tail_exec (c := (fr', cg)) hF hfin ⟨horig, hentry, hpre⟩ rfl
  exact ⟨o, hexec, hrest o hr⟩

/-- **A tail call through a frame contract, returning for the caller.** A thread `t` of `f` with no
frame (`ht`), whose block jumps to `g` (`hfin`) with registers `args` and memory `m`, calls `g`'s
contract with frame `mg` and core `coreG` at the activation `Activation.tail fr set args m`; it
returns as the caller's contract with frame `mf` and core `coreF` at `fr` (`FrameInfo.Returned`,
by `FrameInfo.Returned.ofTail`): the memory since `fr`'s entry written in its stack and `coreF`'s
footprint (`hw`), `coreG`'s footprint inside `coreF`'s and its `post` giving `coreF`'s. -/
theorem Thread.tail_returned {img : Image Ram} {g : Sym} {mg : FrameInfo} {coreG : FnCore}
    (hg : Satisfies img g (mg.withFrame img.code coreG)) {f : Sym} {F : Func Ram}
    (hF : img.func f = some F) {b : Nat} {args₀ : CFG.Values Value Reg.count} {m₀ : Ram}
    {t : Thread Ram} (ht : Thread.enter img f b args₀ m₀ [] = some t)
    {args : CFG.Values Value Reg.count} {m : Ram}
    (hfin : t.cursor.finish (dialect img.code) = .jump ⟨.fn g, args, m⟩) {mf : FrameInfo}
    {coreF : FnCore} {fr : Activation} {cf : coreF.Ctx} {set : List Nat}
    (hentry : Refine.Atom.All img.code args m (mg.entryAtoms (fr.tail set args m)))
    {cg : coreG.Ctx} (hpre : coreG.pre cg (fr.tail set args m) args m)
    (hlit : mf.TailReturnOk mg)
    (hw : Refine.RamWriteFrame fr.original m (fr.region :: coreF.footprint cf fr))
    (hfoot : Refine.RegionsWithin (coreG.footprint cg (fr.tail set args m))
      (coreF.footprint cf fr))
    (hpost : ∀ o, coreG.post cg (fr.tail set args m) o → coreF.post cf fr o) :
    ∃ o, Thread.Exec img t o ∧ mf.Returned img.code coreF fr cf o :=
  Thread.tail_framed hg hF ht hfin rfl hentry hpre fun o hr => hr.ofTail hlit hw hfoot (hpost o)

/-- At a tail call between cores with the ABI's shape (`FnCore.withAbiShape`), the callee's `post`
gives the caller's when it does without the shape: the returned values' shape is both's
(`x86_call`'s `post` at a tail jump). -/
theorem FnCore.withAbiShape_post {coreG coreF : FnCore} {cg : coreG.Ctx} {cf : coreF.Ctx}
    {frG frF : Activation} (h : ∀ o, coreG.post cg frG o → coreF.post cf frF o) :
    ∀ o, coreG.withAbiShape.post cg frG o → coreF.withAbiShape.post cf frF o :=
  fun o ho => ⟨h o ho.1, ho.2⟩

end X86Proofs.VM

namespace X86Proofs.VM.Tactic

open Lean Meta Elab Tactic
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.Refine
open X86Proofs.Refine.Tactic (Shared SimpArgs runOn tryClose assignProof closeAtom closeFrame
  normGoal simpShallow registerNames applyLemma closeArith traced projReduce)

/-! ### Reading the goal -/

/-- A frame contract `hg : Satisfies img g S`, its `S` unfolded to `FrameInfo.withFrame mg code
core` (through `FnSpec.withAbiShape`: `Satisfies.framed_of_withAbiShape`, the core
`FnCore.withAbiShape core`): the proof at that type, the callee's name `g`, its frame `mg` and
core. -/
def framedContract (hg : Expr) : MetaM (Expr × Expr × Expr × Expr) := do
  let ty ← whnfR (← instantiateMVars (← inferType hg))
  unless ty.isAppOf ``Satisfies && ty.getAppNumArgs == 6 do
    throwError "x86_call: not a contract `Satisfies img g S`{indentExpr ty}"
  let (img, g) := (ty.getArg! 3, ty.getArg! 4)
  let mut S := ty.getArg! 5
  let mut widths := false
  for _ in [0:16] do
    S ← whnfCore S
    if S.isAppOfArity ``FrameInfo.withFrame 3 then break
    if S.isAppOf ``FnSpec.withAbiShape then
      widths := true
      S := S.appArg!
      continue
    let some S' ← unfoldDefinition? S | break
    S := S'
  unless S.isAppOfArity ``FrameInfo.withFrame 3 do
    throwError "x86_call: `{hg}` is not a contract with a frame \
      (`Satisfies img g (FrameInfo.withFrame mg code core)`){indentExpr ty}"
  let (mg, code, core) := (S.getArg! 0, S.getArg! 1, S.getArg! 2)
  let core ← if widths then mkAppM ``FnCore.withAbiShape #[core] else pure core
  let hg ← if widths then mkAppM ``Satisfies.framed_of_withAbiShape #[hg] else pure hg
  let want ← mkAppM ``Satisfies #[img, g, ← mkAppM ``FrameInfo.withFrame #[mg, code, core]]
  unless ← isDefEq (← inferType hg) want do
    throwError "x86_call: `{hg}`'s contract is not{indentExpr want}"
  return (← mkExpectedTypeHint hg want, g, mg, core)

/-- A thread goal at its block's transfer, as `x86_block` leaves it: the image, the function `f`
(registered as `F`, `hF`), the thread `t` entered at `⟨b, args₀, m₀⟩` under the frames `s` (`ht`),
and its block's transfer `tr` (`hfin : t.cursor.finish (dialect img.code) = tr`). -/
structure ThreadGoal where
  /-- The image. -/
  img : Expr
  /-- The function's name. -/
  f : Expr
  /-- The function. -/
  F : Expr
  /-- `img.func f = some F`. -/
  hF : Expr
  /-- The thread. -/
  t : Expr
  /-- `Thread.enter img f b args₀ m₀ s = some t`. -/
  ht : Expr
  /-- The block the thread is entered at. -/
  b : Expr
  /-- The registers it is entered with. -/
  args₀ : Expr
  /-- The store it is entered with. -/
  m₀ : Expr
  /-- The frames it is entered under. -/
  s : Expr
  /-- `t.cursor.finish (dialect img.code) = tr`. -/
  hfin : Expr
  /-- The block's transfer. -/
  tr : Expr

/-- `img.func f = some F` from a hypothesis, or from `img.entry f = some e`. -/
def funcHyp (img f : Expr) : MetaM (Expr × Expr) := do
  let same (e : Expr) (n : Name) : MetaM Bool := do
    let some (_, l, _) := e.eq? | return false
    return l.isAppOfArity n 3 && (← isDefEq (l.getArg! 1) img) && (← isDefEq (l.getArg! 2) f)
  let hF ← match ← findHyp? (same · ``Image.func) with
    | some d => pure d.toExpr
    | none =>
      let some d ← findHyp? (same · ``Image.entry)
        | throwError "x86_call: no hypothesis `{img}.func {f} = some F` (or `{img}.entry {f} = \
            some e`)"
      mkAppM ``Image.func_of_entry #[d.toExpr]
  let some (_, _, r) := (← instantiateMVars (← inferType hF)).eq? | throwError "x86_call: `hF`"
  return (hF, r.appArg!)

/-- The goal's thread at its transfer (`ThreadGoal`): `hfin` the latest hypothesis
`t.cursor.finish … = tr` of a thread `t` of the goal, `ht` the latest `Thread.enter … = some t`. -/
def threadGoal (g : MVarId) : MetaM ThreadGoal := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let isFin (h : Expr) : MetaM Bool := do
    let some (_, lhs, _) := h.eq? | return false
    unless lhs.isAppOf ``CFG.Cursor.finish do return false
    let c := lhs.appArg!
    unless c.isAppOfArity ``Thread.cursor 2 do return false
    return c.appArg!.isFVar && ty.containsFVar c.appArg!.fvarId!
  let some hfin ← findHyp? isFin
    | throwError "x86_call: no hypothesis `hfin : t.cursor.finish (dialect img.code) = …` of the \
        goal's thread `t`, as `x86_block` leaves it{indentExpr ty}"
  let some (_, lhs, tr) := (← instantiateMVars hfin.type).eq? | throwError "x86_call: `hfin`"
  let th := lhs.appArg!.appArg!
  let some ht ← findHyp? fun h => do
      let some (_, l, r) := h.eq? | return false
      return l.isAppOfArity ``Thread.enter 7 && r.isAppOfArity ``Option.some 2 && r.appArg! == th
    | throwError "x86_call: no hypothesis `Thread.enter … = some {th}`"
  let some (_, e, _) := (← instantiateMVars ht.type).eq? | throwError "x86_call: `ht`"
  let (img, f) := (e.getArg! 1, e.getArg! 2)
  let (hF, F) ← funcHyp img f
  return { img, f, F, hF, t := th, ht := ht.toExpr, b := ← projReduce (e.getArg! 3),
           args₀ := ← projReduce (e.getArg! 4), m₀ := ← projReduce (e.getArg! 5), s := e.getArg! 6,
           hfin := hfin.toExpr, tr }

/-- `G` of a thread goal `G t` (`t` abstracted) and `Thread.ReachClosed img G`: an execution or a
reach (`Thread.ReachClosed.exists_exec`, …). -/
def reachClosed (img t ty : Expr) : MetaM (Expr × Expr) := do
  let G := Expr.lam `t (← inferType t) (ty.abstract #[t]) .default
  for lem in [``Thread.ReachClosed.exists_exec, ``Thread.ReachClosed.exists_reaches,
      ``Thread.ReachClosed.exec, ``Thread.ReachClosed.reaches] do
    let hGm ← mkFreshExprMVar (← mkAppM ``Thread.ReachClosed #[img, G])
    if let some [] ← observing? (applyLemma hGm.mvarId! lem) then
      return (G, ← instantiateMVars hGm)
  throwError "x86_call: the goal is an execution or a reach of the thread (`Thread.Exec`, \
    `∃ o, Thread.Exec t o ∧ Q o`, `Thread.Reaches`, `∃ u, Thread.Reaches t u ∧ Q u`), \
    not{indentExpr ty}"

/-- The namespace `NS` of a lifted function `F` (a term of `NS.fn`) whose frame module has
`NS.frameInfo`. -/
def fnNamespace (F : Expr) : MetaM Name := do
  let env ← getEnv
  for c in (← instantiateMVars F).getUsedConstants do
    if let .str ns "fn" := c then
      if env.contains (ns ++ `frameInfo) then return ns
  throwError "x86_call: the function{indentExpr F}\nis not a lifted one with a frame module \
    (`NS.fn`, `NS.frameInfo`)"

/-- The caller's activation: `act?` if given, else the one local activation, else the one the
goal names. -/
def callerActivation (g : MVarId) (act? : Option Expr) : MetaM Expr := g.withContext do
  if let some a := act? then return a
  let ty ← instantiateMVars (← g.getType)
  let mut all := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← whnfR (← instantiateMVars d.type)).isConstOf ``Activation then all := all.push d.toExpr
  if all.size == 1 then return all[0]!
  let inGoal := all.filter fun a => ty.containsFVar a.fvarId!
  if inGoal.size == 1 then return inGoal[0]!
  throwError "x86_call: which activation is the caller's? Give it, `x86_call hg (act := fr)`"

/-- The parts of a location `⟨label, args, mem⟩`: the label, the registers, the store. -/
def locParts (l : Expr) : MetaM (Expr × Expr × Expr) := do
  let l ← whnfR l
  unless l.isAppOfArity ``CFG.Location.mk 7 do throwError "x86_call: not a location{indentExpr l}"
  return (l.getArg! 4, l.getArg! 5, l.getArg! 6)

/-- The callee's name of a label `.fn g`, or `none`. -/
def fnTarget? (label : Expr) : MetaM (Option Expr) := do
  let label ← whnfR label
  return if label.isAppOfArity ``Target.fn 1 then some label.appArg! else none

/-! ### Closing the side goals -/

/-- `frameSimp` (the frame definitions and `extra` unfolded, `VM/Refine/Tactic.lean`), with the
callee's activation at a call or a jump read too (`Activation.ofCall`, `Activation.tail`). -/
def callSimp (extra : Array Name) : TacticM (Simp.Context × Simp.SimprocsArray) :=
  frameSimp (extra ++ #[``Activation.ofCall, ``Activation.tail])

/-- The goal `g` (or its hypothesis `h`) with `set`, not descending into stores; the goal left. -/
def simpWith (set : Simp.Context × Simp.SimprocsArray) (g : MVarId) (h? : Option FVarId := none) :
    MetaM (Option MVarId) :=
  simpShallow set g (h?.toArray)

/-- Close a goal `Atom.All code args mem atoms`: the atoms written as a literal list (`fs`), then
each in the normal form (`closeAtom`); the atoms left. -/
def closeAtomsLit (S : Shared) (fs : Simp.Context × Simp.SimprocsArray) (g : MVarId) :
    TacticM (List MVarId) := do
  let some g ← simpWith fs g | return []
  let some g ← simpShallow S.layout g | return []
  let mut left := []
  for g' in ← runOn g (evalTactic (← `(tactic| repeat' refine And.intro ?_ ?_))) do
    left := left ++ (← closeAtom S g')
  return left

/-- Close a proposition the contracts leave (a core's `pre`, `post`): `True`, an atom list, the
ABI's shape (`AbiShape`, by `Widths.closeShape`, which fails naming a register whose width nothing
gives; `who` the tactic), a conjunction of these or of what `closeAtom` closes; the parts left. -/
partial def closeProp (S : Shared) (fs : Simp.Context × Simp.SimprocsArray) (g : MVarId)
    (who : String := "x86_call") : TacticM (List MVarId) := g.withContext do
  let some g ← simpWith fs g | return []
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  if ty.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return []
  if ty.isAppOf ``Atom.All then return ← closeAtomsLit S fs g
  if ty.isAppOfArity ``AbiShape 2 then
    Widths.closeShape who g
    return []
  if ty.isAppOfArity ``And 2 && (ty.getArg! 1).isAppOfArity ``AbiShape 2 then
    -- a core with the shape: the shape closed, the rest as the core's without it (its tag)
    let tag ← g.getTag
    let [ga, gb] ← runOn g (evalTactic (← `(tactic| refine And.intro ?_ ?_)))
      | throwError "{who}: the shape's conjunct"
    Widths.closeShape who gb
    ga.setTag tag
    return ← closeProp S fs ga who
  if ty.isAppOfArity ``And 2 then
    let gs ← runOn g (evalTactic (← `(tactic| refine And.intro ?_ ?_)))
    let mut left := []
    for g' in gs do left := left ++ (← closeProp S fs g' who)
    return left
  closeAtom S g

/-- Close `RegionsApart rs rs'` (a callee's footprint and the caller's slots), its lists literal:
each pair apart by `refine_arith`. -/
def closeApart (S : Shared) (fs : Simp.Context × Simp.SimprocsArray) (g : MVarId) :
    TacticM (List MVarId) := g.withContext do
  if let some [] ← observing? (applyLemma g ``RegionsApart.nil) then return []
  let some g ← simpWith fs g | return []
  let gs ← runOn g (evalTactic (← `(tactic| (
    simp only [RegionsApart, BlockFrame.slotRegions, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true,
      and_true]
    repeat' refine And.intro ?_ ?_))))
  let mut left := []
  for g' in gs do
    unless ← closeArith S g' do left := left ++ [g']
  return left

/-- The head constants a core is read through: through the ABI's shape (`FnCore.withAbiShape c`,
which a contract with the shape states) `c`'s head, so that a core with the shape reads as the same
core without it, its shape a conjunct. -/
def coreHeads (core : Expr) : MetaM (Array Name) := do
  let mut core ← instantiateMVars core
  let mut out := #[``FnCore.withAbiShape]
  while core.isAppOfArity ``FnCore.withAbiShape 1 do core := core.appArg!
  if let some c := core.getAppFn.constName? then out := out.push c
  return out

/-- The core's `pre`, `post` and footprint read through its definition: the head constant of
`core` unfolded with the frame set (through the ABI's shape, `coreHeads`). -/
def coreSimp (core : Expr) (extra : Array Name) : TacticM (Simp.Context × Simp.SimprocsArray) := do
  callSimp (extra ++ (← coreHeads core))


/-! ### The steps -/

/-- The lemma `n` instantiated: its arguments metavariables, those of `named` (by their binders'
names) assigned; the term, its arguments by name, its explicit ones left (goals). -/
def instLemma (n : Name) (named : List (Name × Expr)) :
    MetaM (Expr × Std.HashMap Name Expr × Array MVarId) := do
  let f ← mkConstWithFreshMVarLevels n
  let (ms, bis, _) ← forallMetaTelescope (← inferType f)
  let names ← getParamNames n
  for (x, v) in named do
    let some i := names.findIdx? (· == x) | throwError "x86_call: `{n}` has no argument `{x}`"
    unless ← isDefEq ms[i]! v do
      throwError "x86_call: `{n}`'s argument `{x}` is not{indentExpr v}"
  let mut byName : Std.HashMap Name Expr := {}
  let mut goals := #[]
  for m in ms, bi in bis, x in names do
    byName := byName.insert x m
    if bi.isExplicit && !(← m.mvarId!.isAssigned) then
      m.mvarId!.setKind .syntheticOpaque
      goals := goals.push m.mvarId!
  return (mkAppN f ms, byName, goals)

/-- Assign `g` the lemma `n` (`instLemma`), its conclusion unified with `g`'s type: its arguments
by name, its explicit ones left. -/
def applyByName (g : MVarId) (n : Name) (named : List (Name × Expr)) :
    MetaM (Std.HashMap Name Expr × Array MVarId) := g.withContext do
  let (e, byName, goals) ← instLemma n named
  unless ← isDefEq (← inferType e) (← g.getType) do
    throwError "x86_call: `{n}` does not apply to{indentExpr (← g.getType)}"
  g.assign e
  return (byName, goals)

/-- The block `k` of a label `.local k`, a numeral. -/
def localBlock? (label : Expr) : MetaM (Option Nat) := do
  let label ← whnfD label
  if label.isAppOfArity ``Target.local 1 then natValue? (← whnfD label.appArg!) else return none

/-- The instruction `j` of an address `π.pc code j`, a numeral. -/
def pcIndex? (a : Expr) : MetaM (Option Nat) := do
  if a.isAppOfArity ``Placement.pc 3 then natValue? (← whnfD (a.getArg! 2)) else return none

/-- Close `g` by `rfl` (default transparency); whether it did. -/
def closeRfl (g : MVarId) : TacticM Bool := do tryClose g (evalTactic (← `(tactic| exact rfl)))

/-- Close `g` by `decide`; whether it did. The frames' side conditions (`FrameInfo.CallResumeOk`
at a frame `{ bfK with depth := … }`) need a larger instance search than Lean 4.36's default
`synthInstance.maxSize`. -/
def closeDecide (g : MVarId) : TacticM Bool := do
  tryClose g (evalTactic (← `(tactic| set_option synthInstance.maxSize 1024 in decide)))

/-- Close `g : RegsWide set A` (the registers a callee's entry atoms need 64 bits wide that the
caller's frame does not hold): by `rfl` when they are 64-bit literals, else from the ABI's shape of
`A` (`RegsWide.of_abiShape`, the shape by `Widths.shapeProof?`); whether it did. -/
def closeWide (g : MVarId) : TacticM Bool := do
  if ← closeRfl g then return true
  g.withContext do
    let ty := (← instantiateMVars (← g.getType)).consumeMData
    unless ty.isAppOfArity ``RegsWide 2 do return false
    let (set, A) := (ty.getArg! 0, ty.getArg! 1)
    let .ok hA ← Widths.shapeProof? A | return false
    let some pf ← observing? (do
        let f := mkConst ``RegsWide.of_abiShape
        let hrs ← mkDecideProof (← instantiateForall (← inferType f) #[set, A, hA]).bindingDomain!
        return mkAppN f #[set, A, hA, hrs])
      | return false
    unless ← isDefEq (← inferType pf) ty do return false
    g.assign pf
    return true

/-- A proof of the ABI's shape (`AbiShape _`) among the conjuncts of `e : ty`, if any. -/
partial def shapeConjunct? (e ty : Expr) : MetaM (Option Expr) := do
  let ty := (← instantiateMVars ty).consumeMData
  if ty.isAppOfArity ``AbiShape 2 then return some e
  if ty.isAppOfArity ``And 2 then
    let (a, b) := (ty.getArg! 0, ty.getArg! 1)
    if let some p ← shapeConjunct? (mkApp3 (mkConst ``And.left) a b e) a then return some p
    return ← shapeConjunct? (mkApp3 (mkConst ``And.right) a b e) b
  return none

/-- Assign a core's context `cg` (a metavariable) `()` when the core's `Ctx` is `Unit`. -/
def unitContext (cg : Expr) : MetaM Unit := do
  let cg ← instantiateMVars cg
  unless cg.isMVar do return
  let ty ← whnfD (← inferType cg)
  if ty.isConstOf ``Unit || ty.isAppOf ``PUnit then
    let _ ← isDefEq cg (mkConst ``Unit.unit)

/-- Undo `x86_block`'s generalization of a transfer's registers or store: a local `x` of the
transfer with a hypothesis `e = x` substituted. -/
def substGeneralized (x : Expr) : TacticM Unit := withMainContext do
  unless x.isFVar do return
  let some h ← findHyp? fun t => do
      let some (_, _, r) := t.eq? | return false
      return r == x
    | return
  let g ← getMainGoal
  if let some (_, g') ← observing? (substCore g h.fvarId (symm := true)) then
    replaceMainGoal [g']

/-- The registers (by number) whose widths a call states (`RegsWide`): the callee-saved and argument
ones that the frame at the call `regs` (pairs of a register and the register whose entry value it
holds) does not hold as a general-purpose register's entry value, as `tools/lift`'s
`vm_frame.call_sites` takes them. -/
def wideSet (regs : Expr) : MetaM (List Nat) := do
  let mut held : Array Nat := #[]
  let mut cur ← whnfD regs
  repeat
    let_expr List.cons _ hd tl := cur | break
    let hd ← whnfD hd
    if hd.isAppOfArity ``Prod.mk 4 then
      let some r ← natValue? (← whnfD (← mkAppM ``Fin.val #[hd.getArg! 2])) | pure ()
      let some e ← natValue? (← whnfD (hd.getArg! 3)) | pure ()
      if !([39, 50, 51].contains e) then held := held.push r
    cur ← whnfD tl
  return ([3, 5, 12, 13, 14, 15, 7, 6, 2, 1, 8, 9].filter fun r => !held.contains r)

/-- What the call's frames give: the callee's activation `fr'`, its entry atoms (a proof, its
goals closed or left), and, for a continuation, the caller's frame there from a return (`resume`,
given the return `hR` and the apartness `hfp`), and the block frame at the call (for its slots). -/
structure CallFrames where
  /-- The callee's activation. -/
  fr' : Expr
  /-- The callee's entry atoms at it. -/
  entry : Expr
  /-- The goals the entry left. -/
  left : List MVarId
  /-- The caller's frame at the call. -/
  bf : Expr
  /-- The frame constants the simp sets unfold. -/
  unfold : Array Name
  /-- The caller's atoms at the continuation, from a return `hR` and the apartness `hfp`. -/
  resume : Expr → Expr → TacticM (Expr × List MVarId)

/-- The frames at a call: by the lift's call-site lemmas (`NS.callAct_<j>`, `NS.call_<j>_entry`,
`NS.call_<j>_resume`, `lift.py --call-frames`), else (or with the caller's frame `frame?` given)
by `FrameInfo.entryAtoms_ofCall` and `FrameInfo.Returned.resume` at the frame of the continuation
`k` (`NS.blockFrame k`), 8 bytes deeper; the caller's frame atoms at the call (`hat`) and the return
address' (`hret`, `hretLow`) closed in the normal form. -/
def callFrames (S : Shared) (code : Expr) (ns : Name) (fr mg core cg A M ret : Expr) (j k : Nat)
    (frame? : Option Expr) : TacticM CallFrames := do
  let env ← getEnv
  let entryN := ns ++ Name.mkSimple s!"call_{j}_entry"
  let resumeN := ns ++ Name.mkSimple s!"call_{j}_resume"
  let mf := frame?.getD (mkConst (ns ++ `frameInfo))
  let closeSide (fs : Simp.Context × Simp.SimprocsArray) (gs : Array MVarId) :
      TacticM (List MVarId) := do
    let mut left := []
    for (g, i) in gs.zipIdx do
      let l ← g.withContext do
        if i == 0 then closeAtomsLit S fs g
        else if (← instantiateMVars (← g.getType)).consumeMData.isAppOf ``RegsWide then
          return if ← closeWide g then [] else [g]
        else
          let some g' ← simpWith fs g | return []
          closeAtom S g'
      left := left ++ l
    return left
  if frame?.isNone && env.contains entryN then
    let bfN := ns ++ Name.mkSimple s!"callFrame_{j}"
    let unfold := #[ns ++ `frameInfo, bfN, ns ++ Name.mkSimple s!"callAct_{j}"]
    let fs ← callSimp unfold
    let (entry, _, gs) ← instLemma entryN [(`code, code), (`fr, fr), (`ret, ret), (`args, A),
      (`m, M)]
    let hat := mkMVar gs[0]!
    let left ← closeSide fs gs
    let fr' ← mkAppM (ns ++ Name.mkSimple s!"callAct_{j}") #[fr, ret, A, M]
    let resume (hR hfp : Expr) : TacticM (Expr × List MVarId) := do
      unless env.contains resumeN do
        throwError "x86_call: the call at instruction {j} has no `{resumeN}`"
      let o := (← inferType hR).appArg!
      let (e, _, _) ← instLemma resumeN [(`code, code), (`fr, fr), (`ret, ret), (`args, A),
        (`m, M), (`core, core), (`c, cg), (`o, o), (`hat, hat), (`hr, hR), (`hfp, hfp)]
      return (e, [])
    return { fr', entry, left, bf := mkConst bfN, unfold, resume }
  -- no call-site lemmas: the frame at the call from the continuation's
  let some bfK ← (do
      let e ← whnfD (← mkAppM (ns ++ `blockFrame) #[mkNatLit k])
      return if e.isAppOfArity ``Option.some 2 then some e.appArg! else none)
    | throwError "x86_call: `{ns ++ `blockFrame} {k}` is not a frame: the frame analysis does not \
        reach the call's continuation"
  let bfK ← whnfD bfK
  unless bfK.isAppOfArity ``BlockFrame.mk 3 do throwError "x86_call: the frame at block {k}"
  let some d ← natValue? (← whnfD (bfK.getArg! 0)) | throwError "x86_call: the frame's depth"
  let bf := mkApp3 (mkConst ``BlockFrame.mk) (mkNatLit (d + 8)) (bfK.getArg! 1) (bfK.getArg! 2)
  let set := toExpr (← wideSet (bfK.getArg! 1))
  let mfC := mf.getAppFn
  let unfold := if mfC.isConst then #[mfC.constName!] else #[]
  let fs ← callSimp unfold
  let (entry, args, gs) ← instLemma ``FrameInfo.entryAtoms_ofCall [(`code, code), (`fr, fr),
    (`ret, ret), (`args, A), (`mem, M), (`mf, mf), (`mg, mg), (`bf, bf), (`set, set)]
  let hat := mkMVar gs[0]!
  let mut left ← closeSide fs (gs.extract 0 3)
  unless ← closeWide gs[3]! do left := left ++ [gs[3]!]
  unless ← closeDecide gs[4]! do
    throwError "x86_call: the frames' literals do not decide `FrameInfo.CallEntryOk`: the \
      caller's frame{indentExpr mf}\nat the call{indentExpr bf}\nthe callee's{indentExpr mg}"
  let _ := args
  let fr' ← mkAppM ``Activation.ofCall #[fr, ← mkAppM ``Activation.below #[fr, mkNatLit (d + 8)],
    ret, A, M]
  let resume (hR hfp : Expr) : TacticM (Expr × List MVarId) := do
    let (e, _, rgs) ← instLemma ``FrameInfo.Returned.resume [(`hat, hat), (`hr, hR),
      (`hfp, hfp), (`bfK, bfK)]
    for g in rgs do
      unless ← closeDecide g do
        throwError "x86_call: the frames' literals do not decide `FrameInfo.CallResumeOk`"
    return (e, [])
  return { fr', entry, left, bf, unfold, resume }

/-- The core's `post` of a return as a hypothesis `hpost`, read (`fs`: the core and the callee's
activation unfolded), and the returned values' shape `hshape : AbiShape o.values` when the post has
it (a core `FnCore.withAbiShape`); `hK`, the caller's atoms at the continuation, with the post's
atoms after them when the post is an atom list at the return's registers and store. -/
def continuation (fs : Simp.Context × Simp.SimprocsArray) (g : MVarId) (hK : Expr)
    (hRName : Name) : TacticM MVarId := g.withContext do
  let hR ← getLocalDeclFromUserName hRName
  let post ← mkAppM ``FrameInfo.Returned.core #[hR.toExpr]
  let written ← mkAppM ``FrameInfo.Returned.written #[hR.toExpr]
  let (fvs, g) ← g.assertHypotheses #[
    { userName := `hK, type := ← inferType hK, value := hK },
    { userName := `hpost, type := ← inferType post, value := post },
    { userName := `hframe, type := ← inferType written, value := written }]
  -- read the post, the frame and the caller's atoms
  let mut g := g
  for fv in fvs do
    let some g' ← simpWith fs g fv | return g
    g := g'
  -- the returned values' shape, of a core with it (`FnCore.withAbiShape`), as `hshape`; `hpost`
  -- the rest when the shape is its post's last conjunct (the post of the same core without it)
  g ← g.withContext do
    let hp ← getLocalDeclFromUserName `hpost
    let ty := (← instantiateMVars hp.type).consumeMData
    if ty.isAppOfArity ``AbiShape 2 then
      return ← g.withContext do
        let (_, g') ← g.note `hshape hp.toExpr
        g'.clear hp.fvarId
    if ty.isAppOfArity ``And 2 && (ty.getArg! 1).isAppOfArity ``AbiShape 2 then
      let (a, b) := (ty.getArg! 0, ty.getArg! 1)
      let (_, g') ← g.note `hshape (mkApp3 (mkConst ``And.right) a b hp.toExpr)
      let (_, g') ← g'.note `hpost (mkApp3 (mkConst ``And.left) a b hp.toExpr)
      return ← g'.clear hp.fvarId
    let some p ← shapeConjunct? hp.toExpr hp.type | return g
    let (_, g') ← g.note `hshape p
    return g'
  g.withContext do
    registerNames .frame #[`hframe]
    -- the post's atoms after the caller's
    let hK ← getLocalDeclFromUserName `hK
    let some hp := (← getLCtx).findFromUserName? `hpost | return g
    let pt ← instantiateMVars hp.type
    let kt ← instantiateMVars hK.type
    unless pt.isAppOfArity ``Atom.All 4 && kt.isAppOfArity ``Atom.All 4 do return g
    unless pt.getArg! 1 == kt.getArg! 1 && pt.getArg! 2 == kt.getArg! 2 do return g
    let (app, _, _) ← instLemma ``Atom.all_append [(`as, kt.getArg! 3), (`bs, pt.getArg! 3)]
    let some (lhs, rhs) := (← instantiateMVars (← inferType app)).iff?
      | throwError "x86_call: `Atom.all_append`"
    let lst ← mkAppM ``HAppend.hAppend #[kt.getArg! 3, pt.getArg! 3]
    unless ← isDefEq lhs (← mkAppM ``Atom.All #[kt.getArg! 0, kt.getArg! 1, kt.getArg! 2, lst]) do
      throwError "x86_call: `Atom.all_append`"
    let _ := rhs
    let both ← instantiateMVars (mkApp4 (mkConst ``Iff.mpr) lhs rhs (← instantiateMVars app)
      (← mkAppM ``And.intro #[hK.toExpr, hp.toExpr]))
    let g ← g.clear hp.fvarId
    let g ← g.clear hK.fvarId
    let (_, g) ← g.note `hK both
    return g

/-- **`x86_call` at a call** (`hfin : … = .call ⟨.fn g, A, M⟩ sf`): `Thread.call_framed` with the
callee's activation, entry and the caller's frame after it from `callFrames`; the goals left: the
core's `pre` (`pre`), the apartness of its footprint from the caller's slots (`apart`), the
continuation. -/
def callStep (S : Shared) (g : MVarId) (T : ThreadGoal) (hg mg core A M sf : Expr)
    (frame? act? : Option Expr) : TacticM (List MVarId) := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let (_, hG) ← reachClosed T.img T.t ty
  let code ← mkAppM ``Image.code #[T.img]
  let tgt ← whnfD (← mkAppM ``CFG.StackFrame.target #[sf])
  let some k ← localBlock? tgt
    | throwError "x86_call: the call's continuation is not a block{indentExpr tgt}"
  let guard ← whnfD (← mkAppM ``CFG.StackFrame.guard #[sf])
  unless guard.isAppOfArity ``Option.some 2 do
    throwError "x86_call: the call's frame has no guard{indentExpr guard}"
  let gv ← whnfR guard.appArg!
  unless gv.isAppOfArity ``Value.mk 2 do throwError "x86_call: the call's guard{indentExpr gv}"
  let ret := gv.appArg!
  let some n ← pcIndex? ret
    | throwError "x86_call: the return address is not an instruction's{indentExpr ret}"
  let ns ← fnNamespace T.F
  let fr ← callerActivation g act?
  let cg ← mkFreshExprMVar (← whnfD (← mkAppM ``FnCore.Ctx #[core]))
  unitContext cg
  let C ← callFrames S code ns fr mg core cg A M ret (n - 1) k frame?
  -- the footprint apart from the caller's slots
  let hfpTy ← mkAppM ``RegionsApart #[← mkAppM ``FnCore.footprint #[core, cg, C.fr'],
    ← mkAppM ``BlockFrame.slotRegions #[C.bf, fr]]
  let hfp ← mkFreshExprSyntheticOpaqueMVar hfpTy `apart
  let fs ← coreSimp core (C.unfold.push ``FnCore.withAbiShape)
  -- the call
  let (byName, gs) ← applyByName g ``Thread.call_framed [(`hg, hg), (`hG, hG), (`hF, T.hF),
    (`ht, T.ht), (`hfin, T.hfin), (`fr', C.fr'), (`hentry, C.entry), (`cg, cg)]
  let _ := byName
  let mut left := C.left
  let mut pre := []
  let mut cont? := none
  for g' in gs do
    let tag := (← g'.getDecl).userName
    match tag with
    | `hk | `hguard | `horig | `hb =>
      unless ← closeRfl g' do left := left ++ [g']
    | `hpre => pre := [g']
    | `hrest => cont? := some g'
    | _ => left := left ++ [g']
  let some cont := cont? | throwError "x86_call: `Thread.call_framed`'s continuation"
  let mut preLeft := []
  for p in pre do
    p.setTag `pre
    preLeft := preLeft ++ (← closeProp S fs p)
  let apartLeft ← closeApart S fs hfp.mvarId!
  -- the continuation: the return, the caller's frame after it
  let [cont] ← runOn cont (evalTactic (← `(tactic| intro $(mkIdent `o):ident
      $(mkIdent `hret):ident $(mkIdent `t'):ident $(mkIdent `ht'):ident)))
    | throwError "x86_call: the continuation"
  let (cont, rleft) ← cont.withContext do
    let hR ← getLocalDeclFromUserName `hret
    let (hK, rleft) ← C.resume hR.toExpr hfp
    return (← continuation fs cont hK `hret, rleft)
  left := left ++ rleft
  cont.setTag `cont
  return left ++ preLeft ++ apartLeft ++ [cont]


/-- `FrameInfo.Returned mf code core fr c o` read off a proposition `P` (a contract's `post`,
unfolded), its activation and context projections reduced. -/
def returned? (P : Expr) : MetaM (Option Expr) := do
  let P ← whnfD (← instantiateMVars P)
  unless P.isAppOfArity ``FrameInfo.Returned 6 do return none
  return some (← projReduce P)

/-- A goal `∃ o, Thread.Exec img t o ∧ P o` whose `P` is a frame contract's `post`: `P` as
`FrameInfo.Returned` (`returned?`); the goal as it was otherwise. -/
def execReturned (g : MVarId) : MetaM MVarId := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let_expr Exists α body := ty | return g
  let .lam n _ b bi := body | return g
  let_expr And ex P := b | return g
  unless ex.isAppOf ``Thread.Exec do return g
  let some P' ← withLocalDecl n bi α fun o => do
      let some r ← returned? (P.instantiate1 o) | return none
      return some (r.abstract #[o])
    | return g
  let ty' ← mkAppM ``Exists #[.lam n α (mkApp2 (mkConst ``And) ex P') bi]
  g.replaceTargetDefEq ty'

/-- The tail call lemma `NS.tail_<j>_entry` (`lift.py --call-frames`) of a jump from block `b` to
a callee with frame `mg`: the one whose jump frame is block `b`'s (`hjump` of `frameAt b`), else the
one of the frame at the jump. -/
def tailLemma? (ns : Name) (b : Nat) : MetaM (Option Name) := do
  let env ← getEnv
  let mut atJump := none
  for j in [0:4096] do
    let n := ns ++ Name.mkSimple s!"tail_{j}_entry"
    unless env.contains n do continue
    let some ci := env.find? n | continue
    let names ← getParamNames n
    if names.contains `hkeep then
      -- the jump block's frame: `hjump : Atom.All code argsB mB (frameAt b' fr)`
      let found ← forallTelescope ci.type fun xs _ => do
        for x in xs do
          if (← x.fvarId!.getUserName) == `hjump then
            let t ← inferType x
            let l := t.getArg! 3
            if l.isApp && l.appFn!.isApp then
              if let some b' ← natValue? (← whnfD l.appFn!.appArg!) then return b' == b
        return false
      if found then return some n
    else if atJump.isNone then atJump := some n
  return atJump

/-- **`x86_call` at a tail jump** (`hfin : … = .jump ⟨.fn g, A, M⟩`, the goal an execution of the
thread returning as the caller's frame contract, `∃ o, Thread.Exec img t o ∧ mf.Returned …`):
`Thread.tail_returned`, the callee's entry atoms by the lift's `NS.tail_<j>_entry` (else
`FrameInfo.entryAtoms_tail` at block `b`'s frame); the goals left: the core's `pre` (`pre`), the
footprint inside the caller's (`foot`), the post (`post`; between cores with the ABI's shape, their
posts without it, `FnCore.withAbiShape_post`). -/
def tailStep (S : Shared) (g : MVarId) (T : ThreadGoal) (hg mg core A M : Expr)
    (act? : Option Expr) : TacticM (List MVarId) := do
  let g ← execReturned g
  g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let_expr Exists _ body := ty
    | throwError "x86_call: at a tail jump, the goal is `∃ o, Thread.Exec img t o ∧ P o`"
  let .lam _ _ b _ := body | throwError "x86_call: the goal"
  let_expr And _ ret := b | throwError "x86_call: the goal"
  unless ret.isAppOfArity ``FrameInfo.Returned 6 do
    throwError "x86_call: at a tail jump, the goal's output is the caller's return \
      (`FrameInfo.Returned`), not{indentExpr ret}"
  let (mf, coreF, frG, cf) := (ret.getArg! 0, ret.getArg! 2, ret.getArg! 3, ret.getArg! 4)
  let code ← mkAppM ``Image.code #[T.img]
  let ns ← fnNamespace T.F
  let fr ← callerActivation g (act?.orElse fun _ => some frG)
  let some b ← natValue? (← whnfD T.b) | throwError "x86_call: the jump's block"
  let cg ← mkFreshExprMVar (← whnfD (← mkAppM ``FnCore.Ctx #[core]))
  unitContext cg
  let foot ← mkAppM ``FnCore.footprint #[coreF, cf, fr]
  -- the write frame since the entry, shared by the entry and the return
  let regs ← mkAppM ``List.cons #[← mkAppM ``Activation.region #[fr], foot]
  let hwTy ← mkAppM ``RamWriteFrame #[← mkAppM ``Activation.original #[fr], M, regs]
  let hw ← mkFreshExprSyntheticOpaqueMVar hwTy `frame
  -- the callee's entry: no footprint when the memory is the entry's (nothing written since)
  let orig ← mkAppM ``Activation.original #[fr]
  let (footE, hwE) ← if (← instantiateMVars M) == orig then do
      let nil := mkApp (mkConst ``List.nil [0]) (mkConst ``Prelude.MemoryRegion)
      let ty ← mkAppM ``RamWriteFrame #[orig, M,
        ← mkAppM ``List.cons #[← mkAppM ``Activation.region #[fr], nil]]
      pure (nil, ← mkFreshExprSyntheticOpaqueMVar ty `frame)
    else pure (foot, hw)
  let mfC := mf.getAppFn
  let unfold := #[ns ++ `frameInfo] ++ (if mfC.isConst then #[mfC.constName!] else #[])
  let fs ← coreSimp core (unfold ++ (← coreHeads coreF))
  -- the callee's entry atoms: by the lift's call-site lemma, else at block `b`'s frame
  let (n, named) ← match ← tailLemma? ns b with
    | some n =>
      let named := [(`code, code), (`fr, fr), (`args, A), (`m, M), (`foot, footE), (`hw, hwE)]
      pure (n, if (← getParamNames n).contains `argsB then named ++ [(`argsB, T.args₀), (`mB, T.m₀)]
        else named)
    | none =>
      let some bf ← (do
          let e ← whnfD (← mkAppM (ns ++ `blockFrame) #[mkNatLit b])
          return if e.isAppOfArity ``Option.some 2 then some e.appArg! else none)
        | throwError "x86_call: `{ns ++ `blockFrame} {b}` is not a frame"
      -- the argument registers the jump sets: those that differ from the block's entry
      let some xs ← Eval.vectorElements? A | throwError "x86_call: the jump's registers"
      let some ys ← Eval.vectorElements? T.args₀ | throwError "x86_call: the block's registers"
      let set := [7, 6, 2, 1, 8, 9].filter fun r => xs[r]? != ys[r]?
      pure (``FrameInfo.entryAtoms_tail, [(`code, code), (`fr, fr), (`args, A), (`m, M),
        (`foot, footE), (`hw, hwE), (`argsB, T.args₀), (`mB, T.m₀), (`mf, mkConst (ns ++ `frameInfo)),
        (`mg, mg), (`bf, bf), (`set, toExpr set)])
  let (entry, byName, gs) ← instLemma n named
  let mut left := []
  for g' in gs do
    let tag := (← g'.getDecl).userName
    let l ← g'.withContext do match tag with
      | `hkeep => do return if ← closeRfl g' then [] else [g']
      | `hwidth => do return if ← closeWide g' then [] else [g']
      | `hlit => do
        unless ← closeDecide g' do
          throwError "x86_call: the frames' literals do not decide `FrameInfo.TailEntryOk`"
        return []
      | `hslot => do
        let some g'' ← simpWith fs g' | return []
        return if ← tryClose g'' (evalTactic (← `(tactic| regions [$(S.lemmas),*]))) then []
          else [g'']
      | `hcalled => do
        -- the caller's entry atoms: a hypothesis, else at the thread's entry location
        let t ← instantiateMVars (← g'.getType)
        if let some d ← findHyp? fun h => do
            return h.isAppOfArity ``Atom.All 4 && (← withNewMCtxDepth (isDefEq h t)) then
          let _ ← isDefEq t d.type
          g'.assign d.toExpr
          return []
        let _ ← isDefEq (byName[`args₀]!) T.args₀
        let _ ← isDefEq (t.getArg! 2) T.m₀
        closeAtomsLit S fs g'
      | _ => closeAtomsLit S fs g'
    left := left ++ l
  -- the call
  let (_, gs) ← applyByName g ``Thread.tail_returned [(`hg, hg), (`hF, T.hF), (`ht, T.ht),
    (`hfin, T.hfin), (`hentry, entry), (`cg, cg), (`hw, hw)]
  let mut out := left
  for g' in gs do
    let tag := (← g'.getDecl).userName
    match tag with
    | `hlit => unless ← closeDecide g' do
        throwError "x86_call: the frames' literals do not decide `FrameInfo.TailReturnOk`"
    | `hpre => g'.setTag `pre; out := out ++ (← closeProp S fs g')
    | `hfoot =>
      g'.setTag `foot
      let some g'' ← simpWith fs g' | continue
      unless ← tryClose g'' (evalTactic (← `(tactic| regions [$(S.lemmas),*]))) do
        out := out ++ [g'']
    | `hpost =>
      -- cores with the shape: their posts without it (`FnCore.withAbiShape_post`)
      let g' ← if (← instantiateMVars core).isAppOfArity ``FnCore.withAbiShape 1 &&
          (← instantiateMVars coreF).isAppOfArity ``FnCore.withAbiShape 1 then
          match ← observing? (runOn g' (evalTactic (← `(tactic|
              refine X86Proofs.VM.FnCore.withAbiShape_post ?_)))) with
          | some [g''] => pure g''
          | _ => pure g'
        else pure g'
      g'.setTag `post
      out := out ++ (← simpWith fs g').toList
    | _ => out := out ++ [g']
  let mut hwLeft := []
  for h in (if hwE == hw then [hw] else [hwE, hw]) do
    hwLeft := hwLeft ++ (← h.mvarId!.withContext do
      let some g' ← simpWith fs h.mvarId! | return []
      closeFrame S g')
  return hwLeft ++ out

/-- **`x86_ret`**: a thread goal at its block's return (`hfin : … = .returned o`), the thread with
no frame: its execution to `o` (`Thread.exec_of_returned`), and, for a goal of the caller's return
(`FrameInfo.Returned`, a frame contract's `post`), its tag, return atoms, write frame and core's
`post` in the normal form; the parts left. -/
def retStep (S : Shared) (g : MVarId) (T : ThreadGoal) (o : Expr) : TacticM (List MVarId) := do
  let g ← execReturned g
  g.withContext do
  let hexec ← mkAppM ``Thread.exec_of_returned #[T.hF, T.ht, T.hfin]
  let ty ← instantiateMVars (← g.getType)
  -- the simp sets, while the goal is the main one (`mkSimpContext` elaborates in it)
  let ns ← fnNamespace T.F
  let r? ← do
    let_expr Exists _ body := ty | pure none
    let .lam _ _ b _ := body | pure none
    let_expr And _ P := b | pure none
    returned? (P.instantiate1 o)
  let fs ← match r? with
    | some r =>
      let mfC := r.getArg! 0 |>.getAppFn
      coreSimp (r.getArg! 2) (#[ns ++ `frameInfo] ++ (if mfC.isConst then #[mfC.constName!] else #[]))
    | none => callSimp #[ns ++ `frameInfo]
  if ty.isAppOf ``Thread.Exec then
    unless ← isDefEq (← inferType hexec) ty do throwError "x86_ret: another output{indentExpr ty}"
    g.assign hexec
    return []
  let_expr Exists _ body := ty
    | throwError "x86_ret: the goal is `Thread.Exec img t o` or `∃ o, Thread.Exec img t o ∧ P o`"
  let .lam _ _ b _ := body | throwError "x86_ret: the goal"
  let_expr And _ P := b | throwError "x86_ret: the goal"
  let P := P.instantiate1 o
  let gp ← mkFreshExprSyntheticOpaqueMVar P
  let us := ty.getAppFn.constLevels!
  g.assign (mkApp4 (mkConst ``Exists.intro us) (ty.getArg! 0) body o
    (← mkAppM ``And.intro #[hexec, gp]))
  let gp := gp.mvarId!
  let some r := r? | return ← closeProp S fs gp "x86_ret"
  let gp ← gp.replaceTargetDefEq r
  let gs ← runOn gp (evalTactic (← `(tactic| refine ⟨?_, ?_, ?_, ?_⟩)))
  let mut left := []
  for (g', i) in gs.toArray.zipIdx do
    let l ← g'.withContext do
      match i with
      | 0 => do
        let some g'' ← simpWith fs g' | return []
        closeAtom S g''
      | 1 => closeAtomsLit S fs g'
      | 2 => do
        let some g'' ← simpWith fs g' | return []
        closeFrame S g''
      | _ => closeProp S fs g' "x86_ret"
    left := left ++ l
  return left

/-- `x86_call`'s and `x86_ret`'s first step: the goal's thread at its transfer, the transfer's
registers and store as `x86_block` generalized them substituted back. -/
def threadAtTransfer (g : MVarId) : TacticM ThreadGoal := do
  let T ← threadGoal g
  let tr ← whnfR T.tr
  let parts? : Option (Expr × Expr) ←
    if tr.isAppOf ``CFG.Transfer.call || tr.isAppOf ``CFG.Transfer.jump then
      let l := if tr.isAppOf ``CFG.Transfer.call then tr.appFn!.appArg! else tr.appArg!
      let (_, A, M) ← locParts l
      pure (some (A, M))
    else if tr.isAppOf ``CFG.Transfer.returned then
      let o ← whnfR tr.appArg!
      let n := o.getAppNumArgs
      pure (if o.isAppOf ``CFG.Output.mk && n ≥ 3 then some (o.getArg! (n - 3), o.getArg! (n - 1))
        else none)
    else pure none
  let some (A, M) := parts? | return T
  substGeneralized A
  substGeneralized M
  threadGoal (← getMainGoal)

end X86Proofs.VM.Tactic

/-- `x86_call [lemmas]? hg (frame := mf)? (act := fr)?`: at a thread goal whose block calls or
jumps to `g` (`hfin : t.cursor.finish (dialect img.code) = .call ⟨.fn g, A, M⟩ sf` or `.jump …`, as
`x86_block` leaves it), the call through `g`'s frame contract
`hg : Satisfies img g (FrameInfo.withFrame mg code coreG)` (or its `.withAbiShape`), the caller's
frame read off the lift's call-site lemmas (`lift.py --call-frames`); the goals left: the core's
`pre` (its ABI's shape closed, `AbiShape`), the footprint's apartness from the caller's slots, and
the continuation (`hK`, the caller's atoms there; `hpost`; `hshape`, the returned values' shape;
`hframe`) or, at a tail jump, the footprint and the post (`VM/Refine/XCall.lean`). -/
syntax "x86_call" (" [" Lean.Parser.Tactic.simpLemma,* "]")? ppSpace term:max
  (" (" &"frame" " := " term ")")? (" (" &"act" " := " term ")")? : tactic

/-- `x86_ret [lemmas]?`: at a thread goal whose block returns (`hfin : … = .returned o`), the
thread with no frame, its execution to `o` and the caller's return (`FrameInfo.Returned`) in the
normal form; the parts left (`VM/Refine/XCall.lean`). -/
syntax "x86_ret" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

open Lean Elab Tactic Meta X86Proofs.VM.Tactic in
open X86Proofs.Refine.Tactic (traced) in
elab_rules : tactic
  | `(tactic| x86_call $[[$ls,*]]? $hg:term $[(frame := $mf)]? $[(act := $fr)]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    let S ← sharedNew ls
    let (hg, frame?, act?) ← withMainContext do
      let hg ← Term.elabTerm hg none
      let frame? ← mf.mapM fun e => Term.elabTerm e none
      let act? ← fr.mapM fun e => Term.elabTerm e none
      Term.synthesizeSyntheticMVarsNoPostponing
      return (← instantiateMVars hg, ← frame?.mapM instantiateMVars, ← act?.mapM instantiateMVars)
    let T ← threadAtTransfer (← getMainGoal)
    let g ← getMainGoal
    let gs ← g.withContext do
      let (hg, gName, mg, core) ← framedContract hg
      let tr ← whnfR T.tr
      let isCall := tr.isAppOf ``X86Proofs.CFG.Transfer.call
      unless isCall || tr.isAppOf ``X86Proofs.CFG.Transfer.jump do
        throwError "x86_call: the thread's block neither calls nor jumps{indentExpr tr}"
      let l := if isCall then tr.appFn!.appArg! else tr.appArg!
      let (label, A, M) ← locParts l
      let some callee ← fnTarget? label
        | throwError "x86_call: the {if isCall then "call" else "jump"} is not by name{indentExpr label}"
      unless ← isDefEq callee gName do
        throwError "x86_call: the block calls{indentExpr callee}\nnot `{gName}`"
      if isCall then
        traced (fun _ => return m!"x86_call: a call") <|
          callStep S g T hg mg core A M tr.appArg! frame? act?
      else
        traced (fun _ => return m!"x86_call: a tail jump") <| tailStep S g T hg mg core A M act?
    replaceMainGoal gs
  | `(tactic| x86_ret $[[$ls,*]]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    let S ← sharedNew ls
    let T ← threadAtTransfer (← getMainGoal)
    let g ← getMainGoal
    let gs ← g.withContext do
      let tr ← whnfR T.tr
      unless tr.isAppOf ``X86Proofs.CFG.Transfer.returned do
        throwError "x86_ret: the thread's block does not return{indentExpr tr}"
      retStep S g T tr.appArg!
    replaceMainGoal gs
