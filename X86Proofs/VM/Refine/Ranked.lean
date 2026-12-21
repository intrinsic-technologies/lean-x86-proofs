import X86Proofs.VM.Refine.Exec

/-!
# Ranked invariants: a function's total contract from an invariant at its labels

An invariant (`VM.Inv`, `VM/Refine/Inv.lean`) gives partial correctness: every execution that
returns returns where its done atoms hold (`Inv.sound` assumes the execution). A contract
(`Satisfies`) is total: the function returns. A **ranked invariant** adds what that needs, a rank
that decreases from label to label, so that no run goes round a loop for ever, and no stuck block:

- `RankedInv fn π Ctx`: the blocks it labels (`labels`, where a run between labels stops), and per
  block `b` of the function its parameters (`Params b`, the values that change from one visit to
  the next, such as a loop's counter), the atoms that hold at a location there (`atoms b c p`) and
  its rank (`rank b c p`, a `Nat`); for a whole activation with context `c` its return's atoms
  (`done c`) and return address (`retAddr c`), and the memory at its entry (`original c`) and the
  regions it may write (`regions c`), whose write frame every label and the return keep. The atoms
  and the rank of a block it does not label are not read.
- `RankedInv.Below I code c r l`: `l` is at a label, a block of the function, some parameters'
  atoms hold there with a rank below `r`, and the memory keeps the frame.
- **A label's obligation** (`RankedInv.LabelVC I img b`): with the function's code placed at `π` in
  the image (`FuncCode.Placed`, as a layout's `BlockSimulation` assumes it), from every location at
  block `b` where the atoms of parameters `p` hold in context `c` and the frame is kept, the
  function runs along jumps (`Ahead`, a block at a time, through blocks it does not label) to an
  **exit** (`RankedInv.Exit`) of rank below `p`'s: a label again (`Below`), or a block whose
  transfer (`RankedInv.Next`) is a return where the done atoms hold (`RankedInv.Done`), or a call
  by name or through a pointer the image resolves, of a function through its contract
  (`RankedInv.Calls`: `Satisfies img g S`, its precondition holding, every return satisfying its
  postcondition accepted by the call frame's guard and resuming the caller at its continuation
  block, a label below the rank). A stuck block, a tail call and the kernel are not exits.
  The invariant is **inductive** (`RankedInv.Inductive`) when every label's obligation holds.
- **Total correctness** (`RankedInv.satisfies`): with the invariant inductive and the entry block
  a label, the function satisfies `I.spec img.code` in every image that registers it at its
  placement with its code there: from an entry where the invariant holds (of any rank) with the
  frame kept, it returns where `done` holds, to `retAddr`, the frame kept. No termination
  hypothesis: the proof (`RankedInv.reaches_ret`) is an induction on the rank, a run between labels
  finite by `Ahead`, a callee's run by its contract (`Satisfies.under`, spliced under the caller's
  frame).

`x86_ranked` (`VM/Refine/XRanked.lean`) proves a label's obligation: it runs the function from the
label to the next labels, calls and returns, as `x86_refine` runs it, and closes each exit.

**Calls and recursion.** A call is matched through the callee's contract, as `Inv.Calls`' second
case and `Layout.Calls`' do, with the frame's acceptance an obligation (a total contract must go
on). A call of the function itself is the same: through a contract of the function, which
`Satisfies.of_ranked` (`VM/Ranked.lean`) gives as the induction hypothesis below the current rank
(`SatisfiesBelow`). So `Inv.Calls`' first case (a self call entered in a callee's context) is not
needed here.

**Against `Inv`.** `Inv`'s atoms at a block are a function of the activation's context alone, which
is fixed for the activation, so a register that changes from one iteration to the next has no atom
there; a loop needs the per-visit parameters `Params`, as a layout's labels have. A ranked
invariant is not an `Inv` with a rank for that reason.

A function with a loop has its contract proved through a ranked invariant (for example a Fibonacci
function: its loop's rank the iterations left, each label by one `x86_ranked`).
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

/-! ## Ranked invariants -/

/-- A ranked invariant of the function `fn` at placement `π`, per activation with ghost context
`Ctx`: the blocks it labels; per block, its parameters, the atoms that hold at a location there and
the rank (read at a label only); per activation, the return's atoms and address, the memory at
entry and the regions it may write. -/
structure RankedInv (fn : LiftedFn Ram) (π : Placement) (Ctx : Type) where
  /-- The blocks it labels: where a run between labels stops. -/
  labels : List Nat
  /-- The values a location at the block carries that change from one visit to the next. -/
  Params : Nat → Type
  /-- What holds at a location at the block, with parameters `p`. -/
  atoms : (b : Nat) → Ctx → Params b → List Refine.Atom
  /-- The rank there, which decreases from label to label. -/
  rank : (b : Nat) → Ctx → Params b → Nat
  /-- What holds of a return. -/
  done : Ctx → List Refine.Atom
  /-- The address an activation's `ret` pops. -/
  retAddr : Ctx → BitVec 64
  /-- The memory at an activation's entry. -/
  original : Ctx → Ram
  /-- Where an activation may write. -/
  regions : Ctx → List Prelude.MemoryRegion

variable {fn : LiftedFn Ram} {π : Placement} {Ctx : Type}

/-- The invariant holds at location `l` in an activation with context `c` with a rank below `r`:
`l` is at a label, a block of the function, its values some parameters' whose atoms hold and whose
rank is below `r`, and its memory keeps the frame. -/
structure RankedInv.Below (I : RankedInv fn π Ctx) (code : CodeMap) (c : Ctx) (r : Nat) (l : Loc) :
    Prop where
  label : l.label ∈ I.labels
  block : ((fn.ir π).blocks l.label).isSome = true
  params : ∃ p, Refine.Atom.All code l.arguments l.store (I.atoms l.label c p) ∧
    I.rank l.label c p < r
  frame : Refine.RamWriteFrame (I.original c) l.store (I.regions c)

/-- A return of an activation with context `c`: tagged with its return address, its done atoms
holding, its memory keeping the frame. -/
structure RankedInv.Done (I : RankedInv fn π Ctx) (code : CodeMap) (c : Ctx)
    (o : CFG.Output Value Ram Reg.count) : Prop where
  tag : o.tag = some ⟨64, I.retAddr c⟩
  atoms : Refine.Atom.All code o.values o.store (I.done c)
  frame : Refine.RamWriteFrame (I.original c) o.store (I.regions c)

/-- A call, in an activation with context `c` from a label of rank below `r`, of function `g` with
arguments `args` and memory `m`, resuming at block `k` under the guard `guard`, through a contract
of `g`: its precondition holds, and every return satisfying its postcondition is accepted by the
guard and resumes the caller at a label below `r`. -/
def RankedInv.Calls (I : RankedInv fn π Ctx) (img : Image Ram) (c : Ctx) (r : Nat) (g : Sym)
    (args : CFG.Values Value Reg.count) (m : Ram) (k : Nat) (guard : Option Value) : Prop :=
  ∃ S : FnSpec Ram, Satisfies img g S ∧ ∃ cg, S.pre cg args m ∧ ∀ o, S.post cg o →
    Frame.accepts guard o.tag = true ∧ I.Below img.code c r ⟨k, o.values, o.store⟩

/-- What a block's transfer must be where a run from a label of rank below `r` stops, in context
`c`: a call by name, or through a pointer the image resolves, with its continuation a block of the
function (`RankedInv.Calls`); a return where the done atoms hold. Anything else (a stuck block, a
tail call, the kernel) is not allowed. -/
def RankedInv.Next (I : RankedInv fn π Ctx) (img : Image Ram) (c : Ctx) (r : Nat) :
    CFG.Transfer Value Ram Target Target.sig Reg.count → Prop
  | .call ⟨.fn g, args, m⟩ fr => ∃ k, fr.target = .local k ∧ I.Calls img c r g args m k fr.guard
  | .call ⟨.dyn, args, m⟩ fr => ∃ k, fr.target = .local k ∧ ∃ g,
      img.fnAt (dynAddr args) = some g ∧ I.Calls img c r g (dynArgs args) m k fr.guard
  | .returned o => I.Done img.code c o
  | _ => False

/-- Where a run from a label of rank below `r` may stop: at a label again, below `r`, or at a block
whose transfer is a call or a return as `RankedInv.Next` asks. -/
def RankedInv.Exit (I : RankedInv fn π Ctx) (img : Image Ram) (c : Ctx) (r : Nat) (l : Loc) :
    Prop :=
  I.Below img.code c r l ∨ I.Next img c r ((fn.ir π).run img.code l)

/-- The obligation of label `b`: with the function's code placed at `π` in the image (from which a
store's apartness from its own instruction follows, as in a layout's `BlockSimulation`), from every
location at `b` where the atoms of parameters `p` hold in context `c` and the memory keeps the
frame, the function runs along jumps to an exit of rank below `p`'s. -/
def RankedInv.LabelVC (I : RankedInv fn π Ctx) (img : Image Ram) (b : Nat) : Prop :=
  fn.code.Placed π img.code →
    ∀ (c : Ctx) (p : I.Params b) (args : CFG.Values Value Reg.count) (m : Ram),
      Refine.Atom.All img.code args m (I.atoms b c p) →
      Refine.RamWriteFrame (I.original c) m (I.regions c) →
      Ahead (fn.ir π) img.code (I.Exit img c (I.rank b c p)) ⟨b, args, m⟩

/-- The ranked invariant is inductive: every label's obligation holds. -/
def RankedInv.Inductive (I : RankedInv fn π Ctx) (img : Image Ram) : Prop :=
  ∀ b ∈ I.labels, I.LabelVC img b

/-- The contract a ranked invariant gives the function: its context the activation's; at the
entry, the atoms of some parameters at the entry block and the frame (of any rank); at the return,
`RankedInv.Done`. -/
def RankedInv.spec (I : RankedInv fn π Ctx) (code : CodeMap) : FnSpec Ram where
  Ctx := Ctx
  pre c args m := (∃ p, Refine.Atom.All code args m (I.atoms (fn.ir π).entry c p)) ∧
    Refine.RamWriteFrame (I.original c) m (I.regions c)
  post c o := I.Done code c o

/-! ## Proving the obligations -/

section Obligations

variable {I : RankedInv fn π Ctx} {img : Image Ram} {code : CodeMap} {c : Ctx} {r r' : Nat}
  {l : Loc}

/-- Below a rank, below every higher one. -/
theorem RankedInv.Below.mono (h : I.Below code c r l) (hr : r ≤ r') : I.Below code c r' l := by
  obtain ⟨hl, hb, ⟨p, ha, hp⟩, hf⟩ := h
  exact ⟨hl, hb, ⟨p, ha, Nat.lt_of_lt_of_le hp hr⟩, hf⟩

/-- A label again, below the rank: an exit. -/
theorem RankedInv.exit_below (h : I.Below img.code c r l) : I.Exit img c r l := .inl h

/-- A block whose transfer is a call or a return as `RankedInv.Next` asks: an exit. -/
theorem RankedInv.exit_next (h : I.Next img c r ((fn.ir π).run img.code l)) : I.Exit img c r l :=
  .inr h

/-- One block towards an exit (`Ahead.of_step`): a jump to a block of the function goes on from
there (`Onward.jump`, then the exit there, `Ahead.here`, or more blocks), a call or a return is
`RankedInv.Next`. -/
theorem RankedInv.ahead_of_step
    (h : Onward (fn.ir π) img.code (I.Exit img c r) (I.Next img c r) ((fn.ir π).run img.code l)) :
    Ahead (fn.ir π) img.code (I.Exit img c r) l :=
  Ahead.of_step (fun _ h => .inr h) h

/-- A return where the done atoms hold, tagged with the return address, the frame kept. -/
theorem RankedInv.next_returned {o : CFG.Output Value Ram Reg.count} (h : I.Done img.code c o) :
    I.Next img c r (.returned o) := h

/-- A call by name of `g` through its contract, its continuation block `k`. -/
theorem RankedInv.next_call {g : Sym} {args : CFG.Values Value Reg.count} {m : Ram}
    {fr : CFG.StackFrame Value Target Target.sig Reg.count} {k : Nat}
    (hk : fr.target = .local k) (h : I.Calls img c r g args m k fr.guard) :
    I.Next img c r (.call ⟨.fn g, args, m⟩ fr) := ⟨k, hk, h⟩

/-- A call of `g` through its contract `S`: its precondition at some context `cg`, every return
satisfying the postcondition accepted and resuming at a label below the rank. -/
theorem RankedInv.calls_of_satisfies {g : Sym} {args : CFG.Values Value Reg.count} {m : Ram}
    {k : Nat} {guard : Option Value} {S : FnSpec Ram} (hg : Satisfies img g S) {cg : S.Ctx}
    (hpre : S.pre cg args m)
    (hpost : ∀ o, S.post cg o →
      Frame.accepts guard o.tag = true ∧ I.Below img.code c r ⟨k, o.values, o.store⟩) :
    I.Calls img c r g args m k guard :=
  ⟨S, hg, cg, hpre, hpost⟩

/-- A call of `g` through a frame contract (`FrameInfo.withFrame mg img.code coreG`, the callee
proved on its own): the callee's activation `fr'` (its memory at entry the call's, its entry atoms
holding of the call's registers) and a context `cg` of the core whose `pre` holds, every return of
which (`FrameInfo.Returned`) the call frame's guard accepts and resumes the caller at a label below
the rank. `x86_ranked` applies it with such a contract in context. -/
theorem RankedInv.calls_framed {g : Sym} {args : CFG.Values Value Reg.count} {m : Ram} {k : Nat}
    {guard : Option Value} {mg : FrameInfo} {coreG : FnCore}
    (hg : Satisfies img g (mg.withFrame img.code coreG))
    (h : ∃ (fr' : Activation) (cg : coreG.Ctx), m = fr'.original ∧
      Refine.Atom.All img.code args m (mg.entryAtoms fr') ∧ coreG.pre cg fr' args m ∧
      ∀ lo, mg.Returned img.code coreG fr' cg lo →
        Frame.accepts guard lo.tag = true ∧ I.Below img.code c r ⟨k, lo.values, lo.store⟩) :
    I.Calls img c r g args m k guard := by
  obtain ⟨fr', cg, horig, hentry, hpre, hret⟩ := h
  exact ⟨_, hg, (fr', cg), ⟨horig, hentry, hpre⟩, hret⟩

end Obligations

/-! ## Total correctness -/

section Sound

variable {I : RankedInv fn π Ctx} {img : Image Ram}

/-- A call through a contract, then the caller from its continuation: a thread whose block step
enters the callee `g` under the call frame (continuation `k`, guard `guard`) over frames `s`, where
the call meets `RankedInv.Calls` below rank `r` and every label below `r` runs to a return into `s`
(`ih`), runs to a return into `s` where the done atoms hold. -/
theorem RankedInv.call_resume (hF : img.func fn.name = some (fn.ir π)) {c : Ctx} {r : Nat}
    {g : Sym} {args : CFG.Values Value Reg.count} {m : Ram} {k : Nat} {guard : Option Value}
    (hcalls : I.Calls img c r g args m k guard) {s : List (Frame Ram)} {t : Thread Ram}
    (hstep : t.blockStep img =
      .ofOption (Thread.enterFn img g args m (.call fn.name k guard :: s)))
    (ih : ∀ (l : Loc) (t : Thread Ram), I.Below img.code c r l →
      Thread.enter img fn.name l.label l.arguments l.store s = some t →
      ∃ u o, Thread.Reaches img t u ∧ u.blockStep img = Thread.ret img s o ∧
        I.Done img.code c o) :
    ∃ u o, Thread.Reaches img t u ∧ u.blockStep img = Thread.ret img s o ∧
      I.Done img.code c o := by
  obtain ⟨S, hg, cg, hpre, hpost⟩ := hcalls
  obtain ⟨og, hp, t₂, u₂, hent, hr, hret⟩ := hg.under hpre (.call fn.name k guard :: s)
  obtain ⟨hacc, hb⟩ := hpost og hp
  obtain ⟨t₃, ht₃⟩ := Thread.enter_isSome (b := k) hF hb.block og.values og.store s
  obtain ⟨u, o, hu, hretu, hdone⟩ := ih _ t₃ hb ht₃
  have h₁ : t.blockStep img = .next t₂ := by
    rw [hstep, hent]
    rfl
  have h₂ : u₂.blockStep img = .next t₃ := by
    rw [hret, Thread.ret_call_of_accepts hacc, ht₃]
    rfl
  exact ⟨u, o, .step h₁ (hr.trans (.step h₂ hu)), hretu, hdone⟩

/-- **Every label runs to a return.** With the ranked invariant inductive, from a thread of the
function (under any frames `s`) at a location where the invariant holds in context `c` below rank
`r`, the thread reaches one whose block step returns into `s` with an output where the done atoms
hold. By induction on `r`: a run from a label goes along jumps to an exit of lower rank (a label,
by the induction; a call, its callee by its contract, then the continuation, a label, by the
induction; a return). -/
theorem RankedInv.reaches_ret (hF : img.func fn.name = some (fn.ir π))
    (hp : fn.code.Placed π img.code) (hI : I.Inductive img) (r : Nat) :
    ∀ (c : Ctx) (l : Loc) (s : List (Frame Ram)) (t : Thread Ram),
      I.Below img.code c r l → Thread.enter img fn.name l.label l.arguments l.store s = some t →
      ∃ u o, Thread.Reaches img t u ∧ u.blockStep img = Thread.ret img s o ∧
        I.Done img.code c o := by
  induction r with
  | zero =>
    intro c l s t hb
    obtain ⟨-, -, ⟨_, -, hr⟩, -⟩ := hb
    exact absurd hr (Nat.not_lt_zero _)
  | succ r ih =>
  intro c l s t hb ht
  obtain ⟨hl, -, ⟨p, hatoms, hrank⟩, hframe⟩ := hb
  have hle : I.rank l.label c p ≤ r := Nat.le_of_lt_succ hrank
  -- the labels below `p`'s rank, by the induction
  have ih' : ∀ (l : Loc) (t : Thread Ram), I.Below img.code c (I.rank _ c p) l →
      Thread.enter img fn.name l.label l.arguments l.store s = some t →
      ∃ u o, Thread.Reaches img t u ∧ u.blockStep img = Thread.ret img s o ∧
        I.Done img.code c o :=
    fun l t hb ht => ih c l s t (hb.mono hle) ht
  obtain ⟨l', hrun, hexit⟩ := hI l.label hl hp c p l.arguments l.store hatoms hframe
  obtain ⟨t', ht', hreach⟩ := hrun.reaches hF ht
  rcases hexit with hb' | hnext
  · obtain ⟨u, o, hu, hret, hdone⟩ := ih' l' t' hb' ht'
    exact ⟨u, o, hreach.trans hu, hret, hdone⟩
  · have hstep := Thread.blockStep_of_enter hF ht'
    revert hstep hnext
    generalize (fn.ir π).run img.code l' = tr
    intro hnext hstep
    match tr, hnext with
    | .returned o, hdone =>
      refine ⟨t', o, hreach, ?_, hdone⟩
      rw [hstep, Thread.transfer_returned]
    | .call ⟨.fn g, args, m⟩ fr, ⟨k, hk, hcalls⟩ =>
      rw [Thread.transfer_call_fn_of _ _ _ _ _ _ _ hk] at hstep
      obtain ⟨u, o, hu, hret, hdone⟩ := RankedInv.call_resume hF hcalls hstep ih'
      exact ⟨u, o, hreach.trans hu, hret, hdone⟩
    | .call ⟨.dyn, args, m⟩ fr, ⟨k, hk, g, hat, hcalls⟩ =>
      rw [Thread.transfer_call_dyn_of _ _ _ _ _ _ hk, Thread.enterAt_of_fnAt hat] at hstep
      obtain ⟨u, o, hu, hret, hdone⟩ := RankedInv.call_resume hF hcalls hstep ih'
      exact ⟨u, o, hreach.trans hu, hret, hdone⟩
    | .call ⟨.local _, _, _⟩ _, h => nomatch h
    | .call ⟨.sys, _, _⟩ _, h => nomatch h
    | .call ⟨.trap, _, _⟩ _, h => nomatch h
    | .call ⟨.sigreturn, _, _⟩ _, h => nomatch h
    | .jump _, h => nomatch h
    | .stuck, h => nomatch h

/-- **Total correctness.** With the ranked invariant inductive and its entry block a label, the
function satisfies `I.spec img.code` in every image that registers it at its placement with its
code there (and has its entry block): from an entry where the invariant holds with the frame kept,
its thread returns, never stuck, where the done atoms hold, to the return address, the frame
kept. -/
theorem RankedInv.satisfies (hF : img.func fn.name = some (fn.ir π))
    (hp : fn.code.Placed π img.code) (hI : I.Inductive img)
    (hentry : (fn.ir π).entry ∈ I.labels)
    (hblock : ((fn.ir π).blocks (fn.ir π).entry).isSome = true) :
    Satisfies img fn.name (I.spec img.code) := by
  rintro c args m ⟨⟨p, hatoms⟩, hframe⟩
  obtain ⟨t, ht⟩ := Thread.enter_isSome hF hblock args m []
  obtain ⟨u, o, hu, hret, hdone⟩ := RankedInv.reaches_ret hF hp hI _ c
    ⟨(fn.ir π).entry, args, m⟩ [] t ⟨hentry, hblock, ⟨p, hatoms, Nat.lt_succ_self _⟩, hframe⟩ ht
  refine ⟨t, o, ?_, hu.exec (.done ?_), hdone⟩
  · rw [Thread.enterFn_of_func hF]
    exact ht
  · rw [hret, Thread.ret_nil]

end Sound

end X86Proofs.VM
