import X86Proofs.VM.Refine.Layout

/-!
# A function's contract from its user IR's refinement

A layout of a function whose every UIR block is matched (`Layout.BlockSimulation`, which
`x86_refine` proves a block at a time) gives the function's contract on the VM:
from a location related to a UIR location,
every execution of the UIR from there is matched by an execution of the function's thread, related
at the return.

- **The UIR an activation at a time.** `Program.ActExec P D u o`: from location `u`, the UIR's
  activation returns `o`, a jump going on in it and a call running its callee's activation to
  completion first, then resuming. It is the UIR's execution with no frame (`Program.Exec.actExec`,
  `Program.ActExec.exec`), structured so that a callee's execution is a part of its caller's: the
  induction that matches it needs no measure, however deep the recursion.
- **The function's runs.** `JumpRun.reaches`: a run along jumps is the thread's block steps;
  `Thread.blockStep_of_enter`, a block's step from its entry is the block's transfer.
- **The refinement.** `Layout.exec`: from a location related to `u` (`Layout.Rel`), the function's
  thread with no frame executes to a return related to the UIR's (`Layout.RetRel`). A UIR jump is
  the function's run to the related location; a return, its run to a related return; a call, its run
  to a block whose call matches it (`Layout.Calls.run`): the function itself, whose execution from
  its entry is this induction's on the callee's activation, spliced under the caller's frame
  (`Thread.Exec.splice`), or another function through its contract (`Satisfies.under`), then the
  caller's continuation.
- **The contract.** `Layout.satisfies`: with the UIR's label `lab` started at the function's entry,
  the function satisfies `L.spec img.code lab` (`VM/Refine/Layout.lean`) in every image that
  registers it at its placement with its code there (`FuncCode.Placed`, which the block
  obligations assume, and every image proves, `placed_<F>`); `Layout.machine`, the same on the
  bare machine through the image's certificate (`Satisfies.machine`), from a machine state where
  the UIR's entry is related;
  `Layout.machineAt`, from a machine state related to a thread inside the function (a UIR that
  starts after the function's calls).
-/

namespace X86Proofs.CFG

/-! ## The UIR an activation at a time -/

section ActExec

variable {Op : Nat → Type} {Label Value Store : Type} {signature : Label → Nat} {results : Nat}
  (P : Program Op Label signature results) (D : Dialect Op Value Store)

/-- From location `u`, the UIR's activation returns `o`: its block jumps to a location from which
it does; returns `o`; or calls a callee whose activation returns, accepted by the pushed frame,
which resumes to a location from which it does. -/
inductive Program.ActExec : CFG.Location Value Store Label signature →
    Output Value Store results → Prop where
  | jump {u u' : CFG.Location Value Store Label signature} {o : Output Value Store results} :
      P.runBlock D u = .jump u' → Program.ActExec u' o → Program.ActExec u o
  | ret {u : CFG.Location Value Store Label signature} {o : Output Value Store results} :
      P.runBlock D u = .returned o → Program.ActExec u o
  | call {u u₁ : CFG.Location Value Store Label signature}
      {uf : CFG.StackFrame Value Label signature results} {o₁ o : Output Value Store results} :
      P.runBlock D u = .call u₁ uf → Program.ActExec u₁ o₁ → uf.Accepts D o₁.tag = true →
      Program.ActExec (uf.resume o₁) o → Program.ActExec u o

variable {P D}

/-- The frames `s` under an activation that returns `o`, through activations of their
resumptions, return `o'`: with no frame `o'` is `o`; else the top frame accepts `o` and its
resumption's activation returns what the rest do. -/
def Program.Unwinds : List (CFG.StackFrame Value Label signature results) →
    Output Value Store results → Output Value Store results → Prop
  | [], o, o' => o' = o
  | fr :: rest, o, o' => fr.Accepts D o.tag = true ∧
      ∃ o₂, P.ActExec D (fr.resume o) o₂ ∧ Program.Unwinds rest o₂ o'

/-- The frames `s` under an activation that returns `o`, then the program, return `o'`: with no
frame `o'` is `o`; else the top frame accepts `o` and the program returns `o'` from its
resumption under the rest. -/
def Program.Resumed : List (CFG.StackFrame Value Label signature results) →
    Output Value Store results → Output Value Store results → Prop
  | [], o, o' => o' = o
  | fr :: rest, o, o' => fr.Accepts D o.tag = true ∧ P.Exec D ⟨fr.resume o, rest⟩ o'

/-- An execution under frames is an activation's, then its frames' (`Program.Unwinds`). -/
theorem Program.Exec.actExec_stack {st : CFG.State Value Store Label signature results}
    {o' : Output Value Store results} (h : P.Exec D st o') :
    ∃ o, P.ActExec D st.location o ∧ Program.Unwinds (P := P) (D := D) st.stack o o' := by
  induction h with
  | @done st o h =>
    change (P.runBlock D st.location).next D st.stack = .done o at h
    revert h
    generalize ht : P.runBlock D st.location = t
    rcases st with ⟨loc, _ | ⟨fr, rest⟩⟩ <;> cases t <;> intro h <;>
      simp only [Transfer.next, reduceCtorEq] at h
    · cases h
      exact ⟨o, .ret ht, rfl⟩
    · split at h <;> cases h
  | @next st st' o h _ ih =>
    obtain ⟨o₁, hact, hun⟩ := ih
    change (P.runBlock D st.location).next D st.stack = .next st' at h
    revert h
    generalize ht : P.runBlock D st.location = t
    cases t with
    | jump u' =>
      intro h
      cases h
      exact ⟨o₁, .jump ht hact, hun⟩
    | call u₁ uf =>
      intro h
      cases h
      obtain ⟨hacc, o₂, hact₂, hun₂⟩ := hun
      exact ⟨o₂, .call ht hact hacc hact₂, hun₂⟩
    | returned o₀ =>
      intro h
      rcases st with ⟨loc, _ | ⟨fr, rest⟩⟩
      · cases h
      · simp only [Transfer.next] at h
        split at h
        · cases h
          exact ⟨o₀, .ret ht, ‹_›, o₁, hact, hun⟩
        · cases h
    | stuck => intro h; cases h

/-- An execution with no frame is an activation's. -/
theorem Program.Exec.actExec {u : CFG.Location Value Store Label signature}
    {o : Output Value Store results} (h : P.Exec D ⟨u, []⟩ o) : P.ActExec D u o := by
  obtain ⟨o₁, hact, hun⟩ := h.actExec_stack
  cases hun
  exact hact

/-- An activation, then its frames' resumptions (`Program.Resumed`): an execution under them. -/
theorem Program.ActExec.exec_stack {u : CFG.Location Value Store Label signature}
    {o : Output Value Store results} (h : P.ActExec D u o) :
    ∀ (s : List (CFG.StackFrame Value Label signature results)) (o' : Output Value Store results),
      Program.Resumed (P := P) (D := D) s o o' → P.Exec D ⟨u, s⟩ o' := by
  induction h with
  | @jump u u' o ht _ ih =>
    intro s o' hr
    refine .next ?_ (ih s o' hr)
    change (P.runBlock D u).next D s = _
    rw [ht]
    rfl
  | @ret u o ht =>
    intro s o' hr
    cases s with
    | nil =>
      cases hr
      refine .done ?_
      change (P.runBlock D u).next D [] = _
      rw [ht]
      rfl
    | cons fr rest =>
      obtain ⟨hacc, he⟩ := hr
      refine .next ?_ he
      change (P.runBlock D u).next D (fr :: rest) = _
      rw [ht]
      simp only [Transfer.next, hacc, ↓reduceIte]
  | @call u u₁ uf o₁ o ht _ hacc _ ih₁ ih₂ =>
    intro s o' hr
    refine .next ?_ (ih₁ (uf :: s) o' ⟨hacc, ih₂ s o' hr⟩)
    change (P.runBlock D u).next D s = _
    rw [ht]
    rfl

/-- An activation is an execution with no frame. -/
theorem Program.ActExec.exec {u : CFG.Location Value Store Label signature}
    {o : Output Value Store results} (h : P.ActExec D u o) : P.Exec D ⟨u, []⟩ o :=
  h.exec_stack [] o rfl

/-- An execution with no frame is an activation's. -/
theorem Program.exec_iff_actExec {u : CFG.Location Value Store Label signature}
    {o : Output Value Store results} : P.Exec D ⟨u, []⟩ o ↔ P.ActExec D u o :=
  ⟨Program.Exec.actExec, Program.ActExec.exec⟩

end ActExec

end X86Proofs.CFG

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

/-! ## The function's runs -/

section Runs

variable {img : Image Ram} {f : Sym} {F : Func Ram}

/-- A thread entered at a block of a registered function steps by the block's transfer. -/
theorem Thread.blockStep_of_enter (hF : img.func f = some F) {b : Nat}
    {args : CFG.Values Value Reg.count} {m : Ram} {s : List (Frame Ram)} {t : Thread Ram}
    (h : Thread.enter img f b args m s = some t) :
    t.blockStep img = Thread.transfer img f b s (F.run img.code ⟨b, args, m⟩) := by
  obtain ⟨F', body, hF', hb, rfl⟩ := Thread.enter_eq_some h
  rw [hF] at hF'
  cases hF'
  rw [Thread.blockStep_enter hF, Func.run_of_blocks hb]

/-- A block the function has is entered. -/
theorem Thread.enter_isSome (hF : img.func f = some F) {b : Nat}
    (hb : (F.blocks b).isSome = true) (args : CFG.Values Value Reg.count) (m : Ram)
    (s : List (Frame Ram)) : ∃ t, Thread.enter img f b args m s = some t := by
  rw [Thread.enter_of_func hF]
  cases h : F.blocks b with
  | none => rw [h] at hb; cases hb
  | some body => exact ⟨_, rfl⟩

/-- A run along jumps is the thread's block steps, under any frames. -/
theorem JumpRun.reaches (hF : img.func f = some F) {l l' : Loc} (h : JumpRun F img.code l l')
    {s : List (Frame Ram)} {t : Thread Ram}
    (ht : Thread.enter img f l.label l.arguments l.store s = some t) :
    ∃ t', Thread.enter img f l'.label l'.arguments l'.store s = some t' ∧
      Thread.Reaches img t t' := by
  induction h generalizing t with
  | refl => exact ⟨t, ht, .refl _⟩
  | @jump l l' b args m hrun hb _ ih =>
    obtain ⟨t₁, ht₁⟩ := Thread.enter_isSome hF hb args m s
    obtain ⟨t', ht', hr⟩ := ih ht₁
    refine ⟨t', ht', .step ?_ hr⟩
    show t.blockStep img = .next t₁
    rw [Thread.blockStep_of_enter hF ht, hrun, Thread.transfer_jump_local, ht₁]
    rfl

end Runs

/-! ## The refinement -/

variable {UOp : Nat → Type} {ULabel UValue UStore : Type} {usig : ULabel → Nat} {results : Nat}
  {P : Program UOp ULabel usig results} {D : Dialect UOp UValue UStore} {fn : LiftedFn Ram}
  {π : Placement} {Ctx : Type} {img : Image Ram}

/-- A block's call that matches the UIR's call of `u₁` pushing `uf` (`Layout.Calls`), whose
callee's activation returns `o₁` accepted by `uf`: the callee, entered under the call frame, runs
to a return of some `lo` into it, which the frame accepts, the caller's continuation related to the
UIR's resumption. A call of the function itself runs by `ih`, the callee's execution from a
related entry; another function by its contract. -/
theorem Layout.Calls.run {L : Layout P D fn π Ctx} (hF : img.func fn.name = some (fn.ir π))
    {c : Ctx} {u₁ : CFG.Location UValue UStore ULabel usig}
    {uf : CFG.StackFrame UValue ULabel usig results} {g : Sym} {args : CFG.Values Value Reg.count}
    {m : Ram} {k : Nat} {guard : Option Value} {o₁ : Output UValue UStore results}
    (h : L.Calls img c u₁ uf g args m k guard)
    (ih : ∀ c' (l' : Loc), L.Rel img.code c' u₁ l' → ∃ t lo,
      Thread.enter img fn.name l'.label l'.arguments l'.store [] = some t ∧
        Thread.Exec img t lo ∧ L.RetRel img.code c' o₁ lo)
    (hexec : P.Exec D ⟨u₁, []⟩ o₁) (hacc : uf.Accepts D o₁.tag = true) :
    ∃ t₂ ur lo, Thread.enterFn img g args m [.call fn.name k guard] = some t₂ ∧
      Thread.Reaches img t₂ ur ∧ ur.blockStep img = Thread.ret img [.call fn.name k guard] lo ∧
      Frame.accepts guard lo.tag = true ∧
      L.Rel img.code c (uf.resume o₁) ⟨k, lo.values, lo.store⟩ := by
  rcases h with ⟨rfl, c', hrel, hres⟩ | ⟨S, hg, hS⟩
  · obtain ⟨t₀, lo, ht₀, hex, hret⟩ := ih c' _ hrel
    obtain ⟨ur, hur, hstep⟩ := hex.splice (Thread.enter_stack_eq ht₀) [.call fn.name k guard]
    refine ⟨t₀.withStack _, ur, lo, ?_, hur, hstep, hres o₁ lo hret hacc⟩
    rw [Thread.enterFn_of_func hF, Thread.enter_stack (stack := []) _]
    simp only [ht₀, Option.map_some]
  · obtain ⟨cg, hpre, hpost⟩ := hS o₁ hexec hacc
    obtain ⟨o, hp, t₂, ur, hent, hur, hstep⟩ := hg.under hpre [.call fn.name k guard]
    exact ⟨t₂, ur, o, hent, hur, hstep, hpost o hp⟩

/-- **The function refines the UIR.** With the function's code placed at `π` in the image and every
UIR block matched, from a location related to a UIR location `u` in context `c`, the activation the
UIR runs from `u` (`Program.ActExec`, an execution with no frame) is matched by an execution of the
function's thread with no frame, returning related to it. -/
theorem Layout.exec {L : Layout P D fn π Ctx} (hF : img.func fn.name = some (fn.ir π))
    (hp : fn.code.Placed π img.code) (blocks : ∀ label, L.BlockSimulation img label)
    {u : CFG.Location UValue UStore ULabel usig} {uo : Output UValue UStore results}
    (hu : P.ActExec D u uo) :
    ∀ (c : Ctx) (l : Loc), L.Rel img.code c u l → ∃ t lo,
      Thread.enter img fn.name l.label l.arguments l.store [] = some t ∧
        Thread.Exec img t lo ∧ L.RetRel img.code c uo lo := by
  induction hu with
  | @jump u u' o ht _ ih =>
    intro c l hrel
    have hm : L.MatchedBy img c l (P.runBlock D u) :=
      blocks u.label hp c u.arguments u.store l hrel
    rw [ht] at hm
    obtain ⟨l', hrun, hrel'⟩ := hm
    obtain ⟨t, ht⟩ := Thread.enter_isSome hF hrel.block l.arguments l.store []
    obtain ⟨t', ht', hr⟩ := hrun.reaches hF ht
    obtain ⟨t'', lo, ht'', hex, hret⟩ := ih c l' hrel'
    rw [ht'] at ht''
    cases ht''
    exact ⟨t, lo, ht, hr.exec hex, hret⟩
  | @ret u o ht =>
    intro c l hrel
    have hm : L.MatchedBy img c l (P.runBlock D u) :=
      blocks u.label hp c u.arguments u.store l hrel
    rw [ht] at hm
    obtain ⟨l₁, hrun, hret⟩ := hm
    obtain ⟨t, ht⟩ := Thread.enter_isSome hF hrel.block l.arguments l.store []
    obtain ⟨t₁, ht₁, hr⟩ := hrun.reaches hF ht
    revert hret
    generalize hr₁ : (fn.ir π).run img.code l₁ = tr
    intro hret
    cases tr with
    | returned lo =>
      refine ⟨t, lo, ht, hr.exec (.done ?_), hret⟩
      rw [Thread.blockStep_of_enter hF ht₁]
      change Thread.transfer img fn.name l₁.label [] ((fn.ir π).run img.code l₁) = _
      rw [hr₁]
      rfl
    | jump _ | call _ _ | stuck => exact hret.elim
  | @call u u₁ uf o₁ o ht hex₁ hacc _ ih₁ ih₂ =>
    intro c l hrel
    have hm : L.MatchedBy img c l (P.runBlock D u) :=
      blocks u.label hp c u.arguments u.store l hrel
    rw [ht] at hm
    obtain ⟨l₁, hrun, hcall⟩ := hm
    obtain ⟨t, ht⟩ := Thread.enter_isSome hF hrel.block l.arguments l.store []
    obtain ⟨t₁, ht₁, hr⟩ := hrun.reaches hF ht
    have hstep₁ := Thread.blockStep_of_enter hF ht₁
    change _ = Thread.transfer img fn.name l₁.label [] ((fn.ir π).run img.code l₁) at hstep₁
    revert hcall
    generalize hr₁ : (fn.ir π).run img.code l₁ = tr
    rw [hr₁] at hstep₁
    intro hcall
    -- the callee runs to a return into the call frame, then the caller's continuation
    have finish : ∀ {t₂ ur : Thread Ram} {lo : CFG.Output Value Ram Reg.count} {k : Nat}
        {guard : Option Value}, t₁.blockStep img = .next t₂ → Thread.Reaches img t₂ ur →
        ur.blockStep img = Thread.ret img [.call fn.name k guard] lo →
        Frame.accepts guard lo.tag = true →
        L.Rel img.code c (uf.resume o₁) ⟨k, lo.values, lo.store⟩ →
        ∃ t lo', Thread.enter img fn.name l.label l.arguments l.store [] = some t ∧
          Thread.Exec img t lo' ∧ L.RetRel img.code c o lo' := by
      intro t₂ ur lo k guard h1 hur hstep hacc' hrel'
      obtain ⟨t₃, lo', ht₃, hex₃, hret₃⟩ := ih₂ c _ hrel'
      have h2 : ur.blockStep img = .next t₃ := by
        rw [hstep, Thread.ret_call_of_accepts hacc', ht₃]
        rfl
      exact ⟨t, lo', ht, hr.exec (.next h1 (hur.exec (.next h2 hex₃))), hret₃⟩
    cases tr with
    | call tgt fr =>
      obtain ⟨tl, targs, tm⟩ := tgt
      cases tl with
      | fn g =>
        obtain ⟨k, hk, hcalls⟩ := hcall
        obtain ⟨t₂, ur, lo, ht₂, hur, hstep, hacc', hrel'⟩ := hcalls.run hF ih₁ hex₁.exec hacc
        refine finish ?_ hur hstep hacc' hrel'
        rw [hstep₁, Thread.transfer_call_fn_of _ _ _ _ _ _ _ hk, ht₂]
        rfl
      | dyn =>
        obtain ⟨k, hk, g, hat, hcalls⟩ := hcall
        obtain ⟨t₂, ur, lo, ht₂, hur, hstep, hacc', hrel'⟩ := hcalls.run hF ih₁ hex₁.exec hacc
        refine finish ?_ hur hstep hacc' hrel'
        rw [hstep₁, Thread.transfer_call_dyn_of _ _ _ _ _ _ hk, Thread.enterAt_of_fnAt hat, ht₂]
        rfl
      | «local» _ | sys | trap | sigreturn => exact hcall.elim
    | jump _ | returned _ | stuck => exact hcall.elim

/-- **A function's contract from its layout.** With every UIR block matched and the UIR's label
`lab` started at the function's entry, the function satisfies `L.spec img.code lab` in every image
that registers it at its placement with its code there (`hp`, which the image proves,
`placed_<F>`): from an entry where the UIR runs from `lab` to an output, with the atoms and the
frame, it returns related to that output. -/
theorem Layout.satisfies {L : Layout P D fn π Ctx} {lab : ULabel}
    (he : img.entry fn.name = some ⟨fn, π⟩) (hp : fn.code.Placed π img.code)
    (hstart : L.start lab = some (fn.ir π).entry)
    (hblock : ((fn.ir π).blocks (fn.ir π).entry).isSome = true)
    (blocks : ∀ label, L.BlockSimulation img label) :
    Satisfies img fn.name (L.spec img.code lab) := by
  have hF : img.func fn.name = some (fn.ir π) := Image.func_of_entry he
  rintro ⟨c, p, uo⟩ args mem ⟨hexec, hatoms, hframe⟩
  obtain ⟨t, lo, ht, hex, hret⟩ := Layout.exec hF hp blocks hexec.actExec c
    ⟨(fn.ir π).entry, args, mem⟩ ⟨hstart, hblock, ⟨p, rfl, rfl, hatoms⟩, hframe⟩
  exact ⟨t, lo, by rw [Thread.enterFn_of_func hF]; exact ht, hex, hret⟩

/-- **A function on the bare machine, from its layout.** Function `fn` registered in an image
certified at the bare machine (`G`) at placement `π`, its code there (`hp`), with every UIR block of
its layout matched and the UIR's label `lab` started at its entry: called from a machine state at
its entry address with the library's entry assumptions, where `lab`'s atoms of parameters `p` hold
in an activation `c` of the machine's registers and memory, the memory keeps the activation's
frame, and the UIR runs from `lab` to an output `uo`, at any return boundary outside the code, the
machine runs (returning either way) to a state related to the VM's return (`ThreadRetRel`), which
is related to `uo` (`Layout.RetRel`), keeping what no instruction writes (`Satisfies.machine` of
`Layout.satisfies`). -/
theorem Layout.machine [Bindings] {L : Layout P D fn π Ctx} {lab : ULabel}
    (G : Image.Instrs bareMachine img) (he : img.entry fn.name = some ⟨fn, π⟩)
    (hp : fn.code.Placed π img.code) (hstart : L.start lab = some (fn.ir π).entry)
    (hblock : ((fn.ir π).blocks (fn.ir π).entry).isSome = true)
    (blocks : ∀ label, L.BlockSimulation img label) {s : RamState} {c : Ctx} {p : L.Params lab}
    {uo : Output UValue UStore results} {boundary : ReturnBoundary}
    (hready : EntryReady img.code s) (hrip : s.RIP = (Entry.mk fn π).addr)
    (hexec : P.Exec D ⟨⟨lab, L.args lab p, L.store lab p⟩, []⟩ uo)
    (hatoms : Refine.Atom.All img.code (regsOf s) s.external (L.atoms lab c p))
    (hframe : Refine.RamWriteFrame (L.original c) s.external (L.regions c))
    (hout : ReturnOutside boundary img.code) :
    ∃ o t, (machineAnyReturn boundary).Exec s t ∧ ThreadRetRel bareMachine img fn.sig.ret o t ∧
      fixedPart t = fixedPart s ∧ L.RetRel img.code c uo o :=
  Satisfies.machine G he (Layout.satisfies he hp hstart hblock blocks) (c := (c, p, uo)) hready
    hrip ⟨hexec, hatoms, hframe⟩ hout

/-- **A run from inside a function, on the bare machine.** With `fn`'s code placed in the image
(`hp`) and every UIR block of a layout of `fn` matched, from a location `l` of the function related
to a UIR location `u` from which the UIR runs to `uo` (a UIR that starts inside the function, after
its calls, say), a machine state related to the thread entered at `l` (`ThreadRel`, the outermost
return asked to fix `base`) runs, at any return boundary outside the code, to a state related to
the function's return (`ThreadRetRel`), which is related to `uo` (`Layout.RetRel`): `Layout.exec`
through the bare machine's simulation of the VM (`Image.blockSimulation`). -/
theorem Layout.machineAt [Bindings] {L : Layout P D fn π Ctx} (G : Image.Instrs bareMachine img)
    (he : img.entry fn.name = some ⟨fn, π⟩) (hp : fn.code.Placed π img.code)
    (blocks : ∀ label, L.BlockSimulation img label)
    {u : CFG.Location UValue UStore ULabel usig} {uo : Output UValue UStore results}
    (hexec : P.Exec D ⟨u, []⟩ uo) {c : Ctx} {l : Loc} (hrel : L.Rel img.code c u l)
    {base : Nat} {t : Thread Ram} {s : RamState}
    (ht : Thread.enter img fn.name l.label l.arguments l.store [] = some t)
    (hts : ThreadRel G base t s) {boundary : ReturnBoundary}
    (hout : ReturnOutside boundary img.code) :
    ∃ o t', (machineAnyReturn boundary).Exec s t' ∧ ThreadRetRel bareMachine img base o t' ∧
      L.RetRel img.code c uo o := by
  have hF : img.func fn.name = some (fn.ir π) := Image.func_of_entry he
  obtain ⟨t₁, lo, ht₁, hex, hret⟩ := Layout.exec hF hp blocks hexec.actExec c l hrel
  rw [ht] at ht₁
  cases ht₁
  obtain ⟨t', he', hr⟩ := (Image.blockSimulation G base hout).exec hex.sem hts
  exact ⟨lo, t', he', hr, hret⟩

end X86Proofs.VM
