import X86Proofs.VM.Refine.Exec
import X86Proofs.VM.Refine.Frame

/-!
# A layout's refinement up to an internal label

`Layout.exec` (`VM/Refine/Exec.lean`) matches a UIR execution to the function's thread all the way
to a return. A proof that composes a function from pieces (a loop, then a call, then another loop)
wants to stop at a label inside the function instead: run the UIR's blocks until it reaches a
label of `stop`, and continue from the related location there with another argument.

- `JumpRun.trans`, `Ahead.bind`: runs along jumps compose, and so does reaching a location set
  (`Ahead`) followed by reaching another from each of its locations; `Ahead.imp`, a larger set.
- `Ahead.loop`: a counted loop. With an invariant `Inv n` (`n` iterations left), if each
  iteration runs along jumps back to the invariant with fewer left or to the exit `E`, the exit
  is reached. No UIR execution is needed: the count is the measure
  (`BareMetalLiftExamples/Fib/Ranked.lean` proves Fib's loop in its layout so).
- `Ahead.thread`: reaching a location set, then an execution of the thread from each of its
  locations, is an execution from the start.
- `Layout.ahead_of_jump`: a UIR block that jumps, simulated, from a related location: a run along
  jumps to a location related to the jump's target. `Program.Reaches`: the UIR's runs along jumps
  only, and `Layout.ahead_of_reaches` the same for such a run.
- `Layout.exec_until`: given a block simulation for every label not in `stop`, each of which ends
  in a jump, a UIR execution from `u` reaches, from a location related to `u`, a location where
  `E` holds, as soon as `hend` gives `E` at every related location of a `stop` label the execution
  reaches. No return of the function is needed; the end is the consumer's.
- `Layout.exec_until_ret`: the same up to one label `s` whose block returns (`out p` from its
  parameters `p`): the location reached is related to `s`'s at parameters whose return is the
  execution's output, the UIR's determinism done once.
- **Rebasing.** An activation's memory at entry (`Activation.original`) is read by no frame atom
  (`FrameInfo.atomsAt_original`, `Activation.rebase`), only by the write frame a relation keeps. So
  a piece that starts inside the function may take the memory at its start as the activation's
  (`Layout.Rel.rebaseFrame`); `Layout.Rel.rebase` moves a relation to any context with the same
  atoms whose frame the memory keeps (back, with `RamWriteFrame.trans`).
-/

namespace X86Proofs.CFG

/-! ## The UIR along jumps -/

section Reaches

variable {Op : Nat → Type} {Label Value Store : Type} {signature : Label → Nat} {results : Nat}
  (P : Program Op Label signature results) (D : Dialect Op Value Store)

/-- The UIR runs from location `u` to `u'` along jumps only (no call, no return): reachability
inside one activation. -/
inductive Program.Reaches :
    CFG.Location Value Store Label signature → CFG.Location Value Store Label signature → Prop where
  | refl (u : CFG.Location Value Store Label signature) : Program.Reaches u u
  | jump {u u' u'' : CFG.Location Value Store Label signature} :
      P.runBlock D u = .jump u' → Program.Reaches u' u'' → Program.Reaches u u''

variable {P D}

/-- One jump. -/
theorem Program.Reaches.single {u u' : CFG.Location Value Store Label signature}
    (h : P.runBlock D u = .jump u') : P.Reaches D u u' :=
  .jump h (.refl u')

/-- Runs along jumps compose. -/
theorem Program.Reaches.trans {u u' u'' : CFG.Location Value Store Label signature}
    (h : P.Reaches D u u') (h' : P.Reaches D u' u'') : P.Reaches D u u'' := by
  induction h with
  | refl => exact h'
  | jump hj _ ih => exact .jump hj (ih h')

/-- A run along jumps, then an activation: an activation from the start. -/
theorem Program.Reaches.actExec {u u' : CFG.Location Value Store Label signature}
    {o : Output Value Store results} (h : P.Reaches D u u') (he : P.ActExec D u' o) :
    P.ActExec D u o := by
  induction h with
  | refl => exact he
  | jump hj _ ih => exact .jump hj (ih he)

end Reaches

end X86Proofs.CFG

namespace X86Proofs.VM
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

/-- Two runs along jumps make one. -/
theorem JumpRun.trans {F : Func Ram} {code : CodeMap} {a b c : Loc}
    (h : JumpRun F code a b) (h' : JumpRun F code b c) : JumpRun F code a c := by
  induction h with
  | refl => exact h'
  | jump hs hb _ ih => exact .jump hs hb (ih h')

/-- Reaching `E`, then `E'` from every location of `E`, reaches `E'`. -/
theorem Ahead.bind {F : Func Ram} {code : CodeMap} {E E' : Loc → Prop} {l : Loc}
    (h : Ahead F code E l) (h' : ∀ l', E l' → Ahead F code E' l') :
    Ahead F code E' l := by
  obtain ⟨l', hr, he⟩ := h
  obtain ⟨l'', hr', he'⟩ := h' l' he
  exact ⟨l'', hr.trans hr', he'⟩

/-- Reaching `E`, every location of which is one of `E'`, reaches `E'`. -/
theorem Ahead.imp {F : Func Ram} {code : CodeMap} {E E' : Loc → Prop} {l : Loc}
    (h : Ahead F code E l) (h' : ∀ l', E l' → E' l') : Ahead F code E' l :=
  h.bind fun l' he => Ahead.here (h' l' he)

/-- **A counted loop.** `Inv n` is the loop's invariant with `n` iterations left (at its label, a
location related to the UIR's loop head with a counter of `n`, say). If from every location of
`Inv n` the function runs along jumps either to one of `Inv n'` with `n' < n` (one iteration) or to
one of `E` (the exit), then from every location of `Inv n` it runs along jumps to one of `E`. By
induction on `n`; each iteration may run any number of blocks. -/
theorem Ahead.loop {F : Func Ram} {code : CodeMap} {Inv : Nat → Loc → Prop} {E : Loc → Prop}
    (step : ∀ n l, Inv n l → Ahead F code (fun l' => (∃ n' < n, Inv n' l') ∨ E l') l) :
    ∀ n l, Inv n l → Ahead F code E l := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro l h
    refine (step n l h).bind fun l' h' => ?_
    rcases h' with ⟨n', hn', hinv⟩ | he
    · exact ih n' hn' l' hinv
    · exact Ahead.here he

/-- **An `Ahead`, then an execution.** From `l`, the function `f` (registered as `F`) runs along
jumps to a location with `E`; if the thread entered at every location with `E` (under frames `s`)
returns with an output with `Q`, so does the thread entered at `l`. -/
theorem Ahead.thread {img : Image Ram} {f : Sym} {F : Func Ram} (hF : img.func f = some F)
    {E : Loc → Prop} {l : Loc} (h : Ahead F img.code E l) {s : List (Frame Ram)} {t : Thread Ram}
    (ht : Thread.enter img f l.label l.arguments l.store s = some t)
    {Q : CFG.Output Value Ram Reg.count → Prop}
    (hE : ∀ l', E l' → ∀ t', Thread.enter img f l'.label l'.arguments l'.store s = some t' →
      ∃ o, Thread.Exec img t' o ∧ Q o) :
    ∃ o, Thread.Exec img t o ∧ Q o := by
  obtain ⟨l', hr, he⟩ := h
  obtain ⟨t', ht', hreach⟩ := hr.reaches hF ht
  obtain ⟨o, hex, hq⟩ := hE l' he t' ht'
  exact ⟨o, hreach.exec hex, hq⟩

variable {UOp : Nat → Type} {ULabel UValue UStore : Type} {usig : ULabel → Nat}
  {results : Nat} {P : Program UOp ULabel usig results} {D : Dialect UOp UValue UStore}
  {fn : LiftedFn Ram} {π : Placement} {Ctx : Type}

/-- **A UIR jump, simulated**: with the function's code placed in the image (`hp`), from a
location related to `u`, whose block jumps to `u'` and is simulated, the function runs along jumps
to a location related to `u'`. -/
theorem Layout.ahead_of_jump {L : Layout P D fn π Ctx} {img : Image Ram} {c : Ctx}
    {u u' : CFG.Location UValue UStore ULabel usig} {l : Loc} (hp : fn.code.Placed π img.code)
    (hb : L.BlockSimulation img u.label) (hj : P.runBlock D u = .jump u')
    (hr : L.Rel img.code c u l) : Ahead (fn.ir π) img.code (L.Rel img.code c u') l := by
  have hm : L.MatchedBy img c l (P.runBlock D u) := hb hp c u.arguments u.store l hr
  rw [hj] at hm
  exact hm

/-- **A UIR run along jumps, simulated**: with the function's code placed in the image (`hp`) and
every block simulated, from a location related to `u`, the function runs along jumps to a location
related to any `u'` the UIR reaches from `u` along jumps. -/
theorem Layout.ahead_of_reaches {L : Layout P D fn π Ctx} {img : Image Ram} {c : Ctx}
    (hp : fn.code.Placed π img.code) (hblocks : ∀ lab, L.BlockSimulation img lab)
    {u u' : CFG.Location UValue UStore ULabel usig}
    (h : P.Reaches D u u') {l : Loc} (hr : L.Rel img.code c u l) :
    Ahead (fn.ir π) img.code (L.Rel img.code c u') l := by
  induction h generalizing l with
  | refl => exact Ahead.here hr
  | jump hj _ ih => exact (Layout.ahead_of_jump hp (hblocks _) hj hr).bind fun _ hr' => ih hr'

/-- The refinement of a UIR execution up to the labels of `stop`: with the function's code placed
in the image (`hp`), every block not of `stop` is simulated (`hblocks`) and ends in a jump
(`hjumps`), so from a location related to `u` the function's thread reaches a location of `E`,
which `hend` gives at the related locations of the first `stop` label the execution reaches. -/
theorem Layout.exec_until (L : Layout P D fn π Ctx) (img : Image Ram)
    (stop : ULabel → Prop) (hp : fn.code.Placed π img.code)
    (hblocks : ∀ lab, ¬ stop lab → L.BlockSimulation img lab)
    (hjumps : ∀ u : CFG.Location UValue UStore ULabel usig,
      ¬ stop u.label → ∃ u', P.runBlock D u = .jump u')
    {u : CFG.Location UValue UStore ULabel usig} {o : Output UValue UStore results}
    (he : P.ActExec D u o) {c : Ctx} {E : Loc → Prop}
    (hend : ∀ u', stop u'.label → P.ActExec D u' o →
      ∀ l', L.Rel img.code c u' l' → E l')
    {l : Loc} (hr : L.Rel img.code c u l) : Ahead (fn.ir π) img.code E l := by
  classical
  induction he generalizing l with
  | @jump u u' o ht he ih =>
    by_cases hs : stop u.label
    · exact Ahead.here (hend u hs (.jump ht he) l hr)
    · have hm := hblocks u.label hs hp c u.arguments u.store l hr
      change L.MatchedBy img c l (P.runBlock D u) at hm
      rw [ht] at hm
      exact hm.bind (fun l' hr' => ih hend hr')
  | @ret u o ht =>
    by_cases hs : stop u.label
    · exact Ahead.here (hend u hs (.ret ht) l hr)
    · obtain ⟨u', hj⟩ := hjumps u hs
      rw [ht] at hj
      cases hj
  | @call u u₁ uf o₁ o ht he₁ ha he₂ ih₁ ih₂ =>
    by_cases hs : stop u.label
    · exact Ahead.here (hend u hs (.call ht he₁ ha he₂) l hr)
    · obtain ⟨u', hj⟩ := hjumps u hs
      rw [ht] at hj
      cases hj

/-- **The refinement up to a label that returns.** With the function's code placed in the image
(`hp`), every block of a label other than `s` is simulated and jumps; `s`'s block returns `out p`
from its parameters `p`. Then from a location related to `u`, whose UIR activation returns `o`, the
function runs along jumps to a location related to `s` at parameters `p` with `o = out p`: the
output of the activation is the one the stop label returns, decided once here rather than by the
UIR's determinism at each use. -/
theorem Layout.exec_until_ret (L : Layout P D fn π Ctx) (img : Image Ram) (s : ULabel)
    (out : L.Params s → Output UValue UStore results)
    (hret : ∀ p, P.runBlock D ⟨s, L.args s p, L.store s p⟩ = .returned (out p))
    (hp : fn.code.Placed π img.code) (hblocks : ∀ lab, lab ≠ s → L.BlockSimulation img lab)
    (hjumps : ∀ u : CFG.Location UValue UStore ULabel usig,
      u.label ≠ s → ∃ u', P.runBlock D u = .jump u')
    {u : CFG.Location UValue UStore ULabel usig} {o : Output UValue UStore results}
    (he : P.ActExec D u o) {c : Ctx} {l : Loc} (hr : L.Rel img.code c u l) :
    Ahead (fn.ir π) img.code
      (fun l' => ∃ p, o = out p ∧ L.Rel img.code c ⟨s, L.args s p, L.store s p⟩ l') l := by
  refine L.exec_until img (· = s) hp hblocks hjumps he ?_ hr
  rintro ⟨lab, a, st⟩ hs hact l' hrel
  dsimp only at hs
  subst hs
  obtain ⟨p, ha, hst, -⟩ := hrel.params
  dsimp only at ha hst
  rw [ha, hst] at hact hrel
  refine ⟨p, ?_, hrel⟩
  cases hact with
  | jump h _ => rw [hret p] at h; cases h
  | ret h =>
    rw [hret p] at h
    cases h
    rfl
  | call h _ _ _ => rw [hret p] at h; cases h

/-! ## Rebasing an activation -/

/-- Activation `fr` with memory `mem` at entry instead of its own (the memory at a piece's start):
every other value its. -/
def Activation.rebase (fr : Activation) (mem : Ram) : Activation := { fr with original := mem }

/-- A rebased activation's memory at entry. -/
@[simp] theorem Activation.rebase_original (fr : Activation) (mem : Ram) :
    (fr.rebase mem).original = mem := rfl

/-- A rebased activation's stack region is its own. -/
@[simp] theorem Activation.rebase_region (fr : Activation) (mem : Ram) :
    (fr.rebase mem).region = fr.region := rfl

/-- A block's frame atoms do not read the activation's memory at entry. -/
@[simp] theorem FrameInfo.frameAtoms_original (m : FrameInfo) (bf : BlockFrame) (fr : Activation)
    (mem : Ram) : m.frameAtoms bf (fr.rebase mem) = m.frameAtoms bf fr := rfl

/-- **Frame atoms do not read the activation's memory at entry** (`Activation.original`): those
of the rebased activation are the activation's. -/
@[simp] theorem FrameInfo.atomsAt_original (m : FrameInfo) (bf : Option BlockFrame)
    (fr : Activation) (mem : Ram) : m.atomsAt bf (fr.rebase mem) = m.atomsAt bf fr := by
  cases bf <;> rfl

/-- The entry atoms do not read the activation's memory at entry. -/
@[simp] theorem FrameInfo.entryAtoms_original (m : FrameInfo) (fr : Activation) (mem : Ram) :
    m.entryAtoms (fr.rebase mem) = m.entryAtoms fr := rfl

/-- The return atoms do not read the activation's memory at entry. -/
@[simp] theorem FrameInfo.doneAtoms_original (m : FrameInfo) (fr : Activation) (mem : Ram) :
    m.doneAtoms (fr.rebase mem) = m.doneAtoms fr := rfl

/-- **A relation in another context**: a location related to `u` in context `c` is related in
context `c'` whose atoms at `u`'s label are `c`'s and whose frame (memory at entry, regions) the
location's memory keeps. -/
theorem Layout.Rel.rebase {L : Layout P D fn π Ctx} {code : CodeMap} {c c' : Ctx}
    {u : CFG.Location UValue UStore ULabel usig} {l : Loc} (h : L.Rel code c u l)
    (hatoms : ∀ p, L.atoms u.label c' p = L.atoms u.label c p)
    (hframe : Refine.RamWriteFrame (L.original c') l.store (L.regions c')) : L.Rel code c' u l := by
  obtain ⟨hlabel, hblock, ⟨p, ha, hs, hat⟩, -⟩ := h
  exact ⟨hlabel, hblock, ⟨p, ha, hs, (hatoms p).symm ▸ hat⟩, hframe⟩

/-- **A layout with frames, rebased at the location's memory**: a location related in activation
`fr` is related in `fr.rebase l.store`, when the frame's atoms (`hframe`: `fun _ => rfl` for a
generated `frameAt`) and the core's at `u`'s label (`hcore`) do not read the memory at entry. -/
theorem Layout.Rel.rebaseFrame {frameAt : Nat → Activation → List Refine.Atom}
    {doneAt : Activation → List Refine.Atom} {core : LayoutCore P D fn π Ctx} {code : CodeMap}
    {fr : Activation} {c : Ctx} {u : CFG.Location UValue UStore ULabel usig} {l : Loc}
    (h : (Layout.withFrame frameAt doneAt core).Rel code (fr, c) u l)
    (hframe : ∀ b, frameAt b (fr.rebase l.store) = frameAt b fr)
    (hcore : ∀ p, core.atoms u.label c (fr.rebase l.store) p = core.atoms u.label c fr p) :
    (Layout.withFrame frameAt doneAt core).Rel code (fr.rebase l.store, c) u l := by
  refine h.rebase (fun p => ?_) (Refine.RamWriteFrame.refl _ _)
  show frameOf frameAt (core.start u.label) (fr.rebase l.store) ++
      core.atoms u.label c (fr.rebase l.store) p =
    frameOf frameAt (core.start u.label) fr ++ core.atoms u.label c fr p
  rw [hcore p]
  generalize core.start u.label = sb
  cases sb with
  | none => rfl
  | some b => rw [frameOf_some, frameOf_some, hframe b]

end X86Proofs.VM
