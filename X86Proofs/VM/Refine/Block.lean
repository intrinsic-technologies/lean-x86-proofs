import X86Proofs.VM.Refine.Exec

/-!
# A lifted function's run from a block, with no layout

`x86_block` (`VM/Refine/Tactic.lean`) runs a lifted function from a block, as `x86_refine` does from
a layout's label, to the first call, return or block it is told to stop at. Its goals are an
`Ahead` (`VM/Refine/Layout.lean`), or a thread's from the block, which the lemmas here put in that
form:

- **Stopping at a transfer.** `Ahead.of_step_at`: one block towards a location with
  `P l' (F.run code l')`, `P` of a location and its block's transfer: a jump to a block of the
  function goes on, and any other transfer `tr` (a call, a return, a jump to another function,
  stuck) is `P l tr` at the block's location `l`. `CallTo` and `ReturnOf` are such a `P`, and so is
  a thread's `Thread.From`.
- **Stopping before it.** `Ahead.of_step_stop`: one block towards a location with `E`, and at a
  transfer that is not a jump to a block of the function, `E` at the block's own location.
- **The other transfers** `Onward` leaves to `fin`: `Onward.jump_other` (a jump to another function
  or through a pointer), `Onward.stuck`.
- **Threads.** `Thread.From img f s G l tr`: every thread of `f` entered at `l` under the frames
  `s`, whose block goes to `tr` (`Cursor.finish`, as `Satisfies.call` and `Satisfies.callFramed`
  take it), has `G`. `Thread.of_ahead`: `G` of the thread entered at `⟨b, args, m⟩` from a run along
  jumps to a location where `Thread.From` holds of its block's transfer, for a `G` that holds of a
  thread whenever it holds of one the thread reaches (`Thread.ReachClosed`: an execution
  `Thread.Exec t o`, an execution with `Q` of its output, a thread reached with `Q`, a thread
  reached).
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

section Run

variable {F : Func Ram} {code : CodeMap}

/-- **One block, stopping at its transfer**: towards a location `l'` with `P l' (F.run code l')`,
a jump to a block of the function goes on (`Onward`), any other transfer `tr` of the block is
`P l tr` (`hE`: `E` is that predicate, by `rfl`). -/
theorem Ahead.of_step_at {E : Loc → Prop}
    {P : Loc → CFG.Transfer Value Ram Target Target.sig Reg.count → Prop}
    (hE : E = fun l' => P l' (F.run code l')) {l : Loc}
    (h : Onward F code E (P l) (F.run code l)) : Ahead F code E l := by
  subst hE
  generalize ht : F.run code l = t at h
  match t, h with
  | .jump ⟨.local b, args, m⟩, ⟨hb, l'', hr, he⟩ => exact ⟨l'', .jump ht hb hr, he⟩
  | .jump ⟨.fn _, _, _⟩, h => exact ⟨l, .refl l, by show P l (F.run code l); rw [ht]; exact h⟩
  | .jump ⟨.dyn, _, _⟩, h => exact ⟨l, .refl l, by show P l (F.run code l); rw [ht]; exact h⟩
  | .jump ⟨.sys, _, _⟩, h => exact ⟨l, .refl l, by show P l (F.run code l); rw [ht]; exact h⟩
  | .jump ⟨.trap, _, _⟩, h => exact ⟨l, .refl l, by show P l (F.run code l); rw [ht]; exact h⟩
  | .jump ⟨.sigreturn, _, _⟩, h => exact ⟨l, .refl l, by show P l (F.run code l); rw [ht]; exact h⟩
  | .call _ _, h => exact ⟨l, .refl l, by show P l (F.run code l); rw [ht]; exact h⟩
  | .returned _, h => exact ⟨l, .refl l, by show P l (F.run code l); rw [ht]; exact h⟩
  | .stuck, h => exact ⟨l, .refl l, by show P l (F.run code l); rw [ht]; exact h⟩

/-- **One block, stopping before a transfer that leaves the function's blocks**: towards a location
with `E`, a jump to a block of the function goes on, and at any other transfer `E` holds at the
block's own location `l`. -/
theorem Ahead.of_step_stop {E : Loc → Prop} {l : Loc}
    (h : Onward F code E (fun _ => E l) (F.run code l)) : Ahead F code E l := by
  generalize ht : F.run code l = t at h
  match t, h with
  | .jump ⟨.local b, args, m⟩, ⟨hb, l'', hr, he⟩ => exact ⟨l'', .jump ht hb hr, he⟩
  | .jump ⟨.fn _, _, _⟩, h => exact Ahead.here h
  | .jump ⟨.dyn, _, _⟩, h => exact Ahead.here h
  | .jump ⟨.sys, _, _⟩, h => exact Ahead.here h
  | .jump ⟨.trap, _, _⟩, h => exact Ahead.here h
  | .jump ⟨.sigreturn, _, _⟩, h => exact Ahead.here h
  | .call _ _, h => exact Ahead.here h
  | .returned _, h => exact Ahead.here h
  | .stuck, h => exact Ahead.here h

variable {E : Loc → Prop} {fin : CFG.Transfer Value Ram Target Target.sig Reg.count → Prop}

/-- A jump that is not to a block of the function (to another function by name, through a pointer,
to the kernel): `fin` of it. -/
theorem Onward.jump_other {loc : CFG.Location Value Ram Target Target.sig}
    (hl : ∀ b, loc.label ≠ Target.local b) (h : fin (.jump loc)) :
    Onward F code E fin (.jump loc) := by
  obtain ⟨f, args, m⟩ := loc
  cases f with
  | «local» b => exact absurd rfl (hl b)
  | fn _ => exact h
  | dyn => exact h
  | sys => exact h
  | trap => exact h
  | sigreturn => exact h

/-- A stuck block: `fin` of it. -/
theorem Onward.stuck (h : fin .stuck) : Onward F code E fin .stuck := h

end Run

/-! ## Threads -/

/-- Every thread of function `f` entered at location `l` under the frames `s`, whose block goes to
the transfer `tr`, has `G`. -/
def Thread.From (img : Image Ram) (f : Sym) (s : List (Frame Ram)) (G : Thread Ram → Prop)
    (l : Loc) (tr : CFG.Transfer Value Ram Target Target.sig Reg.count) : Prop :=
  ∀ t, Thread.enter img f l.label l.arguments l.store s = some t →
    t.cursor.finish (dialect img.code) = tr → G t

/-- `G` holds of a thread whenever it holds of a thread it reaches. -/
def Thread.ReachClosed (img : Image Ram) (G : Thread Ram → Prop) : Prop :=
  ∀ t u, Thread.Reaches img t u → G u → G t

/-- An execution to `o`. -/
theorem Thread.ReachClosed.exec (img : Image Ram) (o : CFG.Output Value Ram Reg.count) :
    Thread.ReachClosed img (fun t => Thread.Exec img t o) :=
  fun _ _ hr he => hr.exec he

/-- An execution whose output has `Q`. -/
theorem Thread.ReachClosed.exists_exec (img : Image Ram)
    (Q : CFG.Output Value Ram Reg.count → Prop) :
    Thread.ReachClosed img (fun t => ∃ o, Thread.Exec img t o ∧ Q o) :=
  fun _ _ hr ⟨o, he, hq⟩ => ⟨o, hr.exec he, hq⟩

/-- A thread reached with `Q`. -/
theorem Thread.ReachClosed.exists_reaches (img : Image Ram) (Q : Thread Ram → Prop) :
    Thread.ReachClosed img (fun t => ∃ u, Thread.Reaches img t u ∧ Q u) :=
  fun _ _ hr ⟨v, hv, hq⟩ => ⟨v, Semantics.Reaches.trans hr hv, hq⟩

/-- A thread reached. -/
theorem Thread.ReachClosed.reaches (img : Image Ram) (v : Thread Ram) :
    Thread.ReachClosed img (fun t => Thread.Reaches img t v) :=
  fun _ _ hr hv => Semantics.Reaches.trans hr hv

/-- A thread entered at a block of a registered function goes where the block's body goes. -/
theorem Thread.finish_of_enter {img : Image Ram} {f : Sym} {F : Func Ram}
    (hF : img.func f = some F) {b : Nat} {args : CFG.Values Value Reg.count} {m : Ram}
    {s : List (Frame Ram)} {t : Thread Ram} (ht : Thread.enter img f b args m s = some t) :
    t.cursor.finish (dialect img.code) = F.run img.code ⟨b, args, m⟩ := by
  obtain ⟨F', body, hF', hb, rfl⟩ := Thread.enter_eq_some ht
  rw [hF] at hF'
  cases hF'
  exact (Func.run_of_blocks hb args m).symm

/-- **A thread from a run of its function**: `G` of the thread of `f` entered at `⟨b, args, m⟩`,
from a run along jumps of `f` (registered as `F`) to a location where every thread entered there
and going to its block's transfer has `G`, for a `G` that holds of a thread whenever it holds of
one the thread reaches (`hG`). -/
theorem Thread.of_ahead {img : Image Ram} {f : Sym} {F : Func Ram} (hF : img.func f = some F)
    {G : Thread Ram → Prop} (hG : Thread.ReachClosed img G) {b : Nat}
    {args : CFG.Values Value Reg.count} {m : Ram} {s : List (Frame Ram)} {t : Thread Ram}
    (ht : Thread.enter img f b args m s = some t)
    (h : Ahead F img.code (fun l' => Thread.From img f s G l' (F.run img.code l')) ⟨b, args, m⟩) :
    G t := by
  obtain ⟨l', hr, he⟩ := h
  obtain ⟨t', ht', hreach⟩ := hr.reaches hF ht
  exact hG _ _ hreach (he t' ht' (Thread.finish_of_enter hF ht'))

end X86Proofs.VM
