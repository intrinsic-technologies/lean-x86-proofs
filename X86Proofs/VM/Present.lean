import X86Proofs.VM.Exec
import X86Proofs.VM.ReadOnlyData
import X86Proofs.Lift.Lemma.Effect
import X86Proofs.Lift.Lemma.Reg

/-!
# Presence: a run removes no byte

On the bare machine's memory (`Ram`, a map from addresses to bytes) an operation of the lifted IR
writes bytes and never removes one: `exec`'s store is the instruction's writes applied to the store
(`applyWrites_external_isSome`), every other operation leaves the store as it is. So a block, and a
whole run of threads through jumps, calls and returns, keeps every byte present
:

- `KeepsPresent mem mem'`: every byte present in `mem` is present in `mem'`.
- `OpOn.eval_keepsPresent`, `Block.eval_keepsPresent` (`TransferKeepsPresent`: the store a transfer
  carries keeps the block's bytes), `Thread.blockStep_keepsPresent`.
- `Thread.Exec.keeps_present`: an execution's output store has every byte its thread's store had.
  A contract's postcondition need not state presence: it follows from the run.
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

/-- Every byte present in `mem` is present in `mem'`. -/
def KeepsPresent (mem mem' : Ram) : Prop :=
  ∀ x : BitVec 64, (mem[x]?).isSome → (mem'[x]?).isSome

/-- A memory keeps its own bytes. -/
theorem KeepsPresent.refl (mem : Ram) : KeepsPresent mem mem := fun _ h => h

/-- Keeping bytes twice keeps them. -/
theorem KeepsPresent.trans {m₁ m₂ m₃ : Ram} (h₁ : KeepsPresent m₁ m₂) (h₂ : KeepsPresent m₂ m₃) :
    KeepsPresent m₁ m₃ := fun x h => h₂ x (h₁ x h)

/-- An operation of the lifted IR keeps every byte of the store present. -/
theorem OpOn.eval_keepsPresent {code : CodeMap} {n : Nat} {op : OpOn Ram n}
    {args : CFG.Values Value n} {mem mem' : Ram} {v : Value}
    (h : op.eval code args mem = some (v, mem')) : KeepsPresent mem mem' := by
  cases op with
  | const => cases h; exact .refl _
  | pure => cases h; exact .refl _
  | out => cases h; exact .refl _
  | exec p pre e reads =>
    simp only [OpOn.eval] at h
    split at h
    · cases h
      intro x hx
      apply applyWrites_external_isSome
      simpa only [Op.state, stateOf_external] using hx
    · cases h
  | expect =>
    simp only [OpOn.eval] at h
    split at h
    · cases h; exact .refl _
    · cases h
  | cut => cases h

/-- The store a transfer carries (a jump's or a call's location's, a return's output's) keeps the
bytes of `mem`. -/
def TransferKeepsPresent (mem : Ram) : CFG.Transfer Value Ram Target Target.sig Reg.count → Prop
  | .jump loc => KeepsPresent mem loc.store
  | .call loc _ => KeepsPresent mem loc.store
  | .returned o => KeepsPresent mem o.store
  | .stuck => True

/-- A transfer that keeps the bytes of `m₂`, after a memory `m₂` that keeps those of `m₁`, keeps
those of `m₁`. -/
theorem TransferKeepsPresent.of_keeps {m₁ m₂ : Ram} (h₁ : KeepsPresent m₁ m₂)
    {tr : CFG.Transfer Value Ram Target Target.sig Reg.count} (h₂ : TransferKeepsPresent m₂ tr) :
    TransferKeepsPresent m₁ tr := by
  cases tr with
  | jump => exact h₁.trans h₂
  | call => exact h₁.trans h₂
  | returned => exact h₁.trans h₂
  | stuck => trivial

/-- A block keeps every byte of its store present in the store of its transfer. -/
theorem Block.eval_keepsPresent (code : CodeMap) :
    ∀ {n : Nat} (b : Body Ram n) (scope : CFG.Values Value n) (mem : Ram),
      TransferKeepsPresent mem (b.eval (dialect code) scope mem)
  | _, .letOp op operands next, scope, mem => by
    simp only [Block.eval]
    split
    · rename_i v mem' h
      exact TransferKeepsPresent.of_keeps (OpOn.eval_keepsPresent h)
        (Block.eval_keepsPresent code next _ mem')
    · trivial
  | _, .terminate t, scope, mem => by
    cases t <;> simp only [Block.eval, Terminator.eval] <;>
      first | exact .refl _ | split <;> first | exact .refl _ | trivial

/-- Entering the function at an address: the thread's store is the one entered with. -/
theorem Thread.enterAt_store {img : Image Ram} {a : BitVec 64} {args : CFG.Values Value Reg.count}
    {m : Ram} {stack : List (Frame Ram)} {u : Thread Ram}
    (h : Thread.enterAt img a args m stack = some u) : u.cursor.store = m := by
  unfold Thread.enterAt at h
  split at h
  · exact nomatch h
  · exact Thread.enterFn_store h

/-- A transfer that goes on to a thread: the thread's store is the transfer's. -/
theorem Thread.transfer_keepsPresent {img : Image Ram} {f : Sym} {b : Nat}
    {stack : List (Frame Ram)} {mem : Ram}
    {tr : CFG.Transfer Value Ram Target Target.sig Reg.count} (htr : TransferKeepsPresent mem tr)
    {u : Thread Ram} (h : Thread.transfer img f b stack tr = .next u) :
    KeepsPresent mem u.cursor.store := by
  have key : ∀ {o : Option (Thread Ram)} {m : Ram}, KeepsPresent mem m →
      (∀ t, o = some t → t.cursor.store = m) → Thread.Outcome.ofOption o = .next u →
        KeepsPresent mem u.cursor.store := by
    intro o m hm hst hu
    rw [Thread.Outcome.ofOption_eq_next] at hu
    rw [hst u hu]
    exact hm
  match tr, htr, h with
  | .jump ⟨.local b', args, m⟩, htr, h => exact key htr (fun _ => Thread.enter_store) h
  | .jump ⟨.fn g, args, m⟩, htr, h => exact key htr (fun _ => Thread.enterFn_store) h
  | .jump ⟨.dyn, args, m⟩, htr, h => exact key htr (fun _ => Thread.enterAt_store) h
  | .jump ⟨.sys, args, m⟩, _, h => exact nomatch h
  | .jump ⟨.trap, args, m⟩, _, h => exact nomatch h
  | .jump ⟨.sigreturn, args, m⟩, _, h =>
    have h' := (Thread.transfer_jump_sigreturn img f b stack args m).symm.trans h
    split at h' <;> exact nomatch h'
  | .call ⟨label, args, m⟩ ⟨target, kept, arity, guard⟩, htr, h =>
    cases target with
    | «local» k =>
      cases label with
      | «local» b' => exact key htr (fun _ => Thread.enter_store) h
      | fn g => exact key htr (fun _ => Thread.enterFn_store) h
      | dyn => exact key htr (fun _ => Thread.enterAt_store) h
      | sys => exact nomatch h
      | trap => exact nomatch h
      | sigreturn => exact nomatch h
    | _ => cases label <;> exact nomatch h
  | .returned o, htr, h =>
    simp only [Thread.transfer_returned] at h
    match stack, h with
    | [], h => exact nomatch h
    | .call g k guard :: rest, h =>
      simp only [Thread.ret_call] at h
      split at h
      · exact key htr (fun _ => Thread.enter_store) h
      · exact nomatch h
    | .restorer :: rest, h =>
      simp only [Thread.ret_restorer] at h
      split at h
      · exact key htr (fun _ => Thread.enterAt_store) h
      · exact nomatch h
    | .signal _ :: rest, h => exact nomatch h
  | .stuck, _, h => exact nomatch h

/-- A block step keeps every byte of the thread's store present: in the next thread's store, or
the output's. -/
theorem Thread.blockStep_keepsPresent {img : Image Ram} {t : Thread Ram} :
    (∀ u, t.blockStep img = .next u → KeepsPresent t.cursor.store u.cursor.store) ∧
      ∀ o, t.blockStep img = .done o → KeepsPresent t.cursor.store o.store := by
  have htr := Block.eval_keepsPresent img.code t.cursor.body t.cursor.scope t.cursor.store
  refine ⟨fun u h => ?_, fun o h => ?_⟩
  · obtain ⟨F, hF⟩ := Thread.blockStep_func h (by simp)
    rw [Thread.blockStep_of_func hF] at h
    exact Thread.transfer_keepsPresent htr h
  · obtain ⟨F, hF⟩ := Thread.blockStep_func h (by simp)
    rw [Thread.blockStep_of_func hF] at h
    obtain ⟨-, htr'⟩ := Thread.transfer_eq_done h
    have : TransferKeepsPresent t.cursor.store (.returned o) := htr' ▸ htr
    exact this

/-- **A run removes no byte.** An execution's output store has every byte present that its
thread's store had. -/
theorem Thread.Exec.keeps_present {img : Image Ram} {t : Thread Ram}
    {o : CFG.Output Value Ram Reg.count} (h : Thread.Exec img t o) :
    KeepsPresent t.cursor.store o.store := by
  induction h with
  | done hs => exact Thread.blockStep_keepsPresent.2 _ hs
  | next hs _ ih => exact (Thread.blockStep_keepsPresent.1 _ hs).trans ih

end X86Proofs.VM
