import X86Proofs.VM.Contract
import X86Proofs.Refine.ReadOnly
import X86Proofs.Lift.Lemma.Effect

/-!
# The image's read-only bytes, kept by the VM

What a load from the image's read-only bytes needs (`ReadOnlyIn`, the loads, a store's `StoreOk`)
is `Refine/ReadOnly.lean`. This module is the VM's part: every execution keeps the bytes, so a
contract proved with them at its entry has them at its return.

- `ReadOnlyIn.opsKeep`: every operation of the lifted IR on the image's code keeps them (`OpsKeep`):
  an `exec`'s guard has its writes miss the code (`WriteGuard Ram`). So a block's transfer
  (`Block.eval_store`), a block step (`Thread.blockStep_store`) and an execution
  (`Thread.Exec.store`, `Thread.Exec.readOnlyIn`) keep them. The generic part (`OpsKeep`,
  `TransferStore`, `OutcomeStore` and their lemmas) is over any store `σ` and any property of it
  that every operation keeps: a process's read-only mappings would instantiate it.
- `Satisfies.readOnly`: every contract holds with the bytes in the store at its entry and at its
  return (`FnSpec.readOnly`), so a caller keeps them across a call (`Satisfies.call` of
  `hg.readOnly`).

A contract whose proof needs the constants states the bytes in its `pre`, as a core does with
`ReadOnlyIn code mem ∧ …`, and the machine gives them (`⟨hready.readOnlyIn, hcore⟩`); a layout
states the `readOnly s` atom (`Refine/Atom.lean`), which `x86_refine` carries and reads. A process
image holds only code (`CodeInSpace` asks each byte executable): its read-only data are not in it
yet.
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

/-! ## Kept by every operation -/

section Generic

variable {σ : Type}

/-- The store a transfer carries has `I` (a stuck block carries none). -/
def TransferStore (I : σ → Prop) : CFG.Transfer Value σ Target Target.sig Reg.count → Prop
  | .jump l => I l.store
  | .call l _ => I l.store
  | .returned o => I o.store
  | .stuck => True

/-- The store a thread's step goes on with has `I`: the next thread's, the output's, the store at a
kernel entry (a stuck step has none). -/
def OutcomeStore (I : σ → Prop) : Thread.Outcome σ → Prop
  | .next t => I t.cursor.store
  | .done o => I o.store
  | .kernel _ m _ => I m
  | .stuck => True

variable {I : σ → Prop} {code : CodeMap}
variable {img : Image σ} {f : Sym} {b : Nat} {args : CFG.Values Value Reg.count} {m : σ}
  {stack : List (Frame σ)} {t : Thread σ}

/-- An entered block has the store it was entered with. -/
theorem Thread.enter_store (h : Thread.enter img f b args m stack = some t) :
    t.cursor.store = m := by
  obtain ⟨_, _, _, _, rfl⟩ := Thread.enter_eq_some h
  rfl

/-- An entered function has the store it was entered with. -/
theorem Thread.enterFn_store (h : Thread.enterFn img f args m stack = some t) :
    t.cursor.store = m := by
  obtain ⟨_, _, _, _, rfl⟩ := Thread.enterFn_eq_some h
  rfl

theorem OutcomeStore.enter (h : I m) :
    OutcomeStore I (.ofOption (Thread.enter img f b args m stack)) := by
  rcases he : Thread.enter img f b args m stack with _ | t
  · trivial
  · show I t.cursor.store
    rw [Thread.enter_store he]
    exact h

theorem OutcomeStore.enterFn (h : I m) :
    OutcomeStore I (.ofOption (Thread.enterFn img f args m stack)) := by
  rcases he : Thread.enterFn img f args m stack with _ | t
  · trivial
  · show I t.cursor.store
    rw [Thread.enterFn_store he]
    exact h

theorem OutcomeStore.enterAt {a : BitVec 64} (h : I m) :
    OutcomeStore I (.ofOption (Thread.enterAt img a args m stack)) := by
  unfold Thread.enterAt
  split
  · trivial
  · exact OutcomeStore.enterFn h

/-- A return keeps the store's `I`. -/
theorem Thread.ret_store {o : CFG.Output Value σ Reg.count} (h : I o.store) :
    ∀ stack : List (Frame σ), OutcomeStore I (Thread.ret img stack o)
  | [] => h
  | .call _ _ _ :: _ => by
    simp only [Thread.ret]
    split
    · exact OutcomeStore.enter h
    · trivial
  | .restorer :: _ => by
    simp only [Thread.ret]
    split
    · exact OutcomeStore.enterAt h
    · trivial
  | .signal _ :: _ => trivial

/-- Name resolution keeps the store's `I`. -/
theorem Thread.transfer_store {tr : CFG.Transfer Value σ Target Target.sig Reg.count}
    (h : TransferStore I tr) : OutcomeStore I (Thread.transfer img f b stack tr) := by
  unfold Thread.transfer
  split <;> first
    | exact OutcomeStore.enter h | exact OutcomeStore.enterFn h | exact OutcomeStore.enterAt h
    | exact Thread.ret_store h _ | trivial | exact h
    | (split <;> first | exact h | trivial)

variable [PhysicalMemory σ] [WriteGuard σ]

/-- Every operation of the lifted IR on the code map `code` that is not stuck keeps the property
`I` of the store. -/
def OpsKeep (I : σ → Prop) (code : CodeMap) : Prop :=
  ∀ {n : Nat} (op : OpOn σ n) (args : Values Value n) (mem mem' : σ) (v : Value),
    op.eval code args mem = some (v, mem') → I mem → I mem'

/-- A block run from a store with `I`, every operation keeping it, ends with a store with `I`. -/
theorem Block.eval_store (hop : OpsKeep I code) {n : Nat} :
    ∀ (body : Body σ n) (scope : Values Value n) (store : σ), I store →
      TransferStore I (body.eval (dialect code) scope store) := by
  intro body
  induction body with
  | letOp op operands next ih =>
    intro scope store h
    simp only [Block.eval]
    split
    · rename_i v store' he
      exact ih _ _ (hop op _ store store' v he h)
    · trivial
  | terminate t =>
    intro scope store h
    cases t <;> simp only [Block.eval, Terminator.eval] <;>
      first | exact h | split <;> first | exact h | trivial

/-- A block step from a store with `I`, every operation on the image's code keeping it, goes on
with a store with `I`. -/
theorem Thread.blockStep_store (hop : OpsKeep I img.code) (h : I t.cursor.store) :
    OutcomeStore I (t.blockStep img) := by
  unfold Thread.blockStep
  split
  · trivial
  · exact Thread.transfer_store (Block.eval_store hop _ _ _ h)

/-- An execution from a store with `I`, every operation on the image's code keeping it, returns a
store with `I`. -/
theorem Thread.Exec.store (hop : OpsKeep I img.code) {o : CFG.Output Value σ Reg.count}
    (he : Thread.Exec img t o) (h : I t.cursor.store) : I o.store := by
  induction he with
  | done hs =>
    have := Thread.blockStep_store hop h
    rw [hs] at this
    exact this
  | next hs _ ih =>
    have := Thread.blockStep_store hop h
    rw [hs] at this
    exact ih this

end Generic

/-! ## The image's read-only bytes -/

variable {code : CodeMap} {mem : Ram}

/-- **The lifted IR keeps the image's bytes.** An operation on the code `code` that is not stuck
keeps every byte of it in the store: an `exec`'s guard has its writes miss them
(`WriteGuard Ram`). -/
theorem _root_.X86Proofs.ReadOnlyIn.opsKeep : OpsKeep (ReadOnlyIn code) code := by
  intro n op args m m' v he h
  cases op with
  | const => simp only [OpOn.eval, Option.some.injEq, Prod.mk.injEq] at he; exact he.2 ▸ h
  | pure => simp only [OpOn.eval, Option.some.injEq, Prod.mk.injEq] at he; exact he.2 ▸ h
  | out => simp only [OpOn.eval, Option.some.injEq, Prod.mk.injEq] at he; exact he.2 ▸ h
  | exec p pre e reads =>
    simp only [OpOn.eval] at he
    split at he
    · rename_i hg
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      rw [← he.2]
      intro x hx
      rw [applyWrites_external_of_not_covers _ _ _ fun w hw hc =>
        hg.2.1 x hx w.component
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hw))) hc]
      simp only [Op.state, stateOf_external]
      exact h x hx
    · exact nomatch he
  | expect =>
    simp only [OpOn.eval] at he
    split at he
    · simp only [Option.some.injEq, Prod.mk.injEq] at he; exact he.2 ▸ h
    · exact nomatch he
  | cut => exact nomatch he

/-- An execution of a function of the image keeps the image's bytes in the store. -/
theorem Thread.Exec.readOnlyIn {img : Image Ram} {t : Thread Ram}
    {o : CFG.Output Value Ram Reg.count} (he : Thread.Exec img t o)
    (h : ReadOnlyIn img.code t.cursor.store) : ReadOnlyIn img.code o.store :=
  he.store ReadOnlyIn.opsKeep h

/-! ### Contracts -/

/-- Contract `S` with the image's bytes `code` in the store at its entry and at its return. -/
def FnSpec.readOnly (code : CodeMap) (S : FnSpec Ram) : FnSpec Ram where
  Ctx := S.Ctx
  pre c args m := ReadOnlyIn code m ∧ S.pre c args m
  post c o := ReadOnlyIn code o.store ∧ S.post c o

/-- **Every contract keeps the image's bytes.** A contract of a function of the image holds with
the image's bytes in the store at its entry and at its return: its execution keeps them. A caller
keeps them across a call through `hg.readOnly`. -/
theorem Satisfies.readOnly {img : Image Ram} {f : Sym} {S : FnSpec Ram} (h : Satisfies img f S) :
    Satisfies img f (S.readOnly img.code) := by
  rintro c args m ⟨hro, hpre⟩
  obtain ⟨t, o, hent, hexec, hpost⟩ := h c args m hpre
  exact ⟨t, o, hent, hexec, hexec.readOnlyIn ((Thread.enterFn_store hent).symm ▸ hro), hpost⟩

end X86Proofs.VM
