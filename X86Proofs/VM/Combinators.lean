import X86Proofs.VM.Frame
import X86Proofs.Refine.Lemma.Frames

/-!
# Contract combinators: one output, both contracts, a weaker core

A function's contracts (`Satisfies`, `VM/Contract.lean`) are proved one at a time, often by
different proofs (a value contract by refinement, a footprint by a frame analysis). This module
combines them:

- **One output.** `Thread.Exec.deterministic`: a thread returns at most one output, since its
  block step (`Thread.blockStep`) is a function. The UIR's is `Program.Exec.deterministic`
  (`CFG/Simulation.lean`).
- **Both contracts.** `FnSpec.and S T`: both preconditions, both postconditions, the context a
  pair. `Satisfies.and`: a function that satisfies both satisfies their conjunction, because its
  entry and its output are unique.
- **Frame contracts** (`FrameInfo.withFrame`, `VM/Frame.lean`). `FnCore.and A B`: both cores, the
  footprint `A`'s, with `B`'s write frame kept in the postcondition (so `B.and A` has `B`'s
  footprint: conjoining with a contract that states only a tighter footprint tightens it).
  `Satisfies.andFrame`: both frame contracts give the frame contract of the conjunction.
  `Satisfies.weakenCore`: a frame contract with a weaker core: from each entry of the new core,
  an entry of the old one whose footprint lies within the new one's and whose postcondition
  implies the new one's (`Satisfies.weaken`, the write frame by `RamWriteFrame.mono`).
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

section Generic

variable {σ : Type} [PhysicalMemory σ] [WriteGuard σ] {img : Image σ}

/-- **A thread returns at most one output**: its block steps are a function. -/
theorem Thread.Exec.deterministic {t : Thread σ} {o₁ o₂ : CFG.Output Value σ Reg.count}
    (h₁ : Thread.Exec img t o₁) (h₂ : Thread.Exec img t o₂) : o₁ = o₂ := by
  induction h₁ generalizing o₂ with
  | done h =>
    cases h₂ with
    | done h' =>
      rw [h] at h'
      cases h'
      rfl
    | next h' _ =>
      rw [h] at h'
      cases h'
  | next h _ ih =>
    cases h₂ with
    | done h' =>
      rw [h] at h'
      cases h'
    | next h' tail =>
      rw [h] at h'
      cases h'
      exact ih tail

/-- Both contracts: the context a pair of theirs, both preconditions, both postconditions. -/
def FnSpec.and (S T : FnSpec σ) : FnSpec σ where
  Ctx := S.Ctx × T.Ctx
  pre c args m := S.pre c.1 args m ∧ T.pre c.2 args m
  post c o := S.post c.1 o ∧ T.post c.2 o

/-- **Both contracts**: a function that satisfies two contracts satisfies their conjunction (one
entry, one output: `Thread.Exec.deterministic`). -/
theorem Satisfies.and {f : Sym} {S T : FnSpec σ} (hS : Satisfies img f S)
    (hT : Satisfies img f T) : Satisfies img f (S.and T) := by
  rintro ⟨c, d⟩ args m ⟨hs, ht⟩
  obtain ⟨t, o, hent, hexec, hpost⟩ := hS c args m hs
  obtain ⟨t', o', hent', hexec', hpost'⟩ := hT d args m ht
  rw [hent] at hent'
  cases hent'
  cases hexec.deterministic hexec'
  exact ⟨t, o, hent, hexec, hpost, hpost'⟩

end Generic

/-! ## Frame contracts -/

/-- Both cores: the context a pair of theirs, both preconditions, both postconditions; the
footprint `A`'s, and `B`'s write frame in the postcondition (`FrameInfo.Returned` keeps `A`'s).
`B.and A` has `B`'s footprint. -/
def FnCore.and (A B : FnCore) : FnCore where
  Ctx := A.Ctx × B.Ctx
  pre c fr args mem := A.pre c.1 fr args mem ∧ B.pre c.2 fr args mem
  post c fr o := A.post c.1 fr o ∧ B.post c.2 fr o ∧
    Refine.RamWriteFrame fr.original o.store (fr.region :: B.footprint c.2 fr)
  footprint c fr := A.footprint c.1 fr

variable {img : Image Ram} {f : Sym} {m : FrameInfo} {code : CodeMap}

/-- **Both frame contracts**: a function with the frame contracts of two cores has that of their
conjunction (`FnCore.and`). -/
theorem Satisfies.andFrame {A B : FnCore} (hA : Satisfies img f (m.withFrame code A))
    (hB : Satisfies img f (m.withFrame code B)) : Satisfies img f (m.withFrame code (A.and B)) := by
  refine (hA.and hB).mono (fun c => ((c.1, c.2.1), (c.1, c.2.2))) ?_ ?_
  · rintro ⟨fr, a, b⟩ args mem ⟨horig, hframe, ha, hb⟩
    exact ⟨⟨horig, hframe, ha⟩, ⟨horig, hframe, hb⟩⟩
  · rintro ⟨fr, a, b⟩ o ⟨hA, hB⟩
    exact ⟨hA.tag, hA.frame, hA.written, hA.core, hB.core, hB.written⟩

/-- **A weaker core.** A frame contract with core `core` gives the one with core `core'` when,
from each entry of `core'` (context `c'`, activation `fr`), some context `c` of `core` has its
precondition there, its footprint within `core'`'s, and its postcondition implying `core'`'s. -/
theorem Satisfies.weakenCore {core core' : FnCore} (h : Satisfies img f (m.withFrame code core))
    (hcore : ∀ fr c' args mem, core'.pre c' fr args mem → ∃ c, core.pre c fr args mem ∧
      Refine.RegionsWithin (core.footprint c fr) (core'.footprint c' fr) ∧
      ∀ o, core.post c fr o → core'.post c' fr o) :
    Satisfies img f (m.withFrame code core') := by
  refine h.weaken ?_
  rintro ⟨fr, c'⟩ args mem ⟨horig, hframe, hpre⟩
  obtain ⟨c, hc, hfoot, hpost⟩ := hcore fr c' args mem hpre
  exact ⟨(fr, c), ⟨horig, hframe, hc⟩, fun o ho =>
    ⟨ho.tag, ho.frame, ho.written.mono (hfoot.cons_cons fr.region), hpost o ho.core⟩⟩

end X86Proofs.VM
