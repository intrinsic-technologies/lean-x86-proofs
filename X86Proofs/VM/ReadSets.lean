import X86Proofs.VM.Contract
import X86Proofs.Refine.Field

/-!
# Read sets: what a function reads, and its relational contract

A contract (`Satisfies`) says what a function returns from each entry its `pre` allows. It does
not say which bytes of memory the result depends on, so a summary of a callee proved at one memory
(what it returned, what it wrote) says nothing at another, after the caller's own writes, though
the callee never reads them. This module
states that dependence:

- `FnReads`: a function's read set and its footprint, as functions of its entry registers.
- `Satisfies₂ img f R` (the relational contract): two runs of `f` entered with the same registers
  from memories that agree on `R.reads` (`Refine.AgreeOn`) return outputs that agree on
  `R.footprint` (`AgreeOut`): the same values, the same tag, the same bytes on the footprint.
  Outside the footprint each run leaves its own memory as it was (its unary contract's frame), so
  the two stores differ exactly where the two entries' memories did. It is a fact about the code
  (both runs are assumed to return; a run's existence is the unary contract's), proved from the
  step equations: a load inside the read set reads the same in both
  (`Refine.memLoad_of_agreeOn`), and a store keeps the agreement (`Refine.AgreeOn.memStore`).
- **From the step equations.** `Thread.Exec.eval_of_enter`: a run of a function of one block,
  which does not go on to another thread, returns its block's output; `Thread.transfer_of_ite`
  peels a step equation's guards.
- **A summary reused.** `ReturnsWith img g args m Q`, a summary of `g` at one entry: entered with
  `args` at memory `m`, it returns an output with `Q` (what `Satisfies` gives at each entry,
  `Satisfies.returnsWith`).
  `Satisfies₂.reuse`: at a memory that agrees on the read set, each return agrees with one that
  has `Q`; `Satisfies₂.reuse_stable` with `Q` reading only the values, the tag and the footprint
  (`OutStable`). `Satisfies₂.reuse_frame`: **at a call**, the caller's writes since `m` (a write
  frame whose regions the read set lies outside, `Refine.ReadsOutside`) keep the summary: the
  callee's read set is what the caller must keep.

**Why a structure apart from `FnCore`.** `FnCore` (`VM/Frame.lean`) is imported by nearly the whole
library and built by fifteen contracts and combinators (`FnCore.and`, `FnCore.withAbiShape`); a
field there needs a default, which would claim for each of them a read set nothing checks. A read
set is also not a frame contract's datum: `Satisfies₂` is stated of the code, from any two entries
with the same registers, while a core's fields take an activation, which holds the entry memory
that the two runs differ in.
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift
open X86Proofs.Refine (AgreeOn RamWriteFrame ReadsOutside)

/-- What a function reads of memory (`reads`) and where it writes (`footprint`), as functions of
its entry registers: the datum of its relational contract (`Satisfies₂`). -/
structure FnReads where
  /-- The regions whose bytes the function's result depends on. -/
  reads : CFG.Values Value Reg.count → List Prelude.MemoryRegion
  /-- The regions it writes, besides its stack. -/
  footprint : CFG.Values Value Reg.count → List Prelude.MemoryRegion

/-- Outputs `o` and `o'` of two runs agree on `foot`: the same values, the same tag, the same bytes
on `foot`. -/
structure AgreeOut (foot : List Prelude.MemoryRegion) (o o' : CFG.Output Value Ram Reg.count) :
    Prop where
  values : o.values = o'.values
  tag : o.tag = o'.tag
  store : AgreeOn foot o.store o'.store

/-- Agreement of outputs is symmetric. -/
theorem AgreeOut.symm {foot : List Prelude.MemoryRegion} {o o' : CFG.Output Value Ram Reg.count}
    (h : AgreeOut foot o o') : AgreeOut foot o' o :=
  ⟨h.values.symm, h.tag.symm, h.store.symm⟩

/-- Agreement of outputs is transitive. -/
theorem AgreeOut.trans {foot : List Prelude.MemoryRegion}
    {o o' o'' : CFG.Output Value Ram Reg.count} (h : AgreeOut foot o o')
    (h' : AgreeOut foot o' o'') :
    AgreeOut foot o o'' :=
  ⟨h.values.trans h'.values, h.tag.trans h'.tag, h.store.trans h'.store⟩

/-- **`f` reads only `R.reads`** (the relational contract): two runs of `f` entered with the same
registers and no frame, from memories that agree on `R.reads`, that both return, return outputs
that agree on `R.footprint`. -/
def Satisfies₂ (img : Image Ram) (f : Sym) (R : FnReads) : Prop :=
  ∀ args m m' t t' o o', AgreeOn (R.reads args) m m' →
    Thread.enterFn img f args m [] = some t → Thread.Exec img t o →
    Thread.enterFn img f args m' [] = some t' → Thread.Exec img t' o' →
    AgreeOut (R.footprint args) o o'

/-- A summary of `g` at one entry: entered with `args` at memory `m` with no frame, it returns an
output with `Q`. -/
def ReturnsWith (img : Image Ram) (g : Sym) (args : CFG.Values Value Reg.count) (m : Ram)
    (Q : CFG.Output Value Ram Reg.count → Prop) : Prop :=
  ∃ t o, Thread.enterFn img g args m [] = some t ∧ Thread.Exec img t o ∧ Q o

/-- A property of outputs that reads only their values, their tag and their bytes on `foot`. -/
def OutStable (foot : List Prelude.MemoryRegion) (Q : CFG.Output Value Ram Reg.count → Prop) :
    Prop :=
  ∀ o o', AgreeOut foot o o' → Q o → Q o'

variable {img : Image Ram} {g : Sym} {R : FnReads} {args : CFG.Values Value Reg.count}
  {m m' : Ram} {Q : CFG.Output Value Ram Reg.count → Prop}

/-! ## From the step equations -/

/-- A guard on a block's transfer: where the transfer of `if c then x else .stuck` does anything,
`c` holds and it is `x`'s. Applied to a step equation, it peels the guards one at a time (a `let`
of a store is unfolded by the unification). -/
theorem Thread.transfer_of_ite {f : Sym} {b : Nat} {s : List (Frame Ram)} {c : Prop}
    [Decidable c]
    {x : CFG.Transfer Value Ram Target Target.sig Reg.count} {out : Thread.Outcome Ram}
    (h : Thread.transfer img f b s (if c then x else .stuck) = out) (hne : out ≠ .stuck) :
    Thread.transfer img f b s x = out := by
  split at h
  · exact h
  · rw [Thread.transfer_stuck] at h
    exact absurd h.symm hne

/-- **A run of one block**: a thread at a block's entry with no frame, whose transfer does not go
on to another thread, executes to `o` only where its block returns `o`. -/
theorem Thread.Exec.eval_of_enter {f : Sym} {F : Func Ram} (hF : img.func f = some F) {b : Nat}
    {body : Body Ram} {o : CFG.Output Value Ram Reg.count}
    (he : Thread.Exec img ⟨f, b, 0, ⟨args, body, m⟩, []⟩ o)
    (hnext : ∀ u, Thread.transfer img f b [] (body.eval (dialect img.code) args m) ≠ .next u) :
    body.eval (dialect img.code) args m = .returned o := by
  cases he with
  | done h =>
    rw [Thread.blockStep_enter hF] at h
    exact (Thread.transfer_eq_done h).2
  | next h _ =>
    rw [Thread.blockStep_enter hF] at h
    exact absurd h (hnext _)

/-- A contract gives a summary at each entry its `pre` allows: its `post`. -/
theorem Satisfies.returnsWith {S : FnSpec Ram} (h : Satisfies img g S) {c : S.Ctx}
    (hpre : S.pre c args m) : ReturnsWith img g args m (S.post c) :=
  h c args m hpre

/-- A summary with a weaker property. -/
theorem ReturnsWith.mono {Q' : CFG.Output Value Ram Reg.count → Prop}
    (h : ReturnsWith img g args m Q) (hQ : ∀ o, Q o → Q' o) : ReturnsWith img g args m Q' :=
  let ⟨t, o, ht, he, hq⟩ := h
  ⟨t, o, ht, he, hQ o hq⟩

/-- **A summary reused at a memory that agrees on the read set**: each return of `g` from `m'`
agrees on the footprint with an output that has `Q`. -/
theorem Satisfies₂.reuse (h₂ : Satisfies₂ img g R) (hs : ReturnsWith img g args m Q)
    (hag : AgreeOn (R.reads args) m m') {t' : Thread Ram} {o' : CFG.Output Value Ram Reg.count}
    (ht' : Thread.enterFn img g args m' [] = some t') (he' : Thread.Exec img t' o') :
    ∃ o, Q o ∧ AgreeOut (R.footprint args) o o' :=
  let ⟨t, o, ht, he, hq⟩ := hs
  ⟨o, hq, h₂ args m m' t t' o o' hag ht he ht' he'⟩

/-- **A stable summary reused**: `Q` reading only what the relational contract relates
(`OutStable`), each return of `g` from a memory that agrees on its read set has `Q`. -/
theorem Satisfies₂.reuse_stable (h₂ : Satisfies₂ img g R) (hs : ReturnsWith img g args m Q)
    (hQ : OutStable (R.footprint args) Q) (hag : AgreeOn (R.reads args) m m')
    {t' : Thread Ram} {o' : CFG.Output Value Ram Reg.count}
    (ht' : Thread.enterFn img g args m' [] = some t') (he' : Thread.Exec img t' o') : Q o' :=
  let ⟨o, hq, ha⟩ := h₂.reuse hs hag ht' he'
  hQ o o' ha hq

/-- **At a call: a callee summary reused across the caller's writes.** `g`'s summary `Q` at memory
`m` (stable, `OutStable`); the caller then writes only `regions` (a write frame from `m` to `m'`),
which `g`'s read set lies outside (`ReadsOutside`); `g` returns from `m'` (`hrun`, its contract
there): the summary holds at `m'`. -/
theorem Satisfies₂.reuse_frame (h₂ : Satisfies₂ img g R) (hs : ReturnsWith img g args m Q)
    (hQ : OutStable (R.footprint args) Q) {regions : List Prelude.MemoryRegion}
    (hf : RamWriteFrame m m' regions) (hout : ReadsOutside regions (R.reads args))
    (hrun : ReturnsWith img g args m' fun _ => True) : ReturnsWith img g args m' Q :=
  let ⟨t', o', ht', he', _⟩ := hrun
  ⟨t', o', ht', he', h₂.reuse_stable hs hQ (Refine.AgreeOn.of_frame hf hout) ht' he'⟩

/-- **At a call, with the callee's contract**: as `reuse_frame`, the run at `m'` from `g`'s
contract `S` (its `pre` there), which then holds with the summary. -/
theorem Satisfies₂.reuse_contract (h₂ : Satisfies₂ img g R) {S : FnSpec Ram}
    (hg : Satisfies img g S) {c : S.Ctx} (hpre : S.pre c args m')
    (hs : ReturnsWith img g args m Q)
    (hQ : OutStable (R.footprint args) Q) {regions : List Prelude.MemoryRegion}
    (hf : RamWriteFrame m m' regions) (hout : ReadsOutside regions (R.reads args)) :
    ReturnsWith img g args m' fun o => S.post c o ∧ Q o :=
  let ⟨t', o', ht', he', hp⟩ := hg.returnsWith hpre
  ⟨t', o', ht', he', hp, h₂.reuse_stable hs hQ (Refine.AgreeOn.of_frame hf hout) ht' he'⟩

end X86Proofs.VM
