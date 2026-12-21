import X86Proofs.VM.Refine.Frame
import X86Proofs.Refine.Lemma.Frames
import X86Proofs.VM.GprWidths

/-!
# A callee's contract in atoms: the bridge from a frame contract to a caller's layout

A caller's layout says where its values are in atoms (`Refine/Atom.lean`): registers, words and
lists of words at addresses, regions, fields, facts. A callee's contract with its frame
(`FrameInfo.withFrame m code core`, `VM/Frame.lean`) says what the callee needs and does in terms
of its own (`core.pre`, `core.post`: `MemcpyOk`, `memCopy` of the memory at entry, …). Between the
two, an **atom core** (`AtomCore`) states the callee's contract in atoms over its activation `fr`
and a context of its own: the atoms it needs at its entry (`pre`), the atoms that hold at its
return (`post`: the buffers it wrote, with their new contents, and its value), and the regions it
writes (`footprint`). `AtomCore.toCore A code` is the `FnCore` whose `pre` and `post` are those
atoms.

It is caller-independent: it names no UIR, no object and no numbering of objects, only
addresses, registers and values. So it is proved **once per callee** and used by **every caller**:
at a caller's call (`Layout.calls_framed`, `x86_refine`'s `closeFramedCall`), the callee's
activation and the atom core's context are solved from the caller's atoms at the call (a register
by the register, a word or a field by the caller's), its `pre` is closed by the caller's atoms,
and after the return its `post` atoms are the caller's at its continuation, with every atom apart
from the activation's stack and the footprint kept through the write frame (`Field.produce`,
`RamWriteFrame.memLoad_eq`). A UIR caller calls the callee by its specification (`Uir.Spec`,
`Op.spec`): the UIR evaluator computes the specification's result on the caller's memory, and the
post atoms are that result's atoms.

* `Satisfies.toAtomCore`: from any frame contract, the bridge's obligation is the callee's own
  arithmetic, proved once: from the frame's entry atoms and the atom core's `pre` at the memory at
  entry, some context of the core whose `pre` holds, whose footprint is within the atom core's, and
  whose `post`, with the return's write frame, gives the `post` atoms.
  `Satisfies.toAtomCore_withAbiShape`: the same for a contract with the ABI's shape (the registry's
  `memcpy_satisfies_framed`), the atom core keeping the shape.
* `LayoutCore.satisfies_atoms`: the same from a callee proved with its own layout over its own UIR
  (`Layout.withFrame_contract`, the core `LayoutCore.fnCore`): a run of its UIR from parameters
  the atom core's context gives, its entry atoms from the `pre` atoms, and from every result's done
  atoms the `post` atoms. The callee's UIR, its labels and its numbering of objects stay its own.
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

/-- **A callee's core in atoms**: over its activation and a context of its own, the atoms it needs
at its entry besides its frame's, the atoms that hold at its return besides its frame's, and where
it writes besides its stack. -/
structure AtomCore where
  /-- The values the atoms name besides the activation's: a buffer's contents, a length. -/
  Ctx : Type
  /-- What the entry holds besides the frame. -/
  pre : Ctx → Activation → List Refine.Atom
  /-- What the return holds besides the frame. -/
  post : Ctx → Activation → List Refine.Atom
  /-- Where an activation writes besides its stack region. -/
  footprint : Ctx → Activation → List Prelude.MemoryRegion

/-- The core (`FnCore`) of an atom core, on the image's code `code`: its `pre` and `post` the atoms
at the entry's registers and memory and at the return's. -/
def AtomCore.toCore (A : AtomCore) (code : CodeMap) : FnCore where
  Ctx := A.Ctx
  pre c fr args mem := Refine.Atom.All code args mem (A.pre c fr)
  post c fr o := Refine.Atom.All code o.values o.store (A.post c fr)
  footprint := A.footprint

variable {img : Image Ram} {g : Sym} {m : FrameInfo}

/-- **The bridge from a frame contract to an atom core**, proved once per callee: from the frame's
entry atoms and the atom core's `pre` at the memory at entry (`fr.original`), some context of the
contract's core has its `pre` there, its footprint is within the atom core's, and its `post`, with
the return's write frame (the memory as at entry outside the stack and the core's footprint), gives
the atom core's `post`. -/
theorem Satisfies.toAtomCore {core : FnCore} {A : AtomCore}
    (hg : Satisfies img g (m.withFrame img.code core))
    (h : ∀ fr c args, Refine.Atom.All img.code args fr.original (m.entryAtoms fr) →
      Refine.Atom.All img.code args fr.original (A.pre c fr) →
      ∃ c₀, core.pre c₀ fr args fr.original ∧
        Refine.RegionsWithin (core.footprint c₀ fr) (A.footprint c fr) ∧
        ∀ o, Refine.RamWriteFrame fr.original o.store (fr.region :: core.footprint c₀ fr) →
          core.post c₀ fr o → Refine.Atom.All img.code o.values o.store (A.post c fr)) :
    Satisfies img g (m.withFrame img.code (A.toCore img.code)) := by
  refine hg.weaken ?_
  rintro ⟨fr, c⟩ args mem ⟨horig, hframe, hpre⟩
  subst horig
  obtain ⟨c₀, hc, hfoot, hpost⟩ := h fr c args hframe hpre
  exact ⟨(fr, c₀), ⟨rfl, hframe, hc⟩, fun o ho =>
    ⟨ho.tag, ho.frame, ho.written.mono (hfoot.cons_cons fr.region),
      hpost o ho.written ho.core⟩⟩

/-- `Satisfies.toAtomCore` for a contract with the ABI's shape (`FnCore.withAbiShape`, a registered
contract's form: every register of the shape of its width at the entry and at the return): the atom
core with the shape, the same obligation. -/
theorem Satisfies.toAtomCore_withAbiShape {core : FnCore} {A : AtomCore}
    (hg : Satisfies img g (m.withFrame img.code core.withAbiShape))
    (h : ∀ fr c args, Refine.Atom.All img.code args fr.original (m.entryAtoms fr) →
      Refine.Atom.All img.code args fr.original (A.pre c fr) →
      ∃ c₀, core.pre c₀ fr args fr.original ∧
        Refine.RegionsWithin (core.footprint c₀ fr) (A.footprint c fr) ∧
        ∀ o, Refine.RamWriteFrame fr.original o.store (fr.region :: core.footprint c₀ fr) →
          core.post c₀ fr o → Refine.Atom.All img.code o.values o.store (A.post c fr)) :
    Satisfies img g (m.withFrame img.code (A.toCore img.code).withAbiShape) := by
  refine hg.weaken ?_
  rintro ⟨fr, c⟩ args mem ⟨horig, hframe, hpre, hshape⟩
  subst horig
  obtain ⟨c₀, hc, hfoot, hpost⟩ := h fr c args hframe hpre
  exact ⟨(fr, c₀), ⟨rfl, hframe, hc, hshape⟩, fun o ho =>
    ⟨ho.tag, ho.frame, ho.written.mono (hfoot.cons_cons fr.region),
      hpost o ho.written ho.core.1, ho.core.2⟩⟩

/-- **The bridge from a callee's own layout to an atom core**, proved once per callee: a callee
proved with a layout over its own UIR `P` has the frame contract of `core.fnCore img.code lab`
(`Layout.withFrame_contract`); from the frame's entry atoms and the atom core's `pre`, a context
`c` and parameters `p` of its core at `lab`, from which its UIR returns `uo`, its atoms there
holding, its footprint within the atom core's, and from every result `r` of output `uo` whose done
atoms hold (with the return's write frame) the atom core's `post`. -/
theorem LayoutCore.satisfies_atoms {UOp : Nat → Type} {ULabel UValue UStore : Type}
    {usig : ULabel → Nat} {results : Nat} {P : Program UOp ULabel usig results}
    {D : Dialect UOp UValue UStore} {fn : LiftedFn Ram} {π : Placement} {Ctx : Type}
    {core : LayoutCore P D fn π Ctx} {lab : ULabel} {A : AtomCore}
    (hg : Satisfies img g (m.withFrame img.code (core.fnCore img.code lab)))
    (h : ∀ fr a args, Refine.Atom.All img.code args fr.original (m.entryAtoms fr) →
      Refine.Atom.All img.code args fr.original (A.pre a fr) →
      ∃ (c : Ctx) (p : core.Params lab) (uo : Output UValue UStore results),
        P.Exec D ⟨⟨lab, core.args lab p, core.store lab p⟩, []⟩ uo ∧
        Refine.Atom.All img.code args fr.original (core.atoms lab c fr p) ∧
        Refine.RegionsWithin (core.footprint c fr) (A.footprint a fr) ∧
        ∀ r (o : CFG.Output Value Ram Reg.count), uo = core.output r →
          Refine.RamWriteFrame fr.original o.store (fr.region :: core.footprint c fr) →
          Refine.Atom.All img.code o.values o.store (core.done c fr r) →
          Refine.Atom.All img.code o.values o.store (A.post a fr)) :
    Satisfies img g (m.withFrame img.code (A.toCore img.code)) := by
  refine hg.toAtomCore fun fr a args hframe hpre => ?_
  obtain ⟨c, p, uo, hexec, hatoms, hfoot, hpost⟩ := h fr a args hframe hpre
  exact ⟨(c, p, uo), ⟨hexec, hatoms⟩, hfoot,
    fun o hw ⟨r, hr, hdone⟩ => hpost r o hr hw hdone⟩

end X86Proofs.VM
