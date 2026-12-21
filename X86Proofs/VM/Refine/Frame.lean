import X86Proofs.VM.Refine.Exec

/-!
# Layouts of a function with its frame, and its contract on the bare machine

Every layout of a System V function restates its frame,
which a lifted program gives per function (in `M.Frames`: `frameAt b fr` per block,
`doneAt fr` at a return, `VM/Frame.lean`). So a user layout states only what the code computes: a
`LayoutCore`, whose atoms see the activation `fr`, and `Layout.withFrame frameAt doneAt core` is the
combined layout, an ordinary `Layout` (`VM/Refine/Layout.lean`): at each UIR label the frame atoms
of its block (`frameOf frameAt (core.start l) fr`) and the core's; at a return `doneAt` and the
core's; the return address, the memory at entry and the stack region the activation's.

- **The contract with the frame.** `LayoutCore.fnCore core code lab`: the `FnCore` (what the code
  computes, `VM/Frame.lean`) of the UIR's label `lab`: its context the core's, the UIR's parameters
  at `lab` and the UIR's output; at the entry the UIR's execution from `lab` and the core's entry
  atoms; at the return a result of that output whose core's done atoms hold.
  `Layout.withFrame_contract`: the layout's contract (`Layout.spec`, `Layout.satisfies`), with the
  entry block's frame atoms the frame's entry atoms and `doneAt` its return atoms, is the frame's
  contract `FrameInfo.withFrame m code (core.fnCore code lab)`.
- **On the bare machine.** `Layout.withFrame_routine`: that contract through `Satisfies.routine`
  (`VM/Frame.lean`): from a machine state at the function's address with the frame's `Pre`, the
  UIR's execution from `lab` and the core's entry atoms at the machine's registers, lean-x86's
  routine statement with System V's callee return, the frame's `Post`, and the UIR's output a result
  whose core's done atoms hold of the VM's return related to the final state.
- **Callees proved on their own.** `Layout.spec_of_satisfies`, `Layout.withFrame_spec_of_frame`: a
  callee's own contract (from a layout over its own UIR, or direct) as the contract of a layout of
  it over a caller's UIR that only summarizes it, which `Layout.calls_spec` (and `x86_refine`) use
  at the caller's calls; the two functions' proofs share no UIR and no layout.
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift
open Prelude.Execution.CallingConvention (SysVCalleeReturn)

/-- A layout without the frame: its atoms, its done atoms and the regions it writes through
pointers (its footprint) are given the activation, which `Layout.withFrame` adds. -/
structure LayoutCore {UOp : Nat → Type} {ULabel UValue UStore : Type} {usig : ULabel → Nat}
    {results : Nat} (P : Program UOp ULabel usig results) (D : Dialect UOp UValue UStore)
    (fn : LiftedFn Ram) (π : Placement) (Ctx : Type) where
  /-- The function's block each UIR block starts at; `none` for another function's. -/
  start : ULabel → Option Nat
  /-- The values a UIR location at the label carries. -/
  Params : ULabel → Type
  /-- The UIR arguments they make. -/
  args : (l : ULabel) → Params l → Values UValue (usig l)
  /-- The UIR store they make. -/
  store : (l : ULabel) → Params l → UStore
  /-- What the lifted location at `start l` holds besides the frame. -/
  atoms : (l : ULabel) → Ctx → Activation → Params l → List Refine.Atom
  /-- What a UIR return carries. -/
  Result : Type
  /-- The UIR output it makes. -/
  output : Result → Output UValue UStore results
  /-- What the function's return holds besides the frame. -/
  done : Ctx → Activation → Result → List Refine.Atom
  /-- Where an activation writes besides the stack region. -/
  footprint : Ctx → Activation → List Prelude.MemoryRegion

variable {UOp : Nat → Type} {ULabel UValue UStore : Type} {usig : ULabel → Nat} {results : Nat}
  {P : Program UOp ULabel usig results} {D : Dialect UOp UValue UStore} {fn : LiftedFn Ram}
  {π : Placement} {Ctx : Type}

/-- The frame atoms of the block a UIR label starts at, none for another function's label. -/
def frameOf (frameAt : Nat → Activation → List Refine.Atom) :
    Option Nat → Activation → List Refine.Atom
  | some b, fr => frameAt b fr
  | none, _ => []

@[refine_layout] theorem frameOf_some (frameAt : Nat → Activation → List Refine.Atom) (b : Nat)
    (fr : Activation) : frameOf frameAt (some b) fr = frameAt b fr := rfl

@[refine_layout] theorem frameOf_none (frameAt : Nat → Activation → List Refine.Atom)
    (fr : Activation) : frameOf frameAt none fr = [] := rfl

/-- The layout of `core` with frames: at each label the frame atoms of its block (`frameAt`) and
the core's; at a return `doneAt` and the core's done atoms; an activation's return address,
memory at entry and stack region the activation's, its regions also the core's footprint. The
context is the activation and the core's. -/
def Layout.withFrame (frameAt : Nat → Activation → List Refine.Atom)
    (doneAt : Activation → List Refine.Atom) (core : LayoutCore P D fn π Ctx) :
    Layout P D fn π (Activation × Ctx) where
  start := core.start
  Params := core.Params
  args := core.args
  store := core.store
  atoms l c p := frameOf frameAt (core.start l) c.1 ++ core.atoms l c.2 c.1 p
  Result := core.Result
  output := core.output
  done c r := doneAt c.1 ++ core.done c.2 c.1 r
  retAddr c := c.1.ret
  original c := c.1.original
  regions c := c.1.region :: core.footprint c.2 c.1

/-- What a core says of an activation from the UIR's label `lab` (`FnCore`, `VM/Frame.lean`):
the context is the core's, the UIR's parameters at `lab` and the UIR's output; at the entry the UIR
runs from `lab`'s location to that output and the core's atoms there hold; at a return the output
is a result's whose core's done atoms hold; the footprint is the core's. -/
def LayoutCore.fnCore (core : LayoutCore P D fn π Ctx) (code : CodeMap) (lab : ULabel) :
    FnCore where
  Ctx := Ctx × core.Params lab × Output UValue UStore results
  pre c fr args mem := P.Exec D ⟨⟨lab, core.args lab c.2.1, core.store lab c.2.1⟩, []⟩ c.2.2 ∧
    Refine.Atom.All code args mem (core.atoms lab c.1 fr c.2.1)
  post c fr o := ∃ r, c.2.2 = core.output r ∧
    Refine.Atom.All code o.values o.store (core.done c.1 fr r)
  footprint c fr := core.footprint c.1 fr

/-- **A function's contract with its frame, from its layout.** The contract of a layout with frames
(`Layout.satisfies`), when the frame atoms of the entry block are the frame's entry atoms and
`doneAt` its return atoms, is the frame's contract with the core's (`FrameInfo.withFrame`). -/
theorem Layout.withFrame_contract {m : FrameInfo} {frameAt : Nat → Activation → List Refine.Atom}
    {doneAt : Activation → List Refine.Atom} {core : LayoutCore P D fn π Ctx} {img : Image Ram}
    {lab : ULabel}
    (h : Satisfies img fn.name ((Layout.withFrame frameAt doneAt core).spec img.code lab))
    (hstart : core.start lab = some (fn.ir π).entry)
    (hentry : ∀ fr, frameAt (fn.ir π).entry fr = m.entryAtoms fr)
    (hdone : ∀ fr, doneAt fr = m.doneAtoms fr) :
    Satisfies img fn.name (m.withFrame img.code (core.fnCore img.code lab)) := by
  refine h.mono (fun c => ((c.1, c.2.1), c.2.2.1, c.2.2.2)) ?_ ?_
  · rintro ⟨fr, c, p, uo⟩ args mem ⟨horig, hframe, hexec, hcore⟩
    refine ⟨hexec, ?_, ?_⟩
    · show Refine.Atom.All img.code args mem
        (frameOf frameAt (core.start lab) fr ++ core.atoms lab c fr p)
      rw [hstart, frameOf_some, hentry, Refine.Atom.all_append]
      exact ⟨hframe, hcore⟩
    · show Refine.RamWriteFrame fr.original mem _
      rw [horig]
      exact Refine.RamWriteFrame.refl _ _
  · rintro ⟨fr, c, p, uo⟩ o ⟨htag, ⟨r, ho, hatoms⟩, hframe⟩
    have hatoms' : Refine.Atom.All img.code o.values o.store (doneAt fr ++ core.done c fr r) :=
      hatoms
    rw [hdone, Refine.Atom.all_append] at hatoms'
    exact ⟨htag, hatoms'.1, hframe, r, ho, hatoms'.2⟩

/-- **A function with a frame on the bare machine, from its layout.** Function `fn` registered in
an image certified at the bare machine (`G`) at placement `π`, its code there (`hp`), with every
UIR block of its layout with frames matched, the UIR's label `lab` started at its entry, and its
frame's entry and return atoms the frame module's (`frameAt_entry`, `doneAt_canonical`): called
from a machine state at its entry address with the library's entry assumptions, the frame's `Pre`
of an activation `fr`, the UIR's execution from `lab`'s location of parameters `p` to an output
`uo` and the core's entry atoms at the machine's registers, the runner returns at a unique final
state, a supported machine state whose memory outside `regions` (covering the stack region and the
core's footprint) is as at entry, with DF clear, where lean-x86's System V callee return to
`fr.ret` and the frame's `Post` hold, and `uo` is the output of a result whose core's done atoms
hold of the VM's return related to the final state (`ThreadRetRel`). The frame's side conditions
(`hfp`, `hpreserved`, `hlive`) are decided on its literals, as `Satisfies.routine`'s. -/
theorem Layout.withFrame_routine [bindings : Bindings] {img : Image Ram}
    (G : Image.Instrs bareMachine img) (he : img.entry fn.name = some ⟨fn, π⟩)
    (hp : fn.code.Placed π img.code) {m : FrameInfo}
    {frameAt : Nat → Activation → List Refine.Atom} {doneAt : Activation → List Refine.Atom}
    {core : LayoutCore P D fn π Ctx} {lab : ULabel}
    (blocks : ∀ label, (Layout.withFrame frameAt doneAt core).BlockSimulation img label)
    (hstart : core.start lab = some (fn.ir π).entry)
    (hblock : ((fn.ir π).blocks (fn.ir π).entry).isSome = true)
    (hentry : ∀ fr, frameAt (fn.ir π).entry fr = m.entryAtoms fr)
    (hdone : ∀ fr, doneAt fr = m.doneAtoms fr)
    {initial : RamState} {fr : Activation} {c : Ctx} {p : core.Params lab}
    {uo : Output UValue UStore results} {n : Nat} {regions : Vector Prelude.MemoryRegion n}
    (hready : EntryReady img.code initial) (hrip : initial.RIP = (Entry.mk fn π).addr)
    (hpre : m.Pre img.code fr initial)
    (hexec : P.Exec D ⟨⟨lab, core.args lab p, core.store lab p⟩, []⟩ uo)
    (hcore : Refine.Atom.All img.code (regsOf initial) initial.external (core.atoms lab c fr p))
    (hregions : ∀ x, (∀ r ∈ regions, ¬ r.Contains x) →
      ∀ r ∈ fr.region :: core.footprint c fr, ¬ r.Contains x)
    (hfp : m.fpPreserved = [39, 50, 51])
    (hpreserved : ∀ r : Fin Reg.count, r.val ∈ Activation.calleeSavedNumbers → r ∈ m.preserved)
    (hlive : ∀ r ∈ [4, 22, 39, 50, 51] ++ m.preserved.map Fin.val, Live fn.sig.ret r) :
    RoutineResult bindings initial regions fun t => SysVCalleeReturn initial t fr.ret ∧
      m.Post fr (core.footprint c fr) t ∧ ∃ r, uo = core.output r ∧ ∃ o,
        ThreadRetRel bareMachine img fn.sig.ret o t ∧
          Refine.Atom.All img.code o.values o.store (core.done c fr r) := by
  have hS := Layout.withFrame_contract (m := m)
    (Layout.satisfies he hp hstart hblock blocks) hstart hentry hdone
  refine (Satisfies.routine G he hS (c := (c, p, uo)) hready hrip hpre ⟨hexec, hcore⟩ hregions hfp
    hpreserved hlive).mono ?_
  rintro t ⟨hsys, hpost, o, hrel, r, ho, hdone'⟩
  exact ⟨hsys, hpost, r, ho, o, hrel, hdone'⟩

/-- **A function with a frame on the bare machine, from its layout, as a routine statement's
exit.** `Layout.withFrame_routine` (the same hypotheses, and the initial state's
`MachineRamUnitStrideDecodable`) through `Satisfies.routine_exit`: the exit clause of lean-x86's
routine statements in their order (a unique return, a supported machine state,
`MachineRamUnitStrideDecodable` again, RBX, RBP and R12–R15, DF clear, memory outside `regions`, all
of MXCSR and the x87 control word), then the fixed part kept, System V's callee return, the frame's
`Post`, and `uo` the output of a result whose core's done atoms hold of the VM's return related to
the final state. -/
theorem Layout.withFrame_routine_exit [bindings : Bindings] {img : Image Ram}
    (G : Image.Instrs bareMachine img) (he : img.entry fn.name = some ⟨fn, π⟩)
    (hp : fn.code.Placed π img.code) {m : FrameInfo}
    {frameAt : Nat → Activation → List Refine.Atom} {doneAt : Activation → List Refine.Atom}
    {core : LayoutCore P D fn π Ctx} {lab : ULabel}
    (blocks : ∀ label, (Layout.withFrame frameAt doneAt core).BlockSimulation img label)
    (hstart : core.start lab = some (fn.ir π).entry)
    (hblock : ((fn.ir π).blocks (fn.ir π).entry).isSome = true)
    (hentry : ∀ fr, frameAt (fn.ir π).entry fr = m.entryAtoms fr)
    (hdone : ∀ fr, doneAt fr = m.doneAtoms fr)
    {initial : RamState} {fr : Activation} {c : Ctx} {p : core.Params lab}
    {uo : Output UValue UStore results} {n : Nat} {regions : Vector Prelude.MemoryRegion n}
    (hready : EntryReady img.code initial) (hrip : initial.RIP = (Entry.mk fn π).addr)
    (hpre : m.Pre img.code fr initial)
    (hexec : P.Exec D ⟨⟨lab, core.args lab p, core.store lab p⟩, []⟩ uo)
    (hcore : Refine.Atom.All img.code (regsOf initial) initial.external (core.atoms lab c fr p))
    (hregions : ∀ x, (∀ r ∈ regions, ¬ r.Contains x) →
      ∀ r ∈ fr.region :: core.footprint c fr, ¬ r.Contains x)
    (hfp : m.fpPreserved = [39, 50, 51])
    (hpreserved : ∀ r : Fin Reg.count, r.val ∈ Activation.calleeSavedNumbers → r ∈ m.preserved)
    (hlive : ∀ r ∈ [4, 22, 39, 50, 51] ++ m.preserved.map Fin.val, Live fn.sig.ret r)
    (hdecodable : Prelude.MachineRamUnitStrideDecodable bindings initial) :
    ∃ fuel final, Prelude.UniqueExecution initial fuel final ∧
      Prelude.SupportedIntegerMachineState bindings.processor final ∧
      Prelude.MachineRamUnitStrideDecodable bindings final ∧
      (∀ register ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15],
        final.regValue register = initial.regValue register) ∧
      Prelude.RFLAGS.DirectionFlagClear final.RFLAGS ∧
      Prelude.MemoryWriteFrame initial final regions ∧
      final.MXCSR = initial.MXCSR ∧ final.FP87_Control = initial.FP87_Control ∧
      fixedPart final = fixedPart initial ∧ SysVCalleeReturn initial final fr.ret ∧
      m.Post fr (core.footprint c fr) final ∧ ∃ r, uo = core.output r ∧ ∃ o,
        ThreadRetRel bareMachine img fn.sig.ret o final ∧
          Refine.Atom.All img.code o.values o.store (core.done c fr r) := by
  have hS := Layout.withFrame_contract (m := m)
    (Layout.satisfies he hp hstart hblock blocks) hstart hentry hdone
  obtain ⟨fuel, final, hu, hs, hd, hcs, hdf, hw, hmx, hfcw, hfix, hsys, hpost, o, hrel, r, ho,
    hdone'⟩ := Satisfies.routine_exit G he hS (c := (c, p, uo)) hready hrip hpre ⟨hexec, hcore⟩
      hregions hfp hpreserved hlive hdecodable
  exact ⟨fuel, final, hu, hs, hd, hcs, hdf, hw, hmx, hfcw, hfix, hsys, hpost, r, ho, o, hrel,
    hdone'⟩

/-! ## Callees proved on their own

A caller's layout matches a call of another function `g` through a contract of `g` from a layout
over the caller's own UIR (`Layout.calls_spec`, which `x86_refine` applies with that contract in
context): the UIR has a label for `g`, and `g`'s layout `Lg` starts there. `g` need not be proved
over that UIR. When `g` is proved on its own (any `Satisfies img g S`: from a layout over its own
UIR, or directly), the caller's UIR gives `g` a *summary*, a label whose block returns `g`'s result
(an operation of the caller's dialect), and `Lg` is a layout of `g` over the caller's UIR that
starts only there: its `start` is `none` at the caller's own labels, and its blocks are never
refined (no `BlockSimulation` of it is proved). `Layout.spec_of_satisfies` gives `Lg`'s contract
from `g`'s own; for contracts with frames, `Layout.withFrame_spec_of_frame` from `g`'s contract
with its frame, so that only the cores are related. Either is proved once per callee and caller
UIR, not per call, and no UIR or layout is shared between the two functions' proofs. -/

/-- **A callee's own contract as a layout contract over a caller's UIR.** Function `g` satisfies
`S`, and `Lg` is a layout of it over the caller's UIR `P`: if from every entry of `Lg`'s contract
from the UIR's label `lab` (the UIR's execution from `lab` to `uo`, `Lg`'s atoms there, its frame)
some context of `S` has its precondition, and every output satisfying `S`'s postcondition is a
return related to `uo` (`Layout.RetRel`), `g` satisfies `Lg`'s contract (`Layout.spec`), which
`Layout.calls_spec` uses at every call of `g`. -/
theorem Layout.spec_of_satisfies {fng : LiftedFn Ram} {πg : Placement} {Ctx' : Type}
    {Lg : Layout P D fng πg Ctx'} {img : Image Ram} {g : Sym} {S : FnSpec Ram} {lab : ULabel}
    (hg : Satisfies img g S)
    (h : ∀ c p uo args mem, P.Exec D ⟨⟨lab, Lg.args lab p, Lg.store lab p⟩, []⟩ uo →
      Refine.Atom.All img.code args mem (Lg.atoms lab c p) →
      Refine.RamWriteFrame (Lg.original c) mem (Lg.regions c) →
      ∃ cg, S.pre cg args mem ∧ ∀ o, S.post cg o → Lg.RetRel img.code c uo o) :
    Satisfies img g (Lg.spec img.code lab) :=
  hg.weaken fun ⟨c, p, uo⟩ args mem ⟨hexec, hatoms, hframe⟩ => h c p uo args mem hexec hatoms hframe

/-- An activation with another memory at entry: its frame atoms are the same. -/
theorem FrameInfo.entryAtoms_withOriginal (m : FrameInfo) (fr : Activation) (mem : Ram) :
    m.entryAtoms { fr with original := mem } = m.entryAtoms fr := rfl

/-- An activation with another memory at entry: its return atoms are the same. -/
theorem FrameInfo.doneAtoms_withOriginal (m : FrameInfo) (fr : Activation) (mem : Ram) :
    m.doneAtoms { fr with original := mem } = m.doneAtoms fr := rfl

/-- **A callee's own contract with its frame as a layout contract with frames over a caller's
UIR.** Function `g` satisfies the contract of its frame `m` and core `coreG`, and `core` is a
layout core of it over the caller's UIR `P`, starting at `g`'s entry at the UIR's label `lab`, put
on the frame module's atoms (`frameAt_entry`, `doneAt_canonical`). If from the UIR's execution
from `lab`'s location of parameters `p` to `uo`, `core`'s atoms there and the memory `mem` as at
the activation's entry outside its stack region and `core`'s footprint, at an activation whose
memory at entry is `mem` (`{ fr with original := mem }`), some context of `coreG` has its `pre`,
its footprint lies in `core`'s, and every output satisfying its `post` has the done atoms of a
result whose output is `uo`, then `g` satisfies the contract of
`Layout.withFrame frameAt doneAt core` from `lab`, which `Layout.calls_spec` (and so
`x86_refine`) uses at every call of `g`. -/
theorem Layout.withFrame_spec_of_frame {m : FrameInfo} {coreG : FnCore}
    {frameAt : Nat → Activation → List Refine.Atom} {doneAt : Activation → List Refine.Atom}
    {core : LayoutCore P D fn π Ctx} {img : Image Ram} {g : Sym} {lab : ULabel}
    (hg : Satisfies img g (m.withFrame img.code coreG))
    (hstart : core.start lab = some (fn.ir π).entry)
    (hentry : ∀ fr, frameAt (fn.ir π).entry fr = m.entryAtoms fr)
    (hdone : ∀ fr, doneAt fr = m.doneAtoms fr)
    (h : ∀ c fr p uo args mem, P.Exec D ⟨⟨lab, core.args lab p, core.store lab p⟩, []⟩ uo →
      Refine.Atom.All img.code args mem (core.atoms lab c fr p) →
      Refine.RamWriteFrame fr.original mem (fr.region :: core.footprint c fr) →
      ∃ cg, coreG.pre cg { fr with original := mem } args mem ∧
        Refine.RegionsWithin (coreG.footprint cg { fr with original := mem })
          (core.footprint c fr) ∧
        ∀ o, coreG.post cg { fr with original := mem } o →
          ∃ r, uo = core.output r ∧ Refine.Atom.All img.code o.values o.store (core.done c fr r)) :
    Satisfies img g ((Layout.withFrame frameAt doneAt core).spec img.code lab) := by
  rintro ⟨⟨fr, c⟩, p, uo⟩ args mem ⟨hexec, hatoms, hframe⟩
  have hatoms' : Refine.Atom.All img.code args mem
      (frameOf frameAt (core.start lab) fr ++ core.atoms lab c fr p) := hatoms
  rw [hstart, frameOf_some, hentry, Refine.Atom.all_append] at hatoms'
  obtain ⟨cg, hpre, hfoot, hpost⟩ := h c fr p uo args mem hexec hatoms'.2 hframe
  obtain ⟨t, o, hent, hex, htag, hdoneAtoms, hwritten, hcore⟩ :=
    hg ({ fr with original := mem }, cg) args mem
      ⟨rfl, (FrameInfo.entryAtoms_withOriginal m fr mem).symm ▸ hatoms'.1, hpre⟩
  obtain ⟨r, hr, hdone'⟩ := hpost o hcore
  refine ⟨t, o, hent, hex, htag, ⟨r, hr, ?_⟩, ?_⟩
  · show Refine.Atom.All img.code o.values o.store (doneAt fr ++ core.done c fr r)
    rw [hdone, Refine.Atom.all_append, ← FrameInfo.doneAtoms_withOriginal m fr mem]
    exact ⟨hdoneAtoms, hdone'⟩
  · show Refine.RamWriteFrame fr.original o.store (fr.region :: core.footprint c fr)
    refine Refine.RamWriteFrame.trans hframe hwritten fun x hx => ?_
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨fr.region, List.mem_cons_self, Nat.le_refl _, Nat.le_refl _⟩
    · obtain ⟨y, hy, h1, h2⟩ := hfoot x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, h1, h2⟩

end X86Proofs.VM
