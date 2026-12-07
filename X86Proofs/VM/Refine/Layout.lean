import X86Proofs.VM.Frame
import X86Proofs.Refine.Lemma.Store

/-!
# Layouts of one function: where a user IR's values live in a lifted function

A **layout** relates a user IR (UIR: a CFG
program `P` with dialect `D` over its own values and store) to one lifted function `fn` at a
placement `π` (`LiftedFn`, its blocks `fn.ir π`), on the VM: blocks are numbered within the
function, and a call to another function is matched through that function's contract (`Satisfies`,
`VM/Contract.lean`), never by refining its blocks. Its atoms are `Refine.Atom`s
(`Refine/Atom.lean`), which `x86_refine` (`VM/Refine/Tactic.lean`) reads one by one.

**The lifted side.** A location of the function (`Loc`) is a block, its registers and the memory;
`Func.run F code l` is what the block does from it (`Block.eval` of the lifted dialect on the
image's code `code`). The function runs a block at a time along jumps to its own blocks
(`JumpRun`, `Ahead`, `Onward`) to a block whose transfer is a call (`CallTo`) or a return
(`ReturnOf`).

**A layout** gives per UIR label `l`: `start l`, the function's block the UIR block starts at
(`none` for a label of another function's UIR, such as a callee's, which this layout does not
refine); `Params l`, `args l p`, `store l p`, the UIR location; `atoms l c p`, what the lifted
location holds in an activation with context `c` (`Refine.Atom`); and for a whole activation its
return's `Result`, `output`, `done` atoms, the address its `ret` pops (`retAddr`), the memory at its
entry (`original`) and the regions it may write (`regions`).

**Relations.**
- `Layout.Rel L code c u l`: `l` is at `u`'s block (a block of the function), `u`'s arguments and
  store are some parameters' whose atoms hold of `l`, and `l`'s store keeps the frame.
- `Layout.RetRel L code c uo lo`: a UIR return and a lifted one: tagged with the return address,
  `uo` the output of a result whose done atoms hold, the frame kept.
- `Layout.Resumes Lc L code c' c uf k guard`: after a call whose callee runs in context `c'` of the
  callee's layout `Lc`, from the caller in context `c` of `L`: every callee return (`Lc.RetRel`)
  that the UIR frame `uf` accepts is accepted by the lifted frame's guard and resumes the caller at
  its block `k`, related.

**A block's obligation** (`Layout.BlockSimulation L img label`): with the function's code placed at
`π` in the image (`FuncCode.Placed`, the hypothesis each store's apartness from its instruction
follows from), from every UIR location at `label` related in a context `c` to a lifted location
`l`, the function matches the UIR block's transfer (`Layout.MatchedBy`):
- a UIR jump to `u`: a run along jumps to a location related to `u`;
- a UIR return: a run to a block that returns related (`RetRel`);
- a UIR call of `u` pushing `uf`: a run to a block that calls by name or through a pointer the
  image resolves (`Layout.CallMatched`), with its continuation a block `k` of the function, and
  either (`Layout.Calls`) a call of the function itself, whose entry is related to `u` in some
  context `c'` and whose returns resume the caller (`Resumes L L`), or a call of another function
  `g` through a contract `S` (`Satisfies img g S`): for every execution of the UIR's callee, the
  callee's precondition holds at some context and every return satisfying its postcondition
  resumes the caller related.

A label whose `start` is `none` is related to nothing, so its obligation holds of no location.
`Layout.spec L code lab` is the contract a layout gives the function from the UIR's label `lab`
(`VM/Refine/Exec.lean`, `Layout.satisfies`): its context the activation's, the UIR's parameters at
`lab` and the UIR's output; its precondition the UIR's execution from `lab` to that output, the
atoms and the frame; its postcondition `RetRel`. A call of a function proved so is matched by
`Layout.calls_spec`, a call of the function itself by `Layout.calls_self`: both leave the same goal,
the callee's entry related and its returns resuming the caller.
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

/-! ## The lifted function, a block at a time -/

/-- A point of a run inside one function: a block, its registers and the memory. -/
abbrev Loc := CFG.Location Value Ram Nat (fun _ => Reg.count)

/-- What block `l.label` of `F` does from `l`, on the image's code `code`; stuck if there is no
such block. -/
noncomputable def Func.run (F : Func Ram) (code : CodeMap) (l : Loc) :
    CFG.Transfer Value Ram Target Target.sig Reg.count :=
  match F.blocks l.label with
  | some body => body.eval (dialect code) l.arguments l.store
  | none => .stuck

/-- A block of the function runs its body. -/
theorem Func.run_of_blocks {F : Func Ram} {code : CodeMap} {b : Nat} {body : Body Ram}
    (h : F.blocks b = some body) (args : CFG.Values Value Reg.count) (m : Ram) :
    F.run code ⟨b, args, m⟩ = body.eval (dialect code) args m := by
  simp only [Func.run, h]

/-- The function runs from `l` to `l'` along jumps to its own blocks. -/
inductive JumpRun (F : Func Ram) (code : CodeMap) : Loc → Loc → Prop where
  | refl (l : Loc) : JumpRun F code l l
  | jump {l l' : Loc} {b : Nat} {args : CFG.Values Value Reg.count} {m : Ram} :
      F.run code l = .jump ⟨.local b, args, m⟩ → (F.blocks b).isSome = true →
      JumpRun F code ⟨b, args, m⟩ l' → JumpRun F code l l'

/-- From `l`, the function runs along jumps to a location with `E`. -/
def Ahead (F : Func Ram) (code : CodeMap) (E : Loc → Prop) (l : Loc) : Prop :=
  ∃ l', JumpRun F code l l' ∧ E l'

/-- A block's transfer `t` goes on to a block of the function from which it runs to a location
with `E` (a jump to its own block), or is another transfer with `fin` (a call, a return). -/
def Onward (F : Func Ram) (code : CodeMap) (E : Loc → Prop)
    (fin : CFG.Transfer Value Ram Target Target.sig Reg.count → Prop) :
    CFG.Transfer Value Ram Target Target.sig Reg.count → Prop
  | .jump ⟨.local b, args, m⟩ => (F.blocks b).isSome = true ∧ Ahead F code E ⟨b, args, m⟩
  | t => fin t

/-- A call of a location and a frame with `Q`. -/
def CallTo (Q : CFG.Location Value Ram Target Target.sig →
    CFG.StackFrame Value Target Target.sig Reg.count → Prop) :
    CFG.Transfer Value Ram Target Target.sig Reg.count → Prop
  | .call l fr => Q l fr
  | _ => False

/-- A return with `Q`. -/
def ReturnOf (Q : CFG.Output Value Ram Reg.count → Prop) :
    CFG.Transfer Value Ram Target Target.sig Reg.count → Prop
  | .returned o => Q o
  | _ => False

/-! ## Layouts -/

/-- A layout of the UIR program `P` with dialect `D` in the lifted function `fn` at placement `π`,
with contexts `Ctx`. -/
structure Layout {UOp : Nat → Type} {ULabel UValue UStore : Type} {usig : ULabel → Nat}
    {results : Nat} (P : Program UOp ULabel usig results) (D : Dialect UOp UValue UStore)
    (fn : LiftedFn Ram) (π : Placement) (Ctx : Type) where
  /-- The function's block each UIR block starts at; `none` for a label of another function's
  UIR, which the layout does not refine. -/
  start : ULabel → Option Nat
  /-- The values a UIR location at the label carries. -/
  Params : ULabel → Type
  /-- The UIR arguments they make. -/
  args : (l : ULabel) → Params l → Values UValue (usig l)
  /-- The UIR store they make. -/
  store : (l : ULabel) → Params l → UStore
  /-- What the lifted location at `start l` holds. -/
  atoms : (l : ULabel) → Ctx → Params l → List Refine.Atom
  /-- What a UIR return carries. -/
  Result : Type
  /-- The UIR output it makes. -/
  output : Result → Output UValue UStore results
  /-- What the function's return holds. -/
  done : Ctx → Result → List Refine.Atom
  /-- The address an activation's `ret` pops. -/
  retAddr : Ctx → BitVec 64
  /-- The memory at an activation's entry. -/
  original : Ctx → Ram
  /-- Where an activation may write. -/
  regions : Ctx → List Prelude.MemoryRegion

variable {UOp : Nat → Type} {ULabel UValue UStore : Type} {usig : ULabel → Nat} {results : Nat}
  {P : Program UOp ULabel usig results} {D : Dialect UOp UValue UStore} {fn : LiftedFn Ram}
  {π : Placement} {Ctx : Type}

/-- A UIR location and a location of the function in an activation with context `c`: at the
UIR block's block, which the function has, its values some parameters' whose atoms hold, the frame
kept. -/
structure Layout.Rel (L : Layout P D fn π Ctx) (code : CodeMap) (c : Ctx)
    (u : CFG.Location UValue UStore ULabel usig) (l : Loc) : Prop where
  label : L.start u.label = some l.label
  block : ((fn.ir π).blocks l.label).isSome = true
  params : ∃ p, u.arguments = L.args u.label p ∧ u.store = L.store u.label p ∧
    Refine.Atom.All code l.arguments l.store (L.atoms u.label c p)
  frame : Refine.RamWriteFrame (L.original c) l.store (L.regions c)

/-- A UIR return and a return of the function from an activation with context `c`. -/
structure Layout.RetRel (L : Layout P D fn π Ctx) (code : CodeMap) (c : Ctx)
    (uo : Output UValue UStore results) (lo : CFG.Output Value Ram Reg.count) : Prop where
  tag : lo.tag = some ⟨64, L.retAddr c⟩
  result : ∃ r, uo = L.output r ∧ Refine.Atom.All code lo.values lo.store (L.done c r)
  frame : Refine.RamWriteFrame (L.original c) lo.store (L.regions c)

/-- After a call whose callee runs with context `c'` of its layout `Lc`, by a caller with context
`c` of `L`: every return of the callee that the UIR frame `uf` accepts is accepted by the lifted
frame's guard and resumes the caller at its block `k`, related. -/
def Layout.Resumes {fnc : LiftedFn Ram} {πc : Placement} {Ctx' : Type}
    (Lc : Layout P D fnc πc Ctx') (L : Layout P D fn π Ctx) (code : CodeMap) (c' : Ctx') (c : Ctx)
    (uf : CFG.StackFrame UValue ULabel usig results) (k : Nat) (guard : Option Value) : Prop :=
  ∀ uo lo, Lc.RetRel code c' uo lo → uf.Accepts D uo.tag = true →
    Frame.accepts guard lo.tag = true ∧ L.Rel code c (uf.resume uo) ⟨k, lo.values, lo.store⟩

/-- A call, from a caller with context `c`, of function `g` with arguments `args` and memory `m`,
resuming at block `k` under the guard `guard`, matches the UIR's call of `u` pushing `uf`: a call of
the function itself, its entry related to `u` and its returns resuming the caller; or a call
through a contract of `g`, met for every execution of the UIR's callee, its returns resuming the
caller. -/
def Layout.Calls (L : Layout P D fn π Ctx) (img : Image Ram) (c : Ctx)
    (u : CFG.Location UValue UStore ULabel usig) (uf : CFG.StackFrame UValue ULabel usig results)
    (g : Sym) (args : CFG.Values Value Reg.count) (m : Ram) (k : Nat) (guard : Option Value) :
    Prop :=
  (g = fn.name ∧ ∃ c', L.Rel img.code c' u ⟨(fn.ir π).entry, args, m⟩ ∧
    Layout.Resumes L L img.code c' c uf k guard) ∨
  ∃ S : FnSpec Ram, Satisfies img g S ∧ ∀ uo, P.Exec D ⟨u, []⟩ uo → uf.Accepts D uo.tag = true →
    ∃ cg, S.pre cg args m ∧ ∀ lo, S.post cg lo →
      Frame.accepts guard lo.tag = true ∧ L.Rel img.code c (uf.resume uo) ⟨k, lo.values, lo.store⟩

/-- A block's call matches the UIR's call of `u` pushing `uf`: by name, or through a pointer the
image resolves, its continuation a block of the function (`Layout.Calls`). -/
def Layout.CallMatched (L : Layout P D fn π Ctx) (img : Image Ram) (c : Ctx)
    (u : CFG.Location UValue UStore ULabel usig) (uf : CFG.StackFrame UValue ULabel usig results) :
    CFG.Location Value Ram Target Target.sig → CFG.StackFrame Value Target Target.sig Reg.count →
      Prop
  | ⟨.fn g, args, m⟩, fr => ∃ k, fr.target = .local k ∧ L.Calls img c u uf g args m k fr.guard
  | ⟨.dyn, args, m⟩, fr => ∃ k, fr.target = .local k ∧ ∃ g, img.fnAt (dynAddr args) = some g ∧
      L.Calls img c u uf g (dynArgs args) m k fr.guard
  | _, _ => False

/-- What the function, from `l`, must do to match a UIR block's transfer in an activation with
context `c`, in the image `img`: a jump by a run to a related location; a call by a run to a block
whose call matches it (`CallMatched`); a return by a run to a block that returns related. A stuck
UIR block asks nothing. -/
def Layout.MatchedBy (L : Layout P D fn π Ctx) (img : Image Ram) (c : Ctx) (l : Loc) :
    Transfer UValue UStore ULabel usig results → Prop
  | .jump u => Ahead (fn.ir π) img.code (L.Rel img.code c u) l
  | .call u uf => Ahead (fn.ir π) img.code
      (fun l' => CallTo (L.CallMatched img c u uf) ((fn.ir π).run img.code l')) l
  | .returned uo => Ahead (fn.ir π) img.code
      (fun l' => ReturnOf (L.RetRel img.code c uo) ((fn.ir π).run img.code l')) l
  | .stuck => True

/-- UIR block `label` is matched by the function in the image `img`: with the function's code
placed at the layout's placement in the image's code (`FuncCode.Placed`), from every UIR location
at `label` related in a context `c` to a location `l` of the function, the function matches the
block's transfer. The placement is the one `π` the layout is at; nothing is proved for another.
It gives each store's apartness from its own instruction (`StoreOk.apart`): the instruction's
bytes are code bytes (`FuncCode.Placed.instr_bytes`), which a `writable` region misses
(`Refine.Writable.notCode`), so a layout states no code range. A proof that does not need it
proves the statement without it (`fun _ => h`). -/
def Layout.BlockSimulation (L : Layout P D fn π Ctx) (img : Image Ram) (label : ULabel) : Prop :=
  fn.code.Placed π img.code →
    ∀ (c : Ctx) (arguments : Values UValue (usig label)) (store : UStore) (l : Loc),
      L.Rel img.code c ⟨label, arguments, store⟩ l →
        L.MatchedBy img c l (P.runBlock D ⟨label, arguments, store⟩)

/-- The contract a layout gives the function from the UIR's label `lab`: from an entry where the
UIR runs from `lab`'s location of some parameters to an output, with the atoms and the frame, a
return related to that output. -/
def Layout.spec (L : Layout P D fn π Ctx) (code : CodeMap) (lab : ULabel) : FnSpec Ram where
  Ctx := Ctx × L.Params lab × Output UValue UStore results
  pre c args mem := P.Exec D ⟨⟨lab, L.args lab c.2.1, L.store lab c.2.1⟩, []⟩ c.2.2 ∧
    Refine.Atom.All code args mem (L.atoms lab c.1 c.2.1) ∧
    Refine.RamWriteFrame (L.original c.1) mem (L.regions c.1)
  post c o := L.RetRel code c.1 c.2.2 o

/-! ## Running a block at a time -/

section Run

variable {F : Func Ram} {code : CodeMap} {E : Loc → Prop}
  {fin : CFG.Transfer Value Ram Target Target.sig Reg.count → Prop}

/-- No block: the location itself. -/
theorem Ahead.here {l : Loc} (h : E l) : Ahead F code E l := ⟨l, .refl l, h⟩

/-- One block, then on from its transfer: `fin` of a block's transfer is `E` of its location. -/
theorem Ahead.of_step {l : Loc} (hfin : ∀ l', fin (F.run code l') → E l')
    (h : Onward F code E fin (F.run code l)) : Ahead F code E l := by
  generalize ht : F.run code l = t at h
  match t, h with
  | .jump ⟨.local b, args, m⟩, ⟨hb, l'', hr, he⟩ => exact ⟨l'', .jump ht hb hr, he⟩
  | .jump ⟨.fn _, _, _⟩, h => exact ⟨l, .refl l, hfin l (by rw [ht]; exact h)⟩
  | .jump ⟨.dyn, _, _⟩, h => exact ⟨l, .refl l, hfin l (by rw [ht]; exact h)⟩
  | .jump ⟨.sys, _, _⟩, h => exact ⟨l, .refl l, hfin l (by rw [ht]; exact h)⟩
  | .jump ⟨.trap, _, _⟩, h => exact ⟨l, .refl l, hfin l (by rw [ht]; exact h)⟩
  | .jump ⟨.sigreturn, _, _⟩, h => exact ⟨l, .refl l, hfin l (by rw [ht]; exact h)⟩
  | .call _ _, h => exact ⟨l, .refl l, hfin l (by rw [ht]; exact h)⟩
  | .returned _, h => exact ⟨l, .refl l, hfin l (by rw [ht]; exact h)⟩
  | .stuck, h => exact ⟨l, .refl l, hfin l (by rw [ht]; exact h)⟩

/-- One block towards a location with `E` (a UIR jump's target). -/
theorem Ahead.of_step_jump {l : Loc} (h : Onward F code E (fun _ => False) (F.run code l)) :
    Ahead F code E l :=
  Ahead.of_step (fun _ h => h.elim) h

/-- One block towards a block that calls with `Q`. -/
theorem Ahead.of_step_call {Q : CFG.Location Value Ram Target Target.sig →
      CFG.StackFrame Value Target Target.sig Reg.count → Prop} {l : Loc}
    (h : Onward F code (fun l' => CallTo Q (F.run code l')) (CallTo Q) (F.run code l)) :
    Ahead F code (fun l' => CallTo Q (F.run code l')) l :=
  Ahead.of_step (fun _ h => h) h

/-- One block towards a block that returns with `Q`. -/
theorem Ahead.of_step_ret {Q : CFG.Output Value Ram Reg.count → Prop} {l : Loc}
    (h : Onward F code (fun l' => ReturnOf Q (F.run code l')) (ReturnOf Q) (F.run code l)) :
    Ahead F code (fun l' => ReturnOf Q (F.run code l')) l :=
  Ahead.of_step (fun _ h => h) h

/-- A jump to a block of the function, then on from there. -/
theorem Onward.jump {b : Nat} {args : CFG.Values Value Reg.count} {m : Ram}
    (hb : (F.blocks b).isSome = true) (h : Ahead F code E ⟨b, args, m⟩) :
    Onward F code E fin (.jump ⟨.local b, args, m⟩) := ⟨hb, h⟩

/-- A call: `fin` of it. -/
theorem Onward.call {l : CFG.Location Value Ram Target Target.sig}
    {fr : CFG.StackFrame Value Target Target.sig Reg.count} (h : fin (.call l fr)) :
    Onward F code E fin (.call l fr) := h

/-- A return: `fin` of it. -/
theorem Onward.returned {o : CFG.Output Value Ram Reg.count} (h : fin (.returned o)) :
    Onward F code E fin (.returned o) := h

/-- A guard that holds. -/
theorem Onward.guard {g : Prop} [Decidable g]
    {x : CFG.Transfer Value Ram Target Target.sig Reg.count} (hg : g)
    (h : Onward F code E fin x) : Onward F code E fin (if g then x else .stuck) := by
  simp only [hg, ↓reduceIte]
  exact h

/-- A branch, each way. -/
theorem Onward.ite {c : Prop} [Decidable c]
    {x y : CFG.Transfer Value Ram Target Target.sig Reg.count}
    (hx : c → Onward F code E fin x) (hy : ¬c → Onward F code E fin y) :
    Onward F code E fin (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

end Run

/-- A call with `Q`. -/
theorem CallTo.intro {Q : CFG.Location Value Ram Target Target.sig →
      CFG.StackFrame Value Target Target.sig Reg.count → Prop}
    {l : CFG.Location Value Ram Target Target.sig}
    {fr : CFG.StackFrame Value Target Target.sig Reg.count} (h : Q l fr) :
    CallTo Q (.call l fr) := h

/-- A return with `Q`. -/
theorem ReturnOf.intro {Q : CFG.Output Value Ram Reg.count → Prop}
    {o : CFG.Output Value Ram Reg.count} (h : Q o) : ReturnOf Q (.returned o) := h

/-! ## UIR transfers -/

section MatchedBy

variable {L : Layout P D fn π Ctx} {img : Image Ram} {c : Ctx} {l : Loc}

theorem Layout.matches_jump {u : CFG.Location UValue UStore ULabel usig} :
    L.MatchedBy img c l (.jump u) = Ahead (fn.ir π) img.code (L.Rel img.code c u) l := rfl

theorem Layout.matches_call {u : CFG.Location UValue UStore ULabel usig}
    {uf : CFG.StackFrame UValue ULabel usig results} :
    L.MatchedBy img c l (.call u uf) = Ahead (fn.ir π) img.code
      (fun l' => CallTo (L.CallMatched img c u uf) ((fn.ir π).run img.code l')) l :=
  rfl

theorem Layout.matches_returned {uo : Output UValue UStore results} :
    L.MatchedBy img c l (.returned uo) = Ahead (fn.ir π) img.code
      (fun l' => ReturnOf (L.RetRel img.code c uo) ((fn.ir π).run img.code l')) l :=
  rfl

theorem Layout.matches_stuck : L.MatchedBy img c l .stuck := trivial

/-- A UIR branch, matched each way. -/
theorem Layout.matches_ite {b : Prop} [Decidable b]
    {x y : Transfer UValue UStore ULabel usig results}
    (hx : b → L.MatchedBy img c l x) (hy : ¬b → L.MatchedBy img c l y) :
    L.MatchedBy img c l (if b then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

/-- A UIR label the layout does not refine (another function's) is related to no location, so its
obligation holds. -/
theorem Layout.blockSimulation_of_start_none {label : ULabel} (h : L.start label = none) :
    L.BlockSimulation img label := by
  intro _ c args store l hrel
  have := hrel.label
  rw [h] at this
  exact nomatch this

/-- A call by name with its continuation at block `k`. -/
theorem Layout.callMatched_fn {u : CFG.Location UValue UStore ULabel usig}
    {uf : CFG.StackFrame UValue ULabel usig results} {g : Sym} {args : CFG.Values Value Reg.count}
    {m : Ram} {fr : CFG.StackFrame Value Target Target.sig Reg.count} {k : Nat}
    (hk : fr.target = .local k) (h : L.Calls img c u uf g args m k fr.guard) :
    L.CallMatched img c u uf ⟨.fn g, args, m⟩ fr := ⟨k, hk, h⟩

/-- A call of the function itself: its entry related to the UIR's callee, its returns resuming the
caller. -/
theorem Layout.calls_self {u : CFG.Location UValue UStore ULabel usig}
    {uf : CFG.StackFrame UValue ULabel usig results} {g : Sym} {args : CFG.Values Value Reg.count}
    {m : Ram} {k : Nat} {guard : Option Value} (hg : g = fn.name)
    (h : ∃ c', L.Rel img.code c' u ⟨(fn.ir π).entry, args, m⟩ ∧
      Layout.Resumes L L img.code c' c uf k guard) :
    L.Calls img c u uf g args m k guard :=
  .inl ⟨hg, h⟩

/-- A call of a function `g` that satisfies the contract of its layout `Lg` from the UIR's label
`lab` (`Layout.spec`), the UIR's callee at `lab`: its entry related to the UIR's callee in some
context `c'` of `Lg`, its returns resuming the caller. -/
theorem Layout.calls_spec {fng : LiftedFn Ram} {πg : Placement} {Ctx' : Type}
    {Lg : Layout P D fng πg Ctx'} {lab : ULabel} {u : CFG.Location UValue UStore ULabel usig}
    {uf : CFG.StackFrame UValue ULabel usig results} {g : Sym} {args : CFG.Values Value Reg.count}
    {m : Ram} {k : Nat} {guard : Option Value} (hg : Satisfies img g (Lg.spec img.code lab))
    (hu : u.label = lab)
    (h : ∃ c', Lg.Rel img.code c' u ⟨(fng.ir πg).entry, args, m⟩ ∧
      Layout.Resumes Lg L img.code c' c uf k guard) :
    L.Calls img c u uf g args m k guard := by
  refine .inr ⟨_, hg, fun uo hexec hacc => ?_⟩
  obtain ⟨c', hrel, hres⟩ := h
  obtain ⟨ul, ua, us⟩ := u
  cases hu
  obtain ⟨p, hargs, hstore, hatoms⟩ := hrel.params
  refine ⟨(c', p, uo), ⟨?_, hatoms, hrel.frame⟩, fun lo hpost => hres uo lo hpost hacc⟩
  dsimp only at hargs hstore
  rw [← hargs, ← hstore]
  exact hexec

end MatchedBy

end X86Proofs.VM
