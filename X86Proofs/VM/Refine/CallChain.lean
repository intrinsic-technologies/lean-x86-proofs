import X86Proofs.VM.Refine.XCall
import X86Proofs.VM.ReadOnlyData

/-!
# A caller's chain of runs and calls: the image's bytes, the write frame, the ABI's shape

A caller proved with `x86_block` and `x86_call` (`VM/Refine/XBlock.lean`, `XCall.lean`) carries its
atoms through its own blocks, and through a call only its frame at the continuation
(`FrameInfo.Returned.resume`) and what the callee's core says. A caller of several functions in
turn needs more at its later calls (`sha256Digest`):

- **The image's bytes** (`ReadOnlyIn`), which a call through a pointer slot reads
  (`call [rip + d]`, `Slot.LinkedAt.memLoad`). Every execution keeps them
  (`Satisfies.readOnly`):
  - `FnCore.readOnly`, `Satisfies.framed_readOnly`: a frame contract with the bytes in its core's
    `pre` and `post`, from any frame contract, the form `x86_call` takes;
  - `Thread.Keeping`, `Thread.of_ahead_readOnly`: a thread's goal as `x86_block`'s run goal, the
    bytes known in the store of the call it stops at (`Func.run_readOnly`, `JumpRun.readOnly`), so
    that the callee's `pre` has them;
  - `ReadOnlyIn.of_frame_writable`: the bytes past a run's stores into a writable region, so that a
    slot's guard reads its target.
- **The write frame since the entry** (`RamWriteFrame`), composed a run and a call at a time
  (`RamWriteFrame.trans`): `frame_stores` proves a run's from its stores and copies
  (`RamWriteFrame.memStore_of`, `RamWriteFrame.memCopy_of`), each inside a literal list of regions
  by `regions`.
- **A callee's return.** `FrameInfo.Returned.kept`: the callee-saved registers it keeps, as atoms
  (the caller's frame at its continuation states only those holding its own entry values);
  `FuncCode.Placed.pc_lt`: a return address below 4 GiB, from the code's.
- **The ABI's shape** (`AbiShape`, `VM/GprWidths.lean`). A frame contract says nothing of a
  clobbered register, so a second call's entry atoms (each argument register 64 bits wide) need the
  first callee to give the registers' widths back, as a contract with the shape does
  (`FnCore.withAbiShape`, which `x86_call` passes across a call):
  - `Satisfies.withAbiShape_of_returns`: a function of one block that returns or is stuck keeps
    the shape, from its block's step equation alone (`ReturnsWidths`, by `returns_widths hw` after
    `rw [b0_eval]`), with no certificate of the whole image (`Image.PreservesAbiShape`): how a
    registered leaf (`memcpy`, `memset`) proves its frame contract with the shape;
  - `Refine.Atom.all_of_abiShape`, `Refine.Atom.all_of_abiShape_entry`: the general-purpose
    registers a frame does not hold, as atoms of fresh 64-bit values, which `x86_block`
    substitutes.
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

/-! ## The image's bytes -/

/-- A core with the image's bytes `code` in the store at its entry (`pre`) and at its return
(`post`). -/
def FnCore.readOnly (code : CodeMap) (core : FnCore) : FnCore where
  Ctx := core.Ctx
  pre c fr args m := core.pre c fr args m ∧ ReadOnlyIn code m
  post c fr o := core.post c fr o ∧ ReadOnlyIn code o.store
  footprint := core.footprint

/-- **A frame contract keeps the image's bytes**: its core with them at its entry and its return
(`FnCore.readOnly`), from the execution the contract has (`Satisfies.readOnly`). -/
theorem Satisfies.framed_readOnly {img : Image Ram} {g : Sym} {mg : FrameInfo} {core : FnCore}
    (h : Satisfies img g (mg.withFrame img.code core)) :
    Satisfies img g (mg.withFrame img.code (core.readOnly img.code)) :=
  h.readOnly.mono id (fun _ _ _ hp => ⟨hp.core.2, hp.original, hp.frame, hp.core.1⟩)
    fun _ _ ho => ⟨ho.2.tag, ho.2.frame, ho.2.written, ho.2.core, ho.1⟩

/-- A block of `F` run from a store with the image's bytes `code` transfers with them in its store
(`Block.eval_store`); a location with no block is stuck. -/
theorem Func.run_readOnly {F : Func Ram} {code : CodeMap} {l : Loc} (h : ReadOnlyIn code l.store) :
    TransferStore (ReadOnlyIn code) (F.run code l) := by
  unfold Func.run
  split
  · exact Block.eval_store ReadOnlyIn.opsKeep _ _ _ h
  · trivial

/-- A run along the function's jumps keeps the image's bytes. -/
theorem JumpRun.readOnly {F : Func Ram} {code : CodeMap} {l l' : Loc} (hr : JumpRun F code l l')
    (h : ReadOnlyIn code l.store) : ReadOnlyIn code l'.store := by
  induction hr with
  | refl => exact h
  | jump hj _ _ ih =>
    have := Func.run_readOnly (F := F) h
    rw [hj] at this
    exact ih this

/-- `G` of a thread whose block's transfer has the image's bytes in its store (`TransferStore`):
the goal `x86_block` leaves at a call or a return for `Thread.of_ahead_readOnly`, the bytes then
known in the store of the call or the return. -/
def Thread.Keeping (img : Image Ram) (G : Thread Ram → Prop) (t : Thread Ram) : Prop :=
  TransferStore (ReadOnlyIn img.code) (t.cursor.finish (dialect img.code)) → G t

/-- **A thread's goal, keeping the image's bytes**: `G` of the thread entered at `⟨b, args, m⟩`,
whose store has the image's bytes, from a run along the function's jumps to a location where
`Thread.From` holds of its block's transfer for `Thread.Keeping img G` (`x86_block`'s run goal of a
thread's: where it stops, `hfin` and the goal `Thread.Keeping img G t'`, whose hypothesis is the
bytes in the store of the transfer). -/
theorem Thread.of_ahead_readOnly {img : Image Ram} {f : Sym} {F : Func Ram}
    (hF : img.func f = some F) {G : Thread Ram → Prop} (hG : Thread.ReachClosed img G) {b : Nat}
    {args : CFG.Values Value Reg.count} {m : Ram} {s : List (Frame Ram)} {t : Thread Ram}
    (ht : Thread.enter img f b args m s = some t) (hro : ReadOnlyIn img.code m)
    (h : Ahead F img.code (fun l' => Thread.From img f s (Thread.Keeping img G) l'
      (F.run img.code l')) ⟨b, args, m⟩) : G t := by
  obtain ⟨l', hr, he⟩ := h
  obtain ⟨t', ht', hreach⟩ := hr.reaches hF ht
  have hfin := Thread.finish_of_enter hF ht'
  refine hG _ _ hreach (he t' ht' hfin ?_)
  rw [hfin]
  exact Func.run_readOnly (hr.readOnly hro)

/-- **The image's bytes past a run's stores into a writable region**: a store whose write frame
since `m₀` lies inside a writable region (which misses every byte of the code) keeps them. -/
theorem ReadOnlyIn.of_frame_writable {code : CodeMap} {m₀ m m' : Ram} {a : BitVec 64} {len : Nat}
    (h : ReadOnlyIn code m₀) (hf : Refine.RamWriteFrame m₀ m [⟨a.toNat, len⟩])
    (hw : Refine.Writable code m' a len) : ReadOnlyIn code m := by
  intro x hx
  have hl := hw.readable.low
  have hxl := x.1.isLt
  rw [hf.outside x.1 ⟨by omega, fun r hr => ?_⟩]
  · exact h x hx
  rcases List.mem_singleton.1 hr with rfl
  show x.1.toNat + 1 ≤ a.toNat ∨ a.toNat + len ≤ x.1.toNat
  by_cases h1 : x.1.toNat + 1 ≤ a.toNat
  · exact .inl h1
  by_cases h2 : a.toNat + len ≤ x.1.toNat
  · exact .inr h2
  exfalso
  refine hw.notCode x hx (x.1.toNat - a.toNat) (by omega) (BitVec.eq_of_toNat_eq ?_)
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := x.1.toNat - a.toNat) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- A store inside the regions keeps a frame (`RamWriteFrame.memStore`, the region first, for
`frame_stores`). -/
theorem RamWriteFrame.memStore_of {o m : Ram} {regions : List Prelude.MemoryRegion} {a : BitVec 64}
    {n : Nat} {v : BitVec n} (hin : Refine.InRegions regions a (n / 8))
    (h : Refine.RamWriteFrame o m regions) : Refine.RamWriteFrame o (memStore m a v) regions :=
  h.memStore v hin

/-- A copy inside the regions keeps a frame (`RamWriteFrame.memCopy`, the region first, for
`frame_stores`). -/
theorem RamWriteFrame.memCopy_of {o m : Ram} {regions : List Prelude.MemoryRegion}
    {dst src : BitVec 64} {n : Nat} (hin : Refine.InRegions regions dst n)
    (h : Refine.RamWriteFrame o m regions) : Refine.RamWriteFrame o (memCopy m dst src n) regions :=
  h.memCopy src hin

/-- `frame_stores` closes `RamWriteFrame o m regions` for `m` a chain of stores and copies on `o`
(a run's store, as `x86_block` leaves it), each inside the literal `regions` by `regions`. -/
macro "frame_stores" : tactic =>
  `(tactic| repeat (first
    | (with_reducible refine X86Proofs.VM.RamWriteFrame.memStore_of ?_ ?_; · regions)
    | (with_reducible refine X86Proofs.VM.RamWriteFrame.memCopy_of ?_ ?_; · regions)
    | with_reducible exact X86Proofs.Refine.RamWriteFrame.refl _ _))

/-- **The callee-saved registers a callee keeps**: R12–R15 at the return of a callee that preserves
them are its activation's entry values (`FrameInfo.doneAtoms`), as atoms: what the caller's frame at
its continuation does not state when they hold none of its own entry values. -/
theorem FrameInfo.Returned.kept {mg : FrameInfo} {code : CodeMap} {core : FnCore} {fr' : Activation}
    {c : core.Ctx} {o : CFG.Output Value Ram Reg.count} (hr : mg.Returned code core fr' c o)
    (hp : ∀ r ∈ ([12, 13, 14, 15] : List (Fin Reg.count)), r ∈ mg.preserved) :
    Refine.Atom.All code o.values o.store
      [.gpr 12 fr'.r12, .gpr 13 fr'.r13, .gpr 14 fr'.r14, .gpr 15 fr'.r15] := by
  obtain ⟨-, -, hpres, -⟩ := FrameInfo.doneAtoms_iff.1 hr.frame
  exact ⟨hpres 12 (hp 12 (by decide)), hpres 13 (hp 13 (by decide)), hpres 14 (hp 14 (by decide)),
    hpres 15 (hp 15 (by decide)), trivial⟩

/-- **A return address below 4 GiB**: instruction `j` of code placed in a code map whose addresses
are below 4 GiB (a call's return address, `hb` its first byte, by `kernel_rfl`). -/
theorem FuncCode.Placed.pc_lt {fc : FuncCode} {π : Placement} {code : CodeMap}
    (hp : fc.Placed π code) (hlow : ∀ x ∈ code, x.1.toNat < 2 ^ 32) {j : Nat} {b : UInt8}
    (hb : ((fc.fill π).drop (fc.offsets.get j)).take 1 = [b]) : (π.pc fc j).toNat < 2 ^ 32 := by
  have := hlow _ (hp.instr_bytes (bytes := [b]) hb _ (mem_codeRange _ [b] 0 (by simp)))
  simpa using this

/-! ## The ABI's shape -/

/-- A transfer that returns values with `AbiShape`, or is stuck: the transfer of a block that
calls nothing and jumps nowhere, and keeps the shape. -/
def ReturnsWidths : CFG.Transfer Value Ram Target Target.sig Reg.count → Prop
  | .returned o => AbiShape o.values
  | .stuck => True
  | _ => False

/-- A transfer chosen by a condition returns with the shape if both choices do. -/
theorem returnsWidths_ite {c : Prop} [Decidable c]
    {a b : CFG.Transfer Value Ram Target Target.sig Reg.count}
    (ha : ReturnsWidths a) (hb : ReturnsWidths b) : ReturnsWidths (if c then a else b) := by
  split
  · exact ha
  · exact hb

/-- A transfer chosen by a condition it depends on returns with the shape if both choices do. -/
theorem returnsWidths_dite {c : Prop} [Decidable c]
    {a : c → CFG.Transfer Value Ram Target Target.sig Reg.count}
    {b : ¬c → CFG.Transfer Value Ram Target Target.sig Reg.count}
    (ha : ∀ h, ReturnsWidths (a h)) (hb : ∀ h, ReturnsWidths (b h)) :
    ReturnsWidths (if h : c then a h else b h) := by
  split
  · exact ha _
  · exact hb _

/-- **A function of one block that returns keeps the shape.** A function `f` whose entry block
`body`, run from arguments with `AbiShape`, returns values with it or is stuck (`ReturnsWidths`),
satisfies any contract `S` it satisfies with it (`FnSpec.withAbiShape`): its execution is that one
block's return. No certificate of the image's other functions is needed
(`Satisfies.withAbiShape`'s `Image.PreservesAbiShape`). -/
theorem Satisfies.withAbiShape_of_returns {img : Image Ram} {f : Sym} {S : FnSpec Ram}
    {F : Func Ram} (h : Satisfies img f S) (hF : img.func f = some F) {body : Body Ram}
    (hb : F.blocks F.entry = some body)
    (hw : ∀ args m, AbiShape args → ReturnsWidths (body.eval (dialect img.code) args m)) :
    Satisfies img f S.withAbiShape := by
  rintro c args m ⟨hp, hwa⟩
  obtain ⟨t, o, he, hx, ho⟩ := h c args m hp
  refine ⟨t, o, he, hx, ho, ?_⟩
  obtain ⟨F', body', hF', hb', rfl⟩ := Thread.enterFn_eq_some he
  rw [hF] at hF'
  cases hF'
  rw [hb] at hb'
  cases hb'
  have hstep := Thread.blockStep_enter (img := img) (f := f) (b := F.entry) (args := args) (m := m)
    (stack := []) (body := body) hF
  have hr := hw args m hwa
  revert hstep hr
  generalize body.eval (dialect img.code) args m = tr
  intro hstep hr
  cases hx with
  | done hs =>
    rw [hstep] at hs
    cases tr with
    | returned o' =>
      simp only [Thread.transfer_returned, Thread.ret_nil] at hs
      cases hs
      exact hr
    | stuck => simp only [Thread.transfer_stuck] at hs; cases hs
    | jump _ => exact hr.elim
    | call _ _ => exact hr.elim
  | next hs _ =>
    rw [hstep] at hs
    cases tr with
    | returned o' => simp only [Thread.transfer_returned, Thread.ret_nil] at hs; cases hs
    | stuck => simp only [Thread.transfer_stuck] at hs; cases hs
    | jump _ => exact hr.elim
    | call _ _ => exact hr.elim

/-- A value of 64 bits is its bits at 64. -/
theorem Value.eq_of_width {v : Value} (h : v.width = 64) : v = ⟨64, v.get 64⟩ := by
  obtain ⟨w, b⟩ := v
  dsimp only at h
  subst h
  simp only [Value.get, BitVec.setWidth_eq]

/-- **The registers a frame does not hold, as atoms**: with `AbiShape`, RAX, RCX, RDX, RSI, RDI and
R8–R11 are 64-bit values, so atoms of fresh ones (`x86_block` substitutes them, and a later call's
registers are then literals of 64 bits). -/
theorem Refine.Atom.all_of_abiShape {code : CodeMap} {args : CFG.Values Value Reg.count}
    {mem : Ram} (h : AbiShape args) :
    ∃ x0 x1 x2 x6 x7 x8 x9 x10 x11 : BitVec 64, Refine.Atom.All code args mem
      [.gpr 0 x0, .gpr 1 x1, .gpr 2 x2, .gpr 6 x6, .gpr 7 x7, .gpr 8 x8, .gpr 9 x9, .gpr 10 x10,
        .gpr 11 x11] :=
  ⟨_, _, _, _, _, _, _, _, _, Value.eq_of_width (h.gpr 0 (by decide) (by decide)),
    Value.eq_of_width (h.gpr 1 (by decide) (by decide)),
    Value.eq_of_width (h.gpr 2 (by decide) (by decide)),
    Value.eq_of_width (h.gpr 6 (by decide) (by decide)),
    Value.eq_of_width (h.gpr 7 (by decide) (by decide)),
    Value.eq_of_width (h.gpr 8 (by decide) (by decide)),
    Value.eq_of_width (h.gpr 9 (by decide) (by decide)),
    Value.eq_of_width (h.gpr 10 (by decide) (by decide)),
    Value.eq_of_width (h.gpr 11 (by decide) (by decide)), trivial⟩

/-- **The registers a function's entry atoms leave out, as atoms**: with `AbiShape`, RAX, R10 and
R11 are 64-bit values (`FrameInfo.entryAtoms` states the others), as atoms of fresh ones. -/
theorem Refine.Atom.all_of_abiShape_entry {code : CodeMap} {args : CFG.Values Value Reg.count}
    {mem : Ram} (h : AbiShape args) :
    ∃ x0 x10 x11 : BitVec 64, Refine.Atom.All code args mem [.gpr 0 x0, .gpr 10 x10, .gpr 11 x11] :=
  ⟨_, _, _, Value.eq_of_width (h.gpr 0 (by decide) (by decide)),
    Value.eq_of_width (h.gpr 10 (by decide) (by decide)),
    Value.eq_of_width (h.gpr 11 (by decide) (by decide)), trivial⟩

namespace Widths

open Lean Meta Elab Tactic

/-- A proof of `ReturnsWidths t` for a step equation's right side `t`: through its `let`s, a
`returnsWidths_ite` or `returnsWidths_dite` at each condition, `True` when stuck, `argsProof` of a
return's values (`transfer_widths`'s, `n` the register count of `hw : AbiShape v`); a jump or a call
fails. -/
partial def returnsProof (n hw v : Expr) (used : IO.Ref Bool) (t : Expr) : MetaM Expr := do
  let t := zetaHead t
  if t.isAppOfArity ``ite 5 then
    return mkAppN (mkConst ``returnsWidths_ite)
      #[t.getArg! 1, t.getArg! 2, t.getArg! 3, t.getArg! 4,
        ← returnsProof n hw v used (t.getArg! 3), ← returnsProof n hw v used (t.getArg! 4)]
  if t.isAppOfArity ``dite 5 then
    let c := t.getArg! 1
    let a := t.getArg! 3
    let b := t.getArg! 4
    let pa ← withLocalDeclD `h c fun h => do
      mkLambdaFVars #[h] (← returnsProof n hw v used (a.beta #[h]))
    let pb ← withLocalDeclD `h (mkNot c) fun h => do
      mkLambdaFVars #[h] (← returnsProof n hw v used (b.beta #[h]))
    return mkAppN (mkConst ``returnsWidths_dite) #[c, t.getArg! 2, a, b, pa, pb]
  if t.isAppOfArity ``Transfer.stuck 5 then return mkConst ``True.intro
  if t.isAppOfArity ``Transfer.returned 6 then
    let o ← whnfR (t.getArg! 5)
    if o.isAppOfArity ``Output.mk 6 then return ← argsProof n hw v used (o.getArg! 3)
  let t' ← whnfR t
  if t' != t then return ← returnsProof n hw v used t'
  throwError "returns_widths: a transfer that does not return:{indentExpr t}"

end Widths

open Lean Meta Elab Tactic in
/-- `returns_widths hw` closes `ReturnsWidths t`, `t` a step equation's right side (after
`rw [b<k>_eval]`) and `hw : AbiShape v` for the block's arguments `v`: each condition split, each
register of the shape of each return a value literal of its width or one of `v`'s, as
`transfer_widths` builds them. -/
elab "returns_widths " hw:term : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  let_expr ReturnsWidths t := ty
    | throwError "returns_widths: the goal is not `ReturnsWidths _`:{indentExpr ty}"
  let hw ← elabTerm hw none
  let hwTy ← instantiateMVars (← inferType hw)
  let_expr AbiShape n v := hwTy | throwError "returns_widths: {hw} is not `AbiShape _`"
  let used ← IO.mkRef false
  let pf ← Widths.returnsProof n hw v used t
  goal.assign (if ← used.get then pf else mkApp4 (mkConst ``Widths.withHyp) ty hwTy hw pf)
  replaceMainGoal []

end X86Proofs.VM
