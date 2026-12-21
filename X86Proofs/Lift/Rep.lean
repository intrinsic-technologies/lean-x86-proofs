import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Eval
import X86Proofs.Lift.Lemma.Rep
import X86Proofs.Instructions.Movs.RepIter
import X86Proofs.Instructions.Movs.Triple
import X86Proofs.Instructions.Movs.Generated.Rep.Step
import X86Proofs.Instructions.Stos.Generated.Rep.Step

/-!
# `rep` string instructions in the lifted IR

`rep movsb`, `rep movsd`, `rep movsq`, `rep stosb` and `rep stosq` are instructions of a block like
any other, whose operations are the library's whole-loop effects
(`repMovsbEffect`, `repMovsdEffect`, `repMovsqEffect`, `repStosbEffect`, `repStosqEffect`): RSI, RDI
and RCX after the loop as outputs, and one `exec` whose store is the loop's one write. What lifting them needs
beyond any instruction's:

- **The run** (`rep_movsb_runs`, …: `RunsEffect`): the instruction takes as many machine steps as
  RCX says, each at its own address, so its `InstrSpec` is a run rather than a step
  (`EffectFootprint.toInstrSpecOfRuns`). From the library's whole-loop theorems (`rep_movsb_steps`,
  …, which need the stride binding to answer 1, `Prelude.UnitStringStride`), each step from the
  loop's invariant, or with RCX zero one step that reads and writes nothing (`rep_movsb_zero`, …),
  by `RunsEffect.of_rep`.
- **The precondition** (`RepPre p (RepMovsbPre p)`, …): the library's for the whole loop, or RCX
  zero, so that an instruction with nothing to move (a copy whose byte head leaves no quadword)
  runs whatever DF and the pointers are. The library's is the step equation's guard with no code
  (`RepMovsbPre.iff`, …), so it is carried over from the instruction state by `RepMovsOk.of_stateOf`
  and `RepStosOk.of_stateOf`.
- **Step equations** (`repMovsbEffect_exec`, …, `@[cfg_eval ↓]`): the guard is RCX zero or a
  condition on the store (`RepMovsOk`, `RepStosOk`, `Lift/IR.lean`: DF clear, the source readable,
  the destination writable and apart from the source and the code), and the store after it
  the source's bytes copied to the destination (`memCopy`) or RAX's low bytes repeated there
  (`memFill`), whose lengths are arguments of their own, so that `cfg_eval` writes them as
  expressions of the block's arguments (a `memStore` of a `memLoad` has its width in a type).

`movsb` with no `rep` is one instruction like any other: its precondition `MovsbPre`, carried over
by `MovsbPre.of_stateOf`, and its step equation `movsbEffect_exec`, its guard `MovsbOk`. On any
machine with a data model its effect is the library's `movsEffect 8 p 1` (`movsEffect_footprintOf`,
`DataMovsPre.of_stateOf`).

On a machine that runs a `rep` string instruction one iteration a step (a LinuxUser process), the
instruction is a block with a back edge to itself, its step `repStosStepEffect` or
`repMovsStepEffect` (RCX zero, or one iteration) and a branch on the RCX it leaves (`nonzeroOp`,
`repStosStepEffect_rip`); the section "One iteration per step" below.
-/

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

/-- `memCopy`'s implementation, with its equation: an `opaque` constant, which neither the
elaborator nor the kernel unfolds (as Mathlib's `irreducible_def`). Compiled code runs its value.
Only this module names it. -/
opaque memCopyImpl : {f : Ram → BitVec 64 → BitVec 64 → Nat → Ram //
    f = fun mem dst src len => memStore mem dst (memLoad mem src (8 * len))} :=
  ⟨_, rfl⟩

/-- Memory `mem` with the `len` bytes at `src` copied to `dst` (`rep movs`' write). Opaque, to the
kernel too (section "Copies and fills, byte by byte" below). -/
@[irreducible] def memCopy (mem : Ram) (dst src : BitVec 64) (len : Nat) : Ram :=
  memCopyImpl.1 mem dst src len

/-- `memCopyImpl`'s equation, which only this module uses: what the lemmas below are proved from. -/
theorem memCopyImpl_eq (mem : Ram) (dst src : BitVec 64) (len : Nat) :
    memCopyImpl.1 mem dst src len = memStore mem dst (memLoad mem src (8 * len)) := by
  rw [memCopyImpl.2]

/-- `memFill`'s implementation, with its equation: an `opaque` constant, as `memCopyImpl`. -/
opaque memFillImpl : {f : (w : Nat) → Ram → BitVec 64 → BitVec w → Nat → Ram //
    f = fun _ mem dst v count => memStore mem dst (v.replicate count)} :=
  ⟨_, rfl⟩

/-- Memory `mem` with `v` stored `count` times from `dst` on (`rep stos`' write). Opaque, to the
kernel too (section "Copies and fills, byte by byte" below). -/
@[irreducible] def memFill {w : Nat} (mem : Ram) (dst : BitVec 64) (v : BitVec w) (count : Nat) :
    Ram :=
  memFillImpl.1 w mem dst v count

/-- `memFillImpl`'s equation, which only this module uses. -/
theorem memFillImpl_eq {w : Nat} (mem : Ram) (dst : BitVec 64) (v : BitVec w) (count : Nat) :
    memFillImpl.1 w mem dst v count = memStore mem dst (v.replicate count) := by
  rw [memFillImpl.2]

/-! ### Copies and fills, byte by byte

`memCopy` and `memFill` are opaque: each is an `@[irreducible]` definition of an `opaque` constant
(`memCopyImpl`, `memFillImpl`) whose value the kernel never unfolds, so that neither the
elaborator nor the kernel computes a copy or a fill. No module but this one unfolds them or names
their implementations: a proof about a copy or a fill uses the
lemmas here. Unfolded, a copy would be one store of a value as wide as the bytes it copies
(`memLoad mem src (8 * len)`), and a `rfl`, `decide` or `simp`, or the kernel checking one, would
compute with that value. Each byte of the result is the source's or the fill's inside the
destination (`memCopy_getElem?_inside`, `memFill_getElem?_inside`, `memFill_getElem?_of_lt`) and
the memory's outside it
(`memCopy_getElem?_outside`, `memFill_getElem?_outside`, `…_of_bytes`); no byte goes missing
(`memCopy_isSome`, `memFill_isSome`); a load apart from the destination reads what it did before
(`memLoad_memCopy_of_rangeApart`, `memLoad_memFill_of_rangeApart`, which `x86_refine` reads loads
through a copy or a fill by). What else holds of any store (a write frame, a window apart from it)
holds of a copy or a fill by its store form (`memCopy_eq_memStore`, `memFill_eq_memStore`). -/

/-- A copy is the store of the `len` bytes at `src` as one value, for what holds of any store. -/
theorem memCopy_eq_memStore (mem : Ram) (dst src : BitVec 64) (len : Nat) :
    memCopy mem dst src len = memStore mem dst (memLoad mem src (8 * len)) := by
  rw [memCopy, memCopyImpl_eq]

/-- A fill is the store of `count` copies of `v` as one value, for what holds of any store. -/
theorem memFill_eq_memStore {w : Nat} (mem : Ram) (dst : BitVec 64) (v : BitVec w)
    (count : Nat) : memFill mem dst v count = memStore mem dst (v.replicate count) := by
  rw [memFill, memFillImpl_eq]

/-- Inside the destination, a copy's byte is the source's, as it was before the copy. -/
theorem memCopy_getElem?_inside (mem : Ram) (dst src : BitVec 64) {n i : Nat} (hn : n ≤ 2 ^ 64)
    (hi : i < n) :
    (memCopy mem dst src n)[dst + BitVec.ofNat 64 i]? =
      some (memByte mem (src + BitVec.ofNat 64 i)) := by
  rw [memCopy_eq_memStore, memStore_getElem?_self_of_le _ _ _ (by omega) i (by omega),
    storedByte_memLoad _ _ _ (by omega)]

/-- Outside the destination, a copy leaves the memory as it was. -/
theorem memCopy_getElem?_outside (mem : Ram) (dst src : BitVec 64) {n : Nat} (x : BitVec 64)
    (hx : ∀ i < n, dst + BitVec.ofNat 64 i ≠ x) : (memCopy mem dst src n)[x]? = mem[x]? := by
  rw [memCopy_eq_memStore, memStore_getElem?_of_ne]
  intro i hi
  exact hx i (by omega)

/-- Inside the destination (the `w * n / 8` bytes it writes), a fill's byte `i` is byte `i` of
`n` copies of `v`. -/
theorem memFill_getElem?_of_lt {w : Nat} (mem : Ram) (dst : BitVec 64) (v : BitVec w)
    {n i : Nat} (hn : w * n / 8 ≤ 2 ^ 64) (hi : i < w * n / 8) :
    (memFill mem dst v n)[dst + BitVec.ofNat 64 i]? = some (storedByte (v.replicate n) i) := by
  rw [memFill_eq_memStore, memStore_getElem?_self_of_le _ _ _ hn i hi]

/-- Inside the destination, a byte fill's byte is the byte. -/
theorem memFill_getElem?_inside (mem : Ram) (dst : BitVec 64) (c : BitVec 8) {n i : Nat}
    (hn : n ≤ 2 ^ 64) (hi : i < n) :
    (memFill mem dst c n)[dst + BitVec.ofNat 64 i]? = some (UInt8.ofBitVec c) := by
  rw [memFill_getElem?_of_lt _ _ _ (by omega) (by omega),
    storedByte_replicate c (by decide) n i (by omega), show i % (8 / 8) = 0 by omega]
  apply congrArg some
  apply UInt8.toNat_inj.mp
  have := c.isLt
  simp only [storedByte, Nat.mul_zero, Nat.shiftRight_zero, UInt8.toNat_ofNat',
    UInt8.toNat_ofBitVec]
  omega

/-- Outside the destination, the `w * n / 8` bytes a fill of `n` copies of `v` writes, a fill
leaves the memory as it was. -/
theorem memFill_getElem?_outside {w : Nat} (mem : Ram) (dst : BitVec 64) (v : BitVec w) {n : Nat}
    (x : BitVec 64) (hx : ∀ i < w * n / 8, dst + BitVec.ofNat 64 i ≠ x) :
    (memFill mem dst v n)[x]? = mem[x]? := by
  rw [memFill_eq_memStore, memStore_getElem?_of_ne]
  exact hx

/-- Outside the destination, a fill of a value of whole bytes leaves the memory as it was. -/
theorem memFill_getElem?_outside_of_bytes {w : Nat} (hw : w % 8 = 0) (mem : Ram)
    (dst : BitVec 64) (v : BitVec w) {n : Nat} (x : BitVec 64)
    (hx : ∀ i < w / 8 * n, dst + BitVec.ofNat 64 i ≠ x) :
    (memFill mem dst v n)[x]? = mem[x]? := by
  obtain ⟨k, rfl⟩ : ∃ k, w = 8 * k := ⟨w / 8, by omega⟩
  rw [memFill_getElem?_outside]
  intro i hi
  rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)] at hi
  exact hx i (by rw [Nat.mul_div_cancel_left _ (by decide)]; exact hi)

/-- A load apart from a copy's destination reads what it did before the copy (what `x86_refine`
reads a load through a copy by). -/
theorem memLoad_memCopy_of_rangeApart (mem : Ram) (dst src b : BitVec 64) (len k : Nat)
    (h : RangeApart dst len b (k / 8)) :
    memLoad (memCopy mem dst src len) b k = memLoad mem b k := by
  rw [memCopy_eq_memStore]
  exact memLoad_memStore_of_rangeApart mem dst b _ k
    (by rwa [Nat.mul_div_cancel_left len (by decide : 0 < 8)])

/-- A load apart from a fill's destination (the `w * count / 8` bytes it writes) reads what it did
before the fill (what `x86_refine` reads a load through a fill by). -/
theorem memLoad_memFill_of_rangeApart {w : Nat} (mem : Ram) (dst : BitVec 64) (v : BitVec w)
    (count : Nat) (b : BitVec 64) (k : Nat) (h : RangeApart dst (w * count / 8) b (k / 8)) :
    memLoad (memFill mem dst v count) b k = memLoad mem b k := by
  rw [memFill_eq_memStore]
  exact memLoad_memStore_of_rangeApart mem dst b _ k h

/-- A copy keeps every byte of RAM present. -/
theorem memCopy_isSome (mem : Ram) (dst src : BitVec 64) (n : Nat) (x : BitVec 64)
    (h : (mem[x]?).isSome) : ((memCopy mem dst src n)[x]?).isSome := by
  rw [memCopy_eq_memStore]
  exact memStore_isSome _ _ _ x h

/-- A fill keeps every byte of RAM present. -/
theorem memFill_isSome {w : Nat} (mem : Ram) (dst : BitVec 64) (v : BitVec w) (n : Nat)
    (x : BitVec 64) (h : (mem[x]?).isSome) : ((memFill mem dst v n)[x]?).isSome := by
  rw [memFill_eq_memStore]
  exact memStore_isSome _ _ _ x h

/-! ### The library's preconditions as the guards -/

section Pre

variable {p : BitVec 64} (t : RamState)

/-- `rep movsb`'s whole-loop precondition is `RepMovsOk` of bytes with no code. -/
theorem RepMovsbPre.iff : RepMovsbPre p t ↔ t.RIP = p ∧ RepMovsOk [] t.external
    ((Operand.df : Operand 1).read t) (rsi.read t) (rdi.read t) (rcx.read t) 1 p 2 :=
  ⟨fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i, nofun⟩,
    fun ⟨a, b, c, d, e, f, g, h, i, _⟩ => ⟨a, b, c, d, e, f, g, h, i⟩⟩

/-- `rep movsd`'s whole-loop precondition is `RepMovsOk` of doublewords with no code. -/
theorem RepMovsdPre.iff : RepMovsdPre p t ↔ t.RIP = p ∧ RepMovsOk [] t.external
    ((Operand.df : Operand 1).read t) (rsi.read t) (rdi.read t) (rcx.read t) 4 p 2 :=
  ⟨fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i, nofun⟩,
    fun ⟨a, b, c, d, e, f, g, h, i, _⟩ => ⟨a, b, c, d, e, f, g, h, i⟩⟩

/-- `rep movsq`'s whole-loop precondition is `RepMovsOk` of quadwords with no code. -/
theorem RepMovsqPre.iff : RepMovsqPre p t ↔ t.RIP = p ∧ RepMovsOk [] t.external
    ((Operand.df : Operand 1).read t) (rsi.read t) (rdi.read t) (rcx.read t) 8 p 3 :=
  ⟨fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i, nofun⟩,
    fun ⟨a, b, c, d, e, f, g, h, i, _⟩ => ⟨a, b, c, d, e, f, g, h, i⟩⟩

/-- `rep stosb`'s whole-loop precondition is `RepStosOk` of bytes with no code. -/
theorem RepStosbPre.iff : RepStosbPre p t ↔ t.RIP = p ∧ RepStosOk [] t.external
    ((Operand.df : Operand 1).read t) (rdi.read t) (rcx.read t) 1 p 2 :=
  ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f, nofun⟩,
    fun ⟨a, b, c, d, e, f, _⟩ => ⟨a, b, c, d, e, f⟩⟩

/-- `rep stosw`'s whole-loop precondition is `RepStosOk` of words with no code. -/
theorem RepStoswPre.iff : RepStoswPre p t ↔ t.RIP = p ∧ RepStosOk [] t.external
    ((Operand.df : Operand 1).read t) (rdi.read t) (rcx.read t) 2 p 3 :=
  ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f, nofun⟩,
    fun ⟨a, b, c, d, e, f, _⟩ => ⟨a, b, c, d, e, f⟩⟩

/-- `rep stosd`'s whole-loop precondition is `RepStosOk` of doublewords with no code. -/
theorem RepStosdPre.iff : RepStosdPre p t ↔ t.RIP = p ∧ RepStosOk [] t.external
    ((Operand.df : Operand 1).read t) (rdi.read t) (rcx.read t) 4 p 2 :=
  ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f, nofun⟩,
    fun ⟨a, b, c, d, e, f, _⟩ => ⟨a, b, c, d, e, f⟩⟩

/-- `rep stosq`'s whole-loop precondition is `RepStosOk` of quadwords with no code. -/
theorem RepStosqPre.iff : RepStosqPre p t ↔ t.RIP = p ∧ RepStosOk [] t.external
    ((Operand.df : Operand 1).read t) (rdi.read t) (rcx.read t) 8 p 3 :=
  ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f, nofun⟩,
    fun ⟨a, b, c, d, e, f, _⟩ => ⟨a, b, c, d, e, f⟩⟩

end Pre

/-! ### Runs -/

section Runs

variable [inst : Bindings] (hstride : Prelude.UnitStringStride inst) (p : BitVec 64)
include hstride

/-- `rep movsb`'s run: one step with RCX zero, else its loop's (`rep_movsb_steps`). -/
theorem rep_movsb_runs :
    RunsEffect (RepPre p (RepMovsbPre p)) (codeRange p [0xF3, 0xA4]) (repMovsbEffect p) :=
  .of_rep (inv := fun c s => RepMovsbLoop s c) rep_movsb_zero (rep_movsb_steps hstride p)
    (fun _ h => h.rip)
    (fun _ h hcode hpre hc => ⟨h.midRep, hpre.df, hpre.rip ▸ hcode.bytesAt,
      hpre.rip ▸ hcode.low (by simp) (by simp), hc, hpre.srcLow, hpre.dstLow,
      hpre.srcMem, hpre.dstMem, hpre.disjoint, hpre.dstTables, hpre.rip ▸ hpre.dstCode⟩)
    (fun c _ h => h.step hstride c.succ_pos) (fun _ _ h => h.next)
    (fun _ _ h => RepMovsbLoop.rip_next h) (by decide)

/-- `rep movsd`'s run: one step with RCX zero, else its loop's (`rep_movsd_steps`). -/
theorem rep_movsd_runs :
    RunsEffect (RepPre p (RepMovsdPre p)) (codeRange p [0xF3, 0xA5]) (repMovsdEffect p) :=
  .of_rep (inv := fun c s => RepMovsdLoop s c) rep_movsd_zero (rep_movsd_steps hstride p)
    (fun _ h => h.rip)
    (fun _ h hcode hpre hc => ⟨h.midRep, hpre.df, hpre.rip ▸ hcode.bytesAt,
      hpre.rip ▸ hcode.low (by simp) (by simp), hc, hpre.srcLow, hpre.dstLow,
      hpre.srcMem, hpre.dstMem, hpre.disjoint, hpre.dstTables, hpre.rip ▸ hpre.dstCode⟩)
    (fun c _ h => h.step hstride c.succ_pos) (fun _ _ h => h.next)
    (fun _ _ h => RepMovsdLoop.rip_next h) (by decide)

/-- `rep movsq`'s run: one step with RCX zero, else its loop's (`rep_movsq_steps`). -/
theorem rep_movsq_runs (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) :
    RunsEffect (RepPre p (RepMovsqPre p)) (codeRange p [0xF3, rex, 0xA5]) (repMovsqEffect p) :=
  .of_rep (inv := fun c s => ReadyRepLoop rex s c) (rep_movsq_zero hrex)
    (rep_movsq_steps hstride p rex hrex) (fun _ h => h.rip)
    (fun _ h hcode hpre hc => ⟨h.midRep, hpre.df, hpre.rip ▸ hcode.bytesAt,
      hpre.rip ▸ hcode.low (by simp) (by simp), hc, hpre.srcLow, hpre.dstLow,
      hpre.srcMem, hpre.dstMem, hpre.disjoint, hpre.dstTables, hpre.rip ▸ hpre.dstCode⟩)
    (fun c _ h => h.step hstride hrex c.succ_pos) (fun _ _ h => h.next)
    (fun _ _ h => ReadyRepLoop.rip_next h) (by simp)

/-- `rep stosb`'s run: one step with RCX zero, else its loop's (`rep_stosb_steps`). -/
theorem rep_stosb_runs :
    RunsEffect (RepPre p (RepStosbPre p)) (codeRange p [0xF3, 0xAA]) (repStosbEffect p) :=
  .of_rep (inv := fun c s => RepStosbLoop s c) rep_stosb_zero (rep_stosb_steps hstride p)
    (fun _ h => h.rip)
    (fun _ h hcode hpre hc => ⟨h.midRep, hpre.df, hpre.rip ▸ hcode.bytesAt,
      hpre.rip ▸ hcode.low (by simp) (by simp), hc, hpre.dstLow, hpre.dstMem,
      hpre.dstTables, hpre.rip ▸ hpre.dstCode⟩)
    (fun c _ h => h.step hstride c.succ_pos) (fun _ _ h => h.next)
    (fun _ _ h => RepStosbLoop.rip_next h) (by decide)

/-- `rep stosw`'s run (`F3 66 AB`): one step with RCX zero, else its loop's (`rep_stosw_steps`). -/
theorem rep_stosw_runs :
    RunsEffect (RepPre p (RepStoswPre p)) (codeRange p [0xF3, 0x66, 0xAB]) (repStoswEffect p) :=
  .of_rep (inv := fun c s => RepStoswLoop s c) rep_stosw_zero (rep_stosw_steps hstride p)
    (fun _ h => h.rip)
    (fun _ h hcode hpre hc => ⟨h.midRep, hpre.df, hpre.rip ▸ hcode.bytesAt,
      hpre.rip ▸ hcode.low (by simp) (by simp), hc, hpre.dstLow, hpre.dstMem,
      hpre.dstTables, hpre.rip ▸ hpre.dstCode⟩)
    (fun c _ h => h.step hstride c.succ_pos) (fun _ _ h => h.next)
    (fun _ _ h => RepStoswLoop.rip_next h) (by decide)

/-- `rep stosw`'s run (`66 F3 AB`): one step with RCX zero, else its loop's
(`rep_stosw_66_steps`). -/
theorem rep_stosw_66_runs :
    RunsEffect (RepPre p (RepStoswPre p)) (codeRange p [0x66, 0xF3, 0xAB]) (repStoswEffect p) :=
  .of_rep (inv := fun c s => RepStosw66Loop s c) rep_stosw_66_zero (rep_stosw_66_steps hstride p)
    (fun _ h => h.rip)
    (fun _ h hcode hpre hc => ⟨h.midRep, hpre.df, hpre.rip ▸ hcode.bytesAt,
      hpre.rip ▸ hcode.low (by simp) (by simp), hc, hpre.dstLow, hpre.dstMem,
      hpre.dstTables, hpre.rip ▸ hpre.dstCode⟩)
    (fun c _ h => h.step hstride c.succ_pos) (fun _ _ h => h.next)
    (fun _ _ h => RepStosw66Loop.rip_next h) (by decide)

/-- `rep stosd`'s run: one step with RCX zero, else its loop's (`rep_stosd_steps`). -/
theorem rep_stosd_runs :
    RunsEffect (RepPre p (RepStosdPre p)) (codeRange p [0xF3, 0xAB]) (repStosdEffect p) :=
  .of_rep (inv := fun c s => RepStosdLoop s c) rep_stosd_zero (rep_stosd_steps hstride p)
    (fun _ h => h.rip)
    (fun _ h hcode hpre hc => ⟨h.midRep, hpre.df, hpre.rip ▸ hcode.bytesAt,
      hpre.rip ▸ hcode.low (by simp) (by simp), hc, hpre.dstLow, hpre.dstMem,
      hpre.dstTables, hpre.rip ▸ hpre.dstCode⟩)
    (fun c _ h => h.step hstride c.succ_pos) (fun _ _ h => h.next)
    (fun _ _ h => RepStosdLoop.rip_next h) (by decide)

/-- `rep stosq`'s run: one step with RCX zero, else its loop's (`rep_stosq_steps`). -/
theorem rep_stosq_runs (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) :
    RunsEffect (RepPre p (RepStosqPre p)) (codeRange p [0xF3, rex, 0xAB]) (repStosqEffect p) :=
  .of_rep (inv := fun c s => RepStosqLoop rex s c) (rep_stosq_zero hrex)
    (rep_stosq_steps hstride p rex hrex) (fun _ h => h.rip)
    (fun _ h hcode hpre hc => ⟨h.midRep, hpre.df, hpre.rip ▸ hcode.bytesAt,
      hpre.rip ▸ hcode.low (by simp) (by simp), hc, hpre.dstLow, hpre.dstMem,
      hpre.dstTables, hpre.rip ▸ hpre.dstCode⟩)
    (fun c _ h => h.step hstride hrex c.succ_pos) (fun _ _ h => h.next)
    (fun _ _ h => RepStosqLoop.rip_next h) (by simp)

end Runs

/-! ### Preconditions carried over from the instruction state -/

section StateOf

variable {p : BitVec 64} {L : List Reg} {pre : RamState → Prop} {size codeLen : Nat}

/-- `RepPre` when the instruction state agrees on RCX and carries the whole loop's precondition
over. -/
theorem RepPre.of_stateOf
    (hc : ∀ s : RamState, rcx.read (stateOf p (entriesOf L s) s.external) = rcx.read s)
    (hpre : ∀ s, s.RIP = p → pre (stateOf p (entriesOf L s) s.external) → pre s) :
    ∀ s : RamState, s.RIP = p → RepPre p pre (stateOf p (entriesOf L s) s.external) →
      RepPre p pre s :=
  fun s hrip h => h.imp (fun h0 => ⟨hrip, hc s ▸ h0.2⟩) (hpre s hrip)

/-- `RepPre` of a `rep movs` whose whole loop's precondition is `RepMovsOk` with no code (`hpre`,
`RepMovsbPre.iff`), carried over when the instruction state agrees on RSI, RDI, RCX and DF. -/
theorem RepMovsOk.of_stateOf
    (hpre : ∀ t, pre t ↔ t.RIP = p ∧ RepMovsOk [] t.external ((Operand.df : Operand 1).read t)
      (rsi.read t) (rdi.read t) (rcx.read t) size p codeLen)
    (hsi : ∀ s : RamState, rsi.read (stateOf p (entriesOf L s) s.external) = rsi.read s)
    (hdi : ∀ s : RamState, rdi.read (stateOf p (entriesOf L s) s.external) = rdi.read s)
    (hci : ∀ s : RamState, rcx.read (stateOf p (entriesOf L s) s.external) = rcx.read s)
    (hdf : ∀ s : RamState, (Operand.df : Operand 1).read (stateOf p (entriesOf L s) s.external) =
      (Operand.df : Operand 1).read s) :
    ∀ s : RamState, s.RIP = p → RepPre p pre (stateOf p (entriesOf L s) s.external) →
      RepPre p pre s :=
  RepPre.of_stateOf hci fun s hrip h => (hpre s).2
    ⟨hrip, by simpa only [hsi, hdi, hci, hdf, stateOf_external] using ((hpre _).1 h).2⟩

/-- `RepPre` of a `rep stos` whose whole loop's precondition is `RepStosOk` with no code (`hpre`,
`RepStosbPre.iff`), carried over when the instruction state agrees on RDI, RCX and DF. -/
theorem RepStosOk.of_stateOf
    (hpre : ∀ t, pre t ↔ t.RIP = p ∧ RepStosOk [] t.external ((Operand.df : Operand 1).read t)
      (rdi.read t) (rcx.read t) size p codeLen)
    (hdi : ∀ s : RamState, rdi.read (stateOf p (entriesOf L s) s.external) = rdi.read s)
    (hci : ∀ s : RamState, rcx.read (stateOf p (entriesOf L s) s.external) = rcx.read s)
    (hdf : ∀ s : RamState, (Operand.df : Operand 1).read (stateOf p (entriesOf L s) s.external) =
      (Operand.df : Operand 1).read s) :
    ∀ s : RamState, s.RIP = p → RepPre p pre (stateOf p (entriesOf L s) s.external) →
      RepPre p pre s :=
  RepPre.of_stateOf hci fun s hrip h => (hpre s).2
    ⟨hrip, by simpa only [hdi, hci, hdf, stateOf_external] using ((hpre _).1 h).2⟩

/-- `movsb`'s precondition, carried over when the instruction state agrees on RSI, RDI and DF. -/
theorem MovsbPre.of_stateOf
    (hsi : ∀ s : RamState, rsi.read (stateOf p (entriesOf L s) s.external) = rsi.read s)
    (hdi : ∀ s : RamState, rdi.read (stateOf p (entriesOf L s) s.external) = rdi.read s)
    (hdf : ∀ s : RamState, (Operand.df : Operand 1).read (stateOf p (entriesOf L s) s.external) =
      (Operand.df : Operand 1).read s) :
    ∀ s : RamState, s.RIP = p → MovsbPre p (stateOf p (entriesOf L s) s.external) →
      MovsbPre p s := by
  rintro s hrip ⟨-, hd, hsl, hsm, hdl, hdm, hdt, hdc⟩
  have hd' := hdf s
  simp only [Operand.read_df] at hd'
  simp only [hsi, hdi, stateOf_external] at hsl hsm hdl hdm hdt hdc
  exact ⟨hrip, by unfold DirectionFlagClear; rw [← hd']; exact hd, hsl, hsm, hdl, hdm, hdt,
    hdc⟩

end StateOf

/-! ### Step equations -/

/-- The guard of a `movsb` at `p` from `src` to `dst` (`Lift/IR.lean`'s `RepMovsOk` of one byte,
but for the source and destination apart): DF clear, the source byte below 4 GiB and present, the
destination byte below 4 GiB, apart from the page tables, the instruction and the program's code,
and present. -/
structure MovsbOk (code : CodeMap) (mem : Ram) (df : BitVec 1) (src dst p : BitVec 64) :
    Prop where
  df : df = 0
  srcLow : src.toNat < 2^32
  srcMem : (mem[src]?).isSome
  dstLow : dst.toNat < 2^32
  dstTables : PageTableEntriesApart dst.toNat 1
  dstCode : dst ≠ p
  notCode : ∀ x ∈ code, ∀ i < 1, x.1 ≠ dst + BitVec.ofNat 64 i
  dstMem : ∀ i < 1, (mem[dst + BitVec.ofNat 64 i]?).isSome

instance (code : CodeMap) (mem : Ram) (df : BitVec 1) (src dst p : BitVec 64) :
    Decidable (MovsbOk code mem df src dst p) :=
  decidable_of_iff (df = 0 ∧ src.toNat < 2^32 ∧ (mem[src]?).isSome ∧ dst.toNat < 2^32 ∧
      PageTableEntriesApart dst.toNat 1 ∧ dst ≠ p ∧
      (∀ x ∈ code, ∀ i < 1, x.1 ≠ dst + BitVec.ofNat 64 i) ∧
      ∀ i < 1, (mem[dst + BitVec.ofNat 64 i]?).isSome)
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2⟩,
      fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩⟩

theorem movsbEffect_external {p : BitVec 64} (t : RamState) :
    (applyWrites t (movsbEffect p t).writes).external =
      memStore t.external (rdi.read t) (memLoad t.external (rsi.read t) 8) := by
  simp only [movsbEffect, applyWrites_cons, applyWrites_nil, Write.apply_mk]
  rw [memLoad_external]
  rfl

/-- The guard of a `movsb`'s `exec` is `MovsbOk`. -/
theorem MovsbOk.guard_iff {code : CodeMap} {p : BitVec 64} {t : RamState} {mem : Ram}
    (hrip : t.RIP = p) (hext : t.external = mem) :
    Guard code (MovsbPre p) (movsbEffect p) t mem ↔
      MovsbOk code mem ((Operand.df : Operand 1).read t) (rsi.read t) (rdi.read t) p := by
  subst hext
  have hmem : (movsbEffect p t).components.filter Component.isMem = [.mem (rdi.read t) 1] := by
    rw [movsbEffect_components]; rfl
  simp only [Guard, writesOk_ram, avoids_iff_of_mem hmem, writesPresent_iff_of_mem hmem,
    Operand.read_df]
  constructor
  · rintro ⟨⟨-, hdf, hsl, hsm, hdl, -, hdt, hdc⟩, hav, hpres⟩
    exact ⟨hdf, hsl, hsm, hdl, hdt, hdc, hav, hpres⟩
  · rintro ⟨hdf, hsl, hsm, hdl, hdt, hdc, hav, hpres⟩
    refine ⟨⟨hrip, hdf, hsl, hsm, hdl, ?_, hdt, hdc⟩, hav, hpres⟩
    have h := hpres 0 (by decide)
    rwa [BitVec.add_zero] at h

section Exec

variable (code : CodeMap) (p : BitVec 64) (R : List Reg) (args : Values Value R.length)
  (mem : Ram)

/-- `rep movsb`'s `exec`: unless RCX is zero, its guard on the store (`RepMovsOk`); the store gets
the `RCX` bytes at RSI copied to RDI. -/
@[cfg_eval ↓] theorem repMovsbEffect_exec :
    Op.eval code (.exec p (RepPre p (RepMovsbPre p)) (repMovsbEffect p) R) args mem =
      if ((Reg.gpr 1).read (Op.state p R args mem)).get 64 = 0 ∨
          RepMovsOk code mem ((Reg.df.read (Op.state p R args mem)).get 1)
            (((Reg.gpr 6).read (Op.state p R args mem)).get 64)
            (((Reg.gpr 7).read (Op.state p R args mem)).get 64)
            (((Reg.gpr 1).read (Op.state p R args mem)).get 64) 1 p 2 then
        some (⟨1, 0⟩, memCopy mem (((Reg.gpr 7).read (Op.state p R args mem)).get 64)
          (((Reg.gpr 6).read (Op.state p R args mem)).get 64)
          (((Reg.gpr 1).read (Op.state p R args mem)).get 64).toNat)
      else none := by
  rw [Op.eval_exec, propext (RepMovsOk.guard_iff RepMovsbPre.iff
      (by rw [repMovsbEffect_components]; rfl) (Op.state_RIP R args) (Op.state_external R args)),
    repMovsbEffect_external, Op.state_external]
  rw [memCopy_eq_memStore]
  simp only [Operand.read_reg_get, Operand.read_df_get]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-- `rep movsd`'s `exec`: unless RCX is zero, its guard on the store (`RepMovsOk`); the store gets
the `4 · RCX` bytes at RSI copied to RDI. -/
@[cfg_eval ↓] theorem repMovsdEffect_exec :
    Op.eval code (.exec p (RepPre p (RepMovsdPre p)) (repMovsdEffect p) R) args mem =
      if ((Reg.gpr 1).read (Op.state p R args mem)).get 64 = 0 ∨
          RepMovsOk code mem ((Reg.df.read (Op.state p R args mem)).get 1)
            (((Reg.gpr 6).read (Op.state p R args mem)).get 64)
            (((Reg.gpr 7).read (Op.state p R args mem)).get 64)
            (((Reg.gpr 1).read (Op.state p R args mem)).get 64) 4 p 2 then
        some (⟨1, 0⟩, memCopy mem (((Reg.gpr 7).read (Op.state p R args mem)).get 64)
          (((Reg.gpr 6).read (Op.state p R args mem)).get 64)
          (4 * (((Reg.gpr 1).read (Op.state p R args mem)).get 64).toNat))
      else none := by
  rw [Op.eval_exec, propext (RepMovsOk.guard_iff RepMovsdPre.iff
      (by rw [repMovsdEffect_components]; rfl) (Op.state_RIP R args) (Op.state_external R args)),
    repMovsdEffect_external, Op.state_external]
  rw [memCopy_eq_memStore]
  rw [show ∀ n, 8 * (4 * n) = 32 * n from fun n => by omega]
  simp only [Operand.read_reg_get, Operand.read_df_get]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-- `rep movsq`'s `exec`: unless RCX is zero, its guard on the store (`RepMovsOk`); the store gets
the `8 · RCX` bytes at RSI copied to RDI. -/
@[cfg_eval ↓] theorem repMovsqEffect_exec :
    Op.eval code (.exec p (RepPre p (RepMovsqPre p)) (repMovsqEffect p) R) args mem =
      if ((Reg.gpr 1).read (Op.state p R args mem)).get 64 = 0 ∨
          RepMovsOk code mem ((Reg.df.read (Op.state p R args mem)).get 1)
            (((Reg.gpr 6).read (Op.state p R args mem)).get 64)
            (((Reg.gpr 7).read (Op.state p R args mem)).get 64)
            (((Reg.gpr 1).read (Op.state p R args mem)).get 64) 8 p 3 then
        some (⟨1, 0⟩, memCopy mem (((Reg.gpr 7).read (Op.state p R args mem)).get 64)
          (((Reg.gpr 6).read (Op.state p R args mem)).get 64)
          (8 * (((Reg.gpr 1).read (Op.state p R args mem)).get 64).toNat))
      else none := by
  rw [Op.eval_exec, propext (RepMovsOk.guard_iff RepMovsqPre.iff
      (by rw [repMovsqEffect_components]; rfl) (Op.state_RIP R args) (Op.state_external R args)),
    repMovsqEffect_external, Op.state_external]
  rw [memCopy_eq_memStore]
  rw [show ∀ n, 8 * (8 * n) = 64 * n from fun n => by omega]
  simp only [Operand.read_reg_get, Operand.read_df_get]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-- `rep stosb`'s `exec`: unless RCX is zero, its guard on the store (`RepStosOk`); the store gets
AL `RCX` times at RDI. -/
@[cfg_eval ↓] theorem repStosbEffect_exec :
    Op.eval code (.exec p (RepPre p (RepStosbPre p)) (repStosbEffect p) R) args mem =
      if ((Reg.gpr 1).read (Op.state p R args mem)).get 64 = 0 ∨
          RepStosOk code mem ((Reg.df.read (Op.state p R args mem)).get 1)
            (((Reg.gpr 7).read (Op.state p R args mem)).get 64)
            (((Reg.gpr 1).read (Op.state p R args mem)).get 64) 1 p 2 then
        some (⟨1, 0⟩, memFill mem (((Reg.gpr 7).read (Op.state p R args mem)).get 64)
          (((Reg.gpr 0).read (Op.state p R args mem)).get 8)
          (((Reg.gpr 1).read (Op.state p R args mem)).get 64).toNat)
      else none := by
  rw [Op.eval_exec, propext (RepStosOk.guard_iff RepStosbPre.iff
      (by rw [repStosbEffect_components]; rfl) (Op.state_RIP R args) (Op.state_external R args)),
    repStosbEffect_external, Op.state_external]
  rw [memFill_eq_memStore]
  simp only [Operand.read_reg_get, Operand.read_df_get]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-- `rep stosw`'s `exec`: unless RCX is zero, its guard on the store (`RepStosOk`); the store gets
AX `RCX` times at RDI. -/
@[cfg_eval ↓] theorem repStoswEffect_exec :
    Op.eval code (.exec p (RepPre p (RepStoswPre p)) (repStoswEffect p) R) args mem =
      if ((Reg.gpr 1).read (Op.state p R args mem)).get 64 = 0 ∨
          RepStosOk code mem ((Reg.df.read (Op.state p R args mem)).get 1)
            (((Reg.gpr 7).read (Op.state p R args mem)).get 64)
            (((Reg.gpr 1).read (Op.state p R args mem)).get 64) 2 p 3 then
        some (⟨1, 0⟩, memFill mem (((Reg.gpr 7).read (Op.state p R args mem)).get 64)
          (((Reg.gpr 0).read (Op.state p R args mem)).get 16)
          (((Reg.gpr 1).read (Op.state p R args mem)).get 64).toNat)
      else none := by
  rw [Op.eval_exec, propext (RepStosOk.guard_iff RepStoswPre.iff
      (by rw [repStoswEffect_components]; rfl) (Op.state_RIP R args) (Op.state_external R args)),
    repStoswEffect_external, Op.state_external]
  rw [memFill_eq_memStore]
  simp only [Operand.read_reg_get, Operand.read_df_get]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-- `rep stosd`'s `exec`: unless RCX is zero, its guard on the store (`RepStosOk`); the store gets
EAX `RCX` times at RDI. -/
@[cfg_eval ↓] theorem repStosdEffect_exec :
    Op.eval code (.exec p (RepPre p (RepStosdPre p)) (repStosdEffect p) R) args mem =
      if ((Reg.gpr 1).read (Op.state p R args mem)).get 64 = 0 ∨
          RepStosOk code mem ((Reg.df.read (Op.state p R args mem)).get 1)
            (((Reg.gpr 7).read (Op.state p R args mem)).get 64)
            (((Reg.gpr 1).read (Op.state p R args mem)).get 64) 4 p 2 then
        some (⟨1, 0⟩, memFill mem (((Reg.gpr 7).read (Op.state p R args mem)).get 64)
          (((Reg.gpr 0).read (Op.state p R args mem)).get 32)
          (((Reg.gpr 1).read (Op.state p R args mem)).get 64).toNat)
      else none := by
  rw [Op.eval_exec, propext (RepStosOk.guard_iff RepStosdPre.iff
      (by rw [repStosdEffect_components]; rfl) (Op.state_RIP R args) (Op.state_external R args)),
    repStosdEffect_external, Op.state_external]
  rw [memFill_eq_memStore]
  simp only [Operand.read_reg_get, Operand.read_df_get]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-- `rep stosq`'s `exec`: unless RCX is zero, its guard on the store (`RepStosOk`); the store gets
RAX `RCX` times at RDI. -/
@[cfg_eval ↓] theorem repStosqEffect_exec :
    Op.eval code (.exec p (RepPre p (RepStosqPre p)) (repStosqEffect p) R) args mem =
      if ((Reg.gpr 1).read (Op.state p R args mem)).get 64 = 0 ∨
          RepStosOk code mem ((Reg.df.read (Op.state p R args mem)).get 1)
            (((Reg.gpr 7).read (Op.state p R args mem)).get 64)
            (((Reg.gpr 1).read (Op.state p R args mem)).get 64) 8 p 3 then
        some (⟨1, 0⟩, memFill mem (((Reg.gpr 7).read (Op.state p R args mem)).get 64)
          (((Reg.gpr 0).read (Op.state p R args mem)).get 64)
          (((Reg.gpr 1).read (Op.state p R args mem)).get 64).toNat)
      else none := by
  rw [Op.eval_exec, propext (RepStosOk.guard_iff RepStosqPre.iff
      (by rw [repStosqEffect_components]; rfl) (Op.state_RIP R args) (Op.state_external R args)),
    repStosqEffect_external, Op.state_external]
  rw [memFill_eq_memStore]
  simp only [Operand.read_reg_get, Operand.read_df_get]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-- `movsb`'s `exec`: its guard on the store (`MovsbOk`); the store gets the byte at RSI copied to
RDI. -/
@[cfg_eval ↓] theorem movsbEffect_exec :
    Op.eval code (.exec p (MovsbPre p) (movsbEffect p) R) args mem =
      if MovsbOk code mem ((Reg.df.read (Op.state p R args mem)).get 1)
          (((Reg.gpr 6).read (Op.state p R args mem)).get 64)
          (((Reg.gpr 7).read (Op.state p R args mem)).get 64) p then
        some (⟨1, 0⟩, memStore mem (((Reg.gpr 7).read (Op.state p R args mem)).get 64)
          (memLoad mem (((Reg.gpr 6).read (Op.state p R args mem)).get 64) 8))
      else none := by
  rw [Op.eval_exec, propext (MovsbOk.guard_iff (Op.state_RIP R args) (Op.state_external R args)),
    movsbEffect_external, Op.state_external]
  simp only [Operand.read_reg_get, Operand.read_df_get]

end Exec

/-! ### One iteration per step, on any machine

On a machine whose `rep` string instructions step one iteration at a time (a LinuxUser process,
`LinuxUserProofs/Lift/Engine.lean`), a `rep stos` or `rep movs` is lifted as a block of its own
with a back edge to itself: its one instruction is one step, then a branch on RCX after it, to the
block itself or past the instruction (`InstrLastInside.execBr`). One step is an iteration with RCX
not zero (the library's `repStosIterEffect`, `repMovsIterEffect`), or with RCX zero the step that
only moves RIP past the instruction (`repZeroEffect`). The lifted IR has one effect for both
(`repStosStepEffect`, `repMovsStepEffect`): with RCX zero it writes RDI, RCX (and RSI) their own
values, so that both cases change the same registers and the IR's outputs read them alike.

- `StepEffectRep.repStosStep`, `StepExactRep.repStosStep` (and `repMovsStep`): the library's two
  steps give the one step under either precondition (`RepZeroPre p s ∨ DataRepStosPre p len s`),
  the repeat flag left set while RCX is not zero after an iteration (`repStepFlag`).
- `repStosStepEffect_footprint`, `repMovsStepEffect_footprint`: what the lifted IR needs of the
  effect (`EffectFootprint`), and `RepStosStepPre.of_stateOf`, `RepMovsStepPre.of_stateOf`: the
  precondition carried over from the instruction state, which has RSI, RDI, RCX and DF.
-/

section Step

variable {σ : Type} [PhysicalMemory σ]

/-- One step of `rep stos` of `n` bits at `p` (an instruction of `len` bytes), whatever RCX: with
RCX not zero one iteration (`repStosIterEffect`); with RCX zero RIP past the instruction, RDI and
RCX written their own values. -/
def repStosStepEffect (n : Nat) (p : BitVec 64) (len : Nat) (s : X86.State σ) : Effect :=
  if rcx.read s = 0 then
    { rip := p + BitVec.ofNat 64 len, writes := [⟨rdi, rdi.read s⟩, ⟨rcx, rcx.read s⟩] }
  else repStosIterEffect n p len s

/-- One step of `rep movs` of `n` bits at `p` (an instruction of `len` bytes), whatever RCX: with
RCX not zero one iteration (`repMovsIterEffect`); with RCX zero RIP past the instruction, RSI,
RDI and RCX written their own values. -/
def repMovsStepEffect (n : Nat) (p : BitVec 64) (len : Nat) (s : X86.State σ) : Effect :=
  if rcx.read s = 0 then
    { rip := p + BitVec.ofNat 64 len,
      writes := [⟨rsi, rsi.read s⟩, ⟨rdi, rdi.read s⟩, ⟨rcx, rcx.read s⟩] }
  else repMovsIterEffect n p len s

/-- Direction-general one step of `rep movs` of `n` bits at `p` (`len` bytes), for either `DF = 0`
or `DF = 1`: with RCX zero, RIP past the instruction and RSI/RDI/RCX unchanged; with RCX ≠ 0,
one iteration (`repMovsDirIterEffect`). -/
def repMovsDirStepEffect (n : Nat) (p : BitVec 64) (len : Nat) (s : X86.State σ) : Effect :=
  if rcx.read s = 0 then
    { rip := p + BitVec.ofNat 64 len,
      writes := [⟨rsi, rsi.read s⟩, ⟨rdi, rdi.read s⟩, ⟨rcx, rcx.read s⟩] }
  else repMovsDirIterEffect n p len s

/-- The repeat flag one step of a `rep` string instruction leaves: set when it is an iteration
after which RCX is not zero. -/
def repStepFlag (s : X86.State σ) : Bool := !(rcx.read s == 0) && repIterFlag s

theorem repStepFlag_of_zero {s : X86.State σ} (h : rcx.read s = 0) : repStepFlag s = false := by
  simp [repStepFlag, h]

theorem repStepFlag_of_ne {s : X86.State σ} (h : rcx.read s ≠ 0) :
    repStepFlag s = repIterFlag s := by
  have h' : (rcx.read s == 0) = false := by simpa using h
  simp only [repStepFlag, h', Bool.not_false, Bool.true_and]

/-- Whether a value is not zero, as the lifted IR's branch reads it: a `rep` block's back edge,
taken while RCX is not zero after the step. -/
def nonzeroOp (v : Vector Value 1) : Value := .ofBool v[0].truth

theorem truth_nonzeroOp (c : BitVec 64) : (nonzeroOp #v[⟨64, c⟩]).truth = (c != 0) := by
  simp only [nonzeroOp, Value.truth_ofBool]
  rfl

theorem writtenValue_rcx_stos (a c : BitVec 64) (rest : List Write) :
    writtenValue (.gpr 1) (⟨rdi, a⟩ :: ⟨rcx, c⟩ :: rest) = ⟨64, c⟩ := by
  simp [writtenValue, Reg.ofWrite?, rdi, rcx]

theorem writtenValue_rcx_movs (a b c : BitVec 64) (rest : List Write) :
    writtenValue (.gpr 1) (⟨rsi, a⟩ :: ⟨rdi, b⟩ :: ⟨rcx, c⟩ :: rest) = ⟨64, c⟩ := by
  simp [writtenValue, Reg.ofWrite?, rsi, rdi, rcx]

/-- After one step of `rep stos`, RIP is the instruction's own address while RCX is not zero, and
past it once RCX is: a branch on the RCX it writes. -/
theorem repStosStepEffect_rip (n : Nat) (p : BitVec 64) (len : Nat) (s : X86.State σ) :
    (repStosStepEffect n p len s).rip =
      if (nonzeroOp #v[(EffectPart.reg (.gpr 1)).value (repStosStepEffect n p len s) s]).truth
      then p else p + BitVec.ofNat 64 len := by
  unfold repStosStepEffect repStosIterEffect
  generalize rcx.read s = c
  by_cases h : c = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    simp only [EffectPart.value, writtenValue_rcx_stos, truth_nonzeroOp, h]
    rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    simp only [EffectPart.value, writtenValue_rcx_stos, truth_nonzeroOp]
    simp

/-- After one step of `rep movs`, RIP is the instruction's own address while RCX is not zero. -/
theorem repMovsStepEffect_rip (n : Nat) (p : BitVec 64) (len : Nat) (s : X86.State σ) :
    (repMovsStepEffect n p len s).rip =
      if (nonzeroOp #v[(EffectPart.reg (.gpr 1)).value (repMovsStepEffect n p len s) s]).truth
      then p else p + BitVec.ofNat 64 len := by
  unfold repMovsStepEffect repMovsIterEffect repMovsStrideEffect
  generalize rcx.read s = c
  by_cases h : c = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    simp only [EffectPart.value, writtenValue_rcx_movs, truth_nonzeroOp, h]
    rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    simp only [EffectPart.value, writtenValue_rcx_movs, truth_nonzeroOp]
    simp

/-- A step of `rep stos` that leaves the repeat flag set stays on the instruction. -/
theorem repStosStepEffect_loop {n : Nat} {p : BitVec 64} {len : Nat} (s : X86.State σ)
    (h : repStepFlag s = true) : (repStosStepEffect n p len s).rip = p := by
  simp only [repStepFlag, repIterFlag, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    ne_eq] at h
  rw [repStosStepEffect, ite_eq_right_of_eq_false _ _ (eq_false h.1)]
  exact ite_eq_right_of_eq_false _ _ (eq_false h.2)

/-- A step of `rep movs` that leaves the repeat flag set stays on the instruction. -/
theorem repMovsStepEffect_loop {n : Nat} {p : BitVec 64} {len : Nat} (s : X86.State σ)
    (h : repStepFlag s = true) : (repMovsStepEffect n p len s).rip = p := by
  simp only [repStepFlag, repIterFlag, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    ne_eq] at h
  rw [repMovsStepEffect, ite_eq_right_of_eq_false _ _ (eq_false h.1)]
  exact ite_eq_right_of_eq_false _ _ (eq_false h.2)

theorem repStosStepEffect_components (n : Nat) (p : BitVec 64) (len : Nat) (s : X86.State σ)
    (c : Component) (hc : c.isMem = false) :
    c ∈ (repStosStepEffect n p len s).components ↔ c ∈ [.reg 7, .reg 1, .rip] := by
  unfold repStosStepEffect
  split
  · simp [Effect.components]
  · rw [repStosIterEffect_components]
    cases c <;> simp_all [Component.isMem]

theorem repMovsStepEffect_components (n : Nat) (p : BitVec 64) (len : Nat) (s : X86.State σ)
    (c : Component) (hc : c.isMem = false) :
    c ∈ (repMovsStepEffect n p len s).components ↔ c ∈ [.reg 6, .reg 7, .reg 1, .rip] := by
  unfold repMovsStepEffect
  split
  · simp [Effect.components]
  · rw [repMovsIterEffect_components]
    cases c <;> simp_all [Component.isMem]

section Holds

variable [MemoryLayout σ] {n : Nat} {p : BitVec 64} {len : Nat} {s t u : X86.State σ}

/-- With RCX zero, the step that moves RIP past a `rep stos` is its one step's effect. -/
theorem repStosStepEffect_holds_zero (hz : rcx.read s = 0) (h : (repZeroEffect p len s).Holds t u)
    (hdi : rdi.read t = rdi.read s) (hci : rcx.read t = rcx.read s) :
    (repStosStepEffect n p len s).Holds t u := by
  have hdi' := h.agrees.read (n := 64) (r := 7) (by simp)
  have hci' := h.agrees.read (n := 64) (r := 1) (by simp)
  rw [repStosStepEffect, ite_eq_left_of_eq_true _ _ (eq_true hz)]
  refine ⟨h.rip, ⟨hdi'.trans hdi, hci'.trans hci⟩, trivial, h.agrees.mono fun c hc => ?_⟩
  rw [repZeroEffect_components] at hc
  obtain rfl := List.mem_singleton.mp hc
  simp [Effect.components]

/-- With RCX zero, the step that moves RIP past a `rep movs` is its one step's effect. -/
theorem repMovsStepEffect_holds_zero (hz : rcx.read s = 0) (h : (repZeroEffect p len s).Holds t u)
    (hsi : rsi.read t = rsi.read s) (hdi : rdi.read t = rdi.read s)
    (hci : rcx.read t = rcx.read s) :
    (repMovsStepEffect n p len s).Holds t u := by
  have hsi' := h.agrees.read (n := 64) (r := 6) (by simp)
  have hdi' := h.agrees.read (n := 64) (r := 7) (by simp)
  have hci' := h.agrees.read (n := 64) (r := 1) (by simp)
  rw [repMovsStepEffect, ite_eq_left_of_eq_true _ _ (eq_true hz)]
  refine ⟨h.rip, ⟨hsi'.trans hsi, hdi'.trans hdi, hci'.trans hci⟩, trivial,
    h.agrees.mono fun c hc => ?_⟩
  rw [repZeroEffect_components] at hc
  obtain rfl := List.mem_singleton.mp hc
  simp [Effect.components]

end Holds

theorem repStosStepEffect_flags (n : Nat) (p : BitVec 64) (len : Nat) (s : X86.State σ) :
    (repStosStepEffect n p len s).flags = none := by
  unfold repStosStepEffect; split <;> rfl

theorem repMovsStepEffect_flags (n : Nat) (p : BitVec 64) (len : Nat) (s : X86.State σ) :
    (repMovsStepEffect n p len s).flags = none := by
  unfold repMovsStepEffect; split <;> rfl

/-- `rep stos` writes RAX, `rep movs` the bytes at RSI, at RDI, and advance RDI (and RSI), count
RCX down and keep the flags, reading no flag: they are local effects. -/
theorem repStosStepEffect_local {n : Nat} (hn : n % 8 = 0) {p : BitVec 64} {len : Nat} :
    Effect.Local (σ := σ) (repStosStepEffect n p len) := by
  refine ⟨fun t t' h => ?_, fun t t' h => ?_, fun t t' h => ?_, fun t t' h i hi => ?_,
    fun t w hw => ?_⟩
  · simp [repStosStepEffect, repStosIterEffect, h.read_reg]
  · simp [repStosStepEffect, repStosIterEffect, h.read_reg]
  · simp [repStosStepEffect_flags]
  · simp [Effect.flag, repStosStepEffect_flags, hi]
  · unfold repStosStepEffect at hw
    split at hw <;>
      simp only [repStosIterEffect, List.mem_cons, List.not_mem_nil, or_false] at hw <;>
      rcases hw with rfl | rfl | rfl <;> first | rfl | exact hn

theorem repMovsStepEffect_local {n : Nat} (hn : n % 8 = 0) {p : BitVec 64} {len : Nat} :
    Effect.Local (σ := σ) (repMovsStepEffect n p len) := by
  refine ⟨fun t t' h => ?_, fun t t' h => ?_, fun t t' h => ?_, fun t t' h i hi => ?_,
    fun t w hw => ?_⟩
  · simp [repMovsStepEffect, repMovsIterEffect, repMovsStrideEffect, h.read_reg, h.read_mem]
  · simp [repMovsStepEffect, repMovsIterEffect, repMovsStrideEffect, h.read_reg, h.read_mem]
  · simp [repMovsStepEffect_flags]
  · simp [Effect.flag, repMovsStepEffect_flags, hi]
  · unfold repMovsStepEffect at hw
    split at hw <;>
      simp only [repMovsIterEffect, repMovsStrideEffect, List.mem_cons, List.not_mem_nil, or_false] at hw <;>
      rcases hw with rfl | rfl | rfl | rfl <;> first | rfl | exact hn

/-- What the lifted IR needs of one step of `rep stos` of `n` bits (`EffectFootprint`): it reads
RAX, RDI, RCX (and DF, which its precondition reads) and memory, and changes RDI, RCX and RIP. -/
theorem repStosStepEffect_footprint {n : Nat} (hn : n % 8 = 0) (p : BitVec 64) (len : Nat) :
    EffectFootprint (σ := σ) p (repStosStepEffect n p len) [.gpr 0, .gpr 7, .gpr 1, .df] []
      [.reg 7, .reg 1, .rip] :=
  ⟨.ofLocal (repStosStepEffect_local hn), by lift_reads [repStosStepEffect, repStosIterEffect],
    by lift_closed, by lift_params, repStosStepEffect_components n p len⟩

/-- What the lifted IR needs of one step of `rep movs` of `n` bits: it reads RSI, RDI, RCX (and
DF) and memory, and changes RSI, RDI, RCX and RIP. -/
theorem repMovsStepEffect_footprint {n : Nat} (hn : n % 8 = 0) (p : BitVec 64) (len : Nat) :
    EffectFootprint (σ := σ) p (repMovsStepEffect n p len) [.gpr 6, .gpr 7, .gpr 1, .df] []
      [.reg 6, .reg 7, .reg 1, .rip] :=
  ⟨.ofLocal (repMovsStepEffect_local hn), by lift_reads [repMovsStepEffect, repMovsIterEffect, repMovsStrideEffect],
    by lift_closed, by lift_params, repMovsStepEffect_components n p len⟩

/-- After one direction-general step of `rep movs`, RIP is the instruction's own address while
RCX is not zero, else past it. -/
theorem repMovsDirStepEffect_rip (n : Nat) (p : BitVec 64) (len : Nat) (s : X86.State σ) :
    (repMovsDirStepEffect n p len s).rip =
      if (nonzeroOp #v[(EffectPart.reg (.gpr 1)).value (repMovsDirStepEffect n p len s) s]).truth
      then p else p + BitVec.ofNat 64 len := by
  unfold repMovsDirStepEffect repMovsDirIterEffect
  generalize rcx.read s = c
  by_cases h : c = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    simp only [EffectPart.value, writtenValue_rcx_movs, truth_nonzeroOp, h]
    rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    simp only [EffectPart.value, writtenValue_rcx_movs, truth_nonzeroOp]
    simp

/-- A direction-general step of `rep movs` that leaves the repeat flag set stays on the
instruction. -/
theorem repMovsDirStepEffect_loop {n : Nat} {p : BitVec 64} {len : Nat} (s : X86.State σ)
    (h : repStepFlag s = true) : (repMovsDirStepEffect n p len s).rip = p := by
  simp only [repStepFlag, repIterFlag, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    ne_eq] at h
  rw [repMovsDirStepEffect, ite_eq_right_of_eq_false _ _ (eq_false h.1)]
  exact ite_eq_right_of_eq_false _ _ (eq_false h.2)

theorem repMovsDirStepEffect_components (n : Nat) (p : BitVec 64) (len : Nat) (s : X86.State σ)
    (c : Component) (hc : c.isMem = false) :
    c ∈ (repMovsDirStepEffect n p len s).components ↔ c ∈ [.reg 6, .reg 7, .reg 1, .rip] := by
  unfold repMovsDirStepEffect
  split
  · simp [Effect.components]
  · rw [repMovsDirIterEffect_components]
    cases c <;> simp_all [Component.isMem]

theorem repMovsDirStepEffect_holds_zero [MemoryLayout σ] {n : Nat} {p : BitVec 64} {len : Nat}
    {s t u : X86.State σ} (hz : rcx.read s = 0) (h : (repZeroEffect p len s).Holds t u)
    (hsi : rsi.read t = rsi.read s) (hdi : rdi.read t = rdi.read s)
    (hci : rcx.read t = rcx.read s) :
    (repMovsDirStepEffect n p len s).Holds t u := by
  have hsi' := h.agrees.read (n := 64) (r := 6) (by simp)
  have hdi' := h.agrees.read (n := 64) (r := 7) (by simp)
  have hci' := h.agrees.read (n := 64) (r := 1) (by simp)
  rw [repMovsDirStepEffect, ite_eq_left_of_eq_true _ _ (eq_true hz)]
  refine ⟨h.rip, ⟨hsi'.trans hsi, hdi'.trans hdi, hci'.trans hci⟩, trivial,
    h.agrees.mono fun c hc => ?_⟩
  rw [repZeroEffect_components] at hc
  obtain rfl := List.mem_singleton.mp hc
  simp [Effect.components]

theorem repMovsDirStepEffect_flags (n : Nat) (p : BitVec 64) (len : Nat) (s : X86.State σ) :
    (repMovsDirStepEffect n p len s).flags = none := by
  unfold repMovsDirStepEffect; split <;> rfl

theorem repMovsDirStepEffect_local {n : Nat} (hn : n % 8 = 0) {p : BitVec 64} {len : Nat} :
    Effect.Local (σ := σ) (repMovsDirStepEffect n p len) := by
  refine ⟨fun t t' h => ?_, fun t t' h => ?_, fun t t' h => ?_, fun t t' h i hi => ?_,
    fun t w hw => ?_⟩
  · simp [repMovsDirStepEffect, repMovsDirIterEffect, h.read_reg, h.read_df, h.read_mem]
  · simp [repMovsDirStepEffect, repMovsDirIterEffect, h.read_reg, h.read_df, h.read_mem]
  · simp [repMovsDirStepEffect_flags]
  · simp [Effect.flag, repMovsDirStepEffect_flags, hi]
  · unfold repMovsDirStepEffect at hw
    split at hw <;>
      simp only [repMovsDirIterEffect, List.mem_cons, List.not_mem_nil, or_false] at hw <;>
      rcases hw with rfl | rfl | rfl | rfl <;> first | rfl | exact hn

/-- What the lifted IR needs of one direction-general step of `rep movs` of `n` bits: it reads
RSI, RDI, RCX, DF and memory, and changes RSI, RDI, RCX and RIP. -/
theorem repMovsDirStepEffect_footprint {n : Nat} (hn : n % 8 = 0) (p : BitVec 64) (len : Nat) :
    EffectFootprint (σ := σ) p (repMovsDirStepEffect n p len) [.gpr 6, .gpr 7, .gpr 1, .df] []
      [.reg 6, .reg 7, .reg 1, .rip] :=
  ⟨.ofLocal (repMovsDirStepEffect_local hn),
    by lift_reads [repMovsDirStepEffect, repMovsDirIterEffect],
    by lift_closed, by lift_params, repMovsDirStepEffect_components n p len⟩

/-- What the lifted IR needs of `movs` of `n` bits (`movsEffect`, the library's for any memory;
`movsb`'s is `movsEffect 8 p 1`): it reads RSI, RDI (and DF, which its precondition reads) and
memory, and changes RSI, RDI and RIP. -/
theorem movsEffect_footprintOf {n : Nat} (hn : n % 8 = 0) (p : BitVec 64) (len : Nat) :
    EffectFootprint (σ := σ) p (movsEffect n p len) [.gpr 6, .gpr 7, .df] []
      [.reg 6, .reg 7, .rip] :=
  ⟨.ofLocal (movsEffect_local_of hn), by lift_reads [movsEffect], by lift_closed, by lift_params,
    fun s c hc => by
      rw [movsEffect_components]
      cases c <;> simp_all [Component.isMem]⟩

section Steps

variable [Bindings] [X86.Helpers.Translate_Linear_To_Physical.Semantics σ]
  [X86.Helpers.Handle_Vectored_Event.Semantics σ] [MemoryModel σ]

/-- The precondition of one step of `rep stos` of `len` bytes at `p`: RCX zero, or an
iteration's (`DataRepStosPre`). -/
abbrev RepStosStepPre [DataModel σ] (p : BitVec 64) (len : Nat) (s : X86.State σ) : Prop :=
  RepZeroPre p s ∨ DataRepStosPre p len s

/-- The precondition of one step of `rep movs` of `len` bytes at `p`: RCX zero, or an
iteration's (`DataRepMovsPre`). -/
abbrev RepMovsStepPre [DataModel σ] (p : BitVec 64) (len : Nat) (s : X86.State σ) : Prop :=
  RepZeroPre p s ∨ DataRepMovsPre p len s

/-- Direction-general precondition of one step of `rep movs` of `len` bytes at `p`: RCX zero, or
an iteration's (`DataRepMovsDirPre`, for either `DF = 0` or `DF = 1`). -/
abbrev RepMovsDirStepPre [DataModel σ] (p : BitVec 64) (len : Nat) (s : X86.State σ) : Prop :=
  RepZeroPre p s ∨ DataRepMovsDirPre p len s

variable {code : CodeMap} {n : Nat} {p : BitVec 64} {len : Nat} {pre : X86.State σ → Prop}

/-- One step of `rep stos`, from the library's step with RCX zero and its iteration under `pre`
(which has RCX not zero): either, with the repeat flag `repStepFlag`. -/
theorem StepEffectRep.repStosStep
    (hz : StepEffectRep (σ := σ) (RepZeroPre p) code (repZeroEffect p len) (fun _ => false))
    (hi : StepEffectRep (σ := σ) pre code (repStosIterEffect n p len) repIterFlag)
    (hrcx : ∀ s, pre s → rcx.read s ≠ 0) :
    StepEffectRep (σ := σ) (fun s => RepZeroPre p s ∨ pre s) code (repStosStepEffect n p len)
      repStepFlag := by
  rintro s h hcode (hpre | hpre)
  · obtain ⟨s', hstep, hready, hflag, hholds⟩ := hz s h hcode hpre
    exact ⟨s', hstep, hready, hflag.trans (repStepFlag_of_zero hpre.rcxZero).symm,
      repStosStepEffect_holds_zero hpre.rcxZero hholds (Operand.read_clearRep s _)
        (Operand.read_clearRep s _)⟩
  · obtain ⟨s', hstep, hready, hflag, hholds⟩ := hi s h hcode hpre
    have hne := hrcx s hpre
    refine ⟨s', hstep, hready, hflag.trans (repStepFlag_of_ne hne).symm, ?_⟩
    rwa [repStosStepEffect, ite_eq_right_of_eq_false _ _ (eq_false hne)]

/-- One step of `rep movs`, from the library's step with RCX zero and its iteration. -/
theorem StepEffectRep.repMovsStep
    (hz : StepEffectRep (σ := σ) (RepZeroPre p) code (repZeroEffect p len) (fun _ => false))
    (hi : StepEffectRep (σ := σ) pre code (repMovsIterEffect n p len) repIterFlag)
    (hrcx : ∀ s, pre s → rcx.read s ≠ 0) :
    StepEffectRep (σ := σ) (fun s => RepZeroPre p s ∨ pre s) code (repMovsStepEffect n p len)
      repStepFlag := by
  rintro s h hcode (hpre | hpre)
  · obtain ⟨s', hstep, hready, hflag, hholds⟩ := hz s h hcode hpre
    exact ⟨s', hstep, hready, hflag.trans (repStepFlag_of_zero hpre.rcxZero).symm,
      repMovsStepEffect_holds_zero hpre.rcxZero hholds (Operand.read_clearRep s _)
        (Operand.read_clearRep s _) (Operand.read_clearRep s _)⟩
  · obtain ⟨s', hstep, hready, hflag, hholds⟩ := hi s h hcode hpre
    have hne := hrcx s hpre
    refine ⟨s', hstep, hready, hflag.trans (repStepFlag_of_ne hne).symm, ?_⟩
    rwa [repMovsStepEffect, ite_eq_right_of_eq_false _ _ (eq_false hne)]

/-- One step of `rep stos` writes memory exactly as its effect says. -/
theorem StepExactRep.repStosStep
    (hz : StepExactRep (σ := σ) (RepZeroPre p) code (repZeroEffect p len))
    (hi : StepExactRep (σ := σ) pre code (repStosIterEffect n p len))
    (hrcx : ∀ s, pre s → rcx.read s ≠ 0) :
    StepExactRep (σ := σ) (fun s => RepZeroPre p s ∨ pre s) code
      (repStosStepEffect n p len) := by
  rintro s h hcode (hpre | hpre) s' hstep
  · rw [hz s h hcode hpre s' hstep, repStosStepEffect,
      ite_eq_left_of_eq_true _ _ (eq_true hpre.rcxZero)]
    rw [X86Proofs.applyWrites_external_of_noMem [⟨rdi, rdi.read s⟩, ⟨rcx, rcx.read s⟩] s
      fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> rfl]
    rfl
  · rw [hi s h hcode hpre s' hstep, repStosStepEffect,
      ite_eq_right_of_eq_false _ _ (eq_false (hrcx s hpre))]

/-- One step of `rep movs` writes memory exactly as its effect says. -/
theorem StepExactRep.repMovsStep
    (hz : StepExactRep (σ := σ) (RepZeroPre p) code (repZeroEffect p len))
    (hi : StepExactRep (σ := σ) pre code (repMovsIterEffect n p len))
    (hrcx : ∀ s, pre s → rcx.read s ≠ 0) :
    StepExactRep (σ := σ) (fun s => RepZeroPre p s ∨ pre s) code
      (repMovsStepEffect n p len) := by
  rintro s h hcode (hpre | hpre) s' hstep
  · rw [hz s h hcode hpre s' hstep, repMovsStepEffect,
      ite_eq_left_of_eq_true _ _ (eq_true hpre.rcxZero)]
    rw [X86Proofs.applyWrites_external_of_noMem
      [⟨rsi, rsi.read s⟩, ⟨rdi, rdi.read s⟩, ⟨rcx, rcx.read s⟩] s
      fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl <;> rfl]
    rfl
  · rw [hi s h hcode hpre s' hstep, repMovsStepEffect,
      ite_eq_right_of_eq_false _ _ (eq_false (hrcx s hpre))]

/-- Direction-general `StepEffectRep` for one step of `rep movs`. -/
theorem StepEffectRep.repMovsDirStep
    (hz : StepEffectRep (σ := σ) (RepZeroPre p) code (repZeroEffect p len) (fun _ => false))
    (hi : StepEffectRep (σ := σ) pre code (repMovsDirIterEffect n p len) repIterFlag)
    (hrcx : ∀ s, pre s → rcx.read s ≠ 0) :
    StepEffectRep (σ := σ) (fun s => RepZeroPre p s ∨ pre s) code (repMovsDirStepEffect n p len)
      repStepFlag := by
  rintro s h hcode (hpre | hpre)
  · obtain ⟨s', hstep, hready, hflag, hholds⟩ := hz s h hcode hpre
    exact ⟨s', hstep, hready, hflag.trans (repStepFlag_of_zero hpre.rcxZero).symm,
      repMovsDirStepEffect_holds_zero hpre.rcxZero hholds (Operand.read_clearRep s _)
        (Operand.read_clearRep s _) (Operand.read_clearRep s _)⟩
  · obtain ⟨s', hstep, hready, hflag, hholds⟩ := hi s h hcode hpre
    have hne := hrcx s hpre
    refine ⟨s', hstep, hready, hflag.trans (repStepFlag_of_ne hne).symm, ?_⟩
    rwa [repMovsDirStepEffect, ite_eq_right_of_eq_false _ _ (eq_false hne)]

/-- Direction-general `StepExactRep` for one step of `rep movs`. -/
theorem StepExactRep.repMovsDirStep
    (hz : StepExactRep (σ := σ) (RepZeroPre p) code (repZeroEffect p len))
    (hi : StepExactRep (σ := σ) pre code (repMovsDirIterEffect n p len))
    (hrcx : ∀ s, pre s → rcx.read s ≠ 0) :
    StepExactRep (σ := σ) (fun s => RepZeroPre p s ∨ pre s) code
      (repMovsDirStepEffect n p len) := by
  rintro s h hcode (hpre | hpre) s' hstep
  · rw [hz s h hcode hpre s' hstep, repMovsDirStepEffect,
      ite_eq_left_of_eq_true _ _ (eq_true hpre.rcxZero)]
    rw [X86Proofs.applyWrites_external_of_noMem
      [⟨rsi, rsi.read s⟩, ⟨rdi, rdi.read s⟩, ⟨rcx, rcx.read s⟩] s
      fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl <;> rfl]
    rfl
  · rw [hi s h hcode hpre s' hstep, repMovsDirStepEffect,
      ite_eq_right_of_eq_false _ _ (eq_false (hrcx s hpre))]

variable [DataModel σ] {L : List Reg}

/-- `movs`' precondition of a machine with a data model (`DataMovsPre`), carried over when the
instruction state agrees on RSI, RDI and DF. -/
theorem DataMovsPre.of_stateOf
    (hsi : ∀ s : X86.State σ, rsi.read (stateOf p (entriesOf L s) s.external) = rsi.read s)
    (hdi : ∀ s : X86.State σ, rdi.read (stateOf p (entriesOf L s) s.external) = rdi.read s)
    (hdf : ∀ s : X86.State σ,
      (Operand.df : Operand 1).read (stateOf p (entriesOf L s) s.external) =
        (Operand.df : Operand 1).read s) :
    ∀ s : X86.State σ, s.RIP = p → DataMovsPre p len (stateOf p (entriesOf L s) s.external) →
      DataMovsPre p len s := by
  rintro s hrip ⟨-, hd, hr, hw⟩
  have hd' := hdf s
  simp only [Operand.read_df] at hd'
  rw [hsi] at hr
  rw [hdi] at hw
  exact ⟨hrip, by unfold DirectionFlagClear; rw [← hd']; exact hd,
    hr.of_external_eq (stateOf_external _ _ _).symm,
    hw.of_external_eq (stateOf_external _ _ _).symm⟩

/-- `rep stos`'s step precondition when the instruction state agrees on RDI, RCX and DF. -/
theorem RepStosStepPre.of_stateOf
    (hdi : ∀ s : X86.State σ, rdi.read (stateOf p (entriesOf L s) s.external) = rdi.read s)
    (hci : ∀ s : X86.State σ, rcx.read (stateOf p (entriesOf L s) s.external) = rcx.read s)
    (hdf : ∀ s : X86.State σ,
      (Operand.df : Operand 1).read (stateOf p (entriesOf L s) s.external) =
        (Operand.df : Operand 1).read s) :
    ∀ s : X86.State σ, s.RIP = p →
      RepStosStepPre p len (stateOf p (entriesOf L s) s.external) →
      RepStosStepPre p len s := by
  rintro s hrip (⟨-, hz⟩ | ⟨⟨-, hd, hw⟩, hc⟩)
  · exact .inl ⟨hrip, hci s ▸ hz⟩
  · have hd' := hdf s
    simp only [Operand.read_df] at hd'
    rw [hdi] at hw
    exact .inr ⟨⟨hrip, by unfold DirectionFlagClear; rw [← hd']; exact hd,
      hw.of_external_eq (stateOf_external _ _ _).symm⟩, hci s ▸ hc⟩

/-- `rep movs`'s step precondition when the instruction state agrees on RSI, RDI, RCX and DF. -/
theorem RepMovsStepPre.of_stateOf
    (hsi : ∀ s : X86.State σ, rsi.read (stateOf p (entriesOf L s) s.external) = rsi.read s)
    (hdi : ∀ s : X86.State σ, rdi.read (stateOf p (entriesOf L s) s.external) = rdi.read s)
    (hci : ∀ s : X86.State σ, rcx.read (stateOf p (entriesOf L s) s.external) = rcx.read s)
    (hdf : ∀ s : X86.State σ,
      (Operand.df : Operand 1).read (stateOf p (entriesOf L s) s.external) =
        (Operand.df : Operand 1).read s) :
    ∀ s : X86.State σ, s.RIP = p →
      RepMovsStepPre p len (stateOf p (entriesOf L s) s.external) →
      RepMovsStepPre p len s := by
  rintro s hrip (⟨-, hz⟩ | ⟨h, hc⟩)
  · exact .inl ⟨hrip, hci s ▸ hz⟩
  · exact .inr ⟨DataMovsPre.of_stateOf hsi hdi hdf s hrip h, hci s ▸ hc⟩

/-- Direction-general `movs` precondition carried over when the instruction state agrees on
RSI and RDI. -/
theorem DataMovsDirPre.of_stateOf
    (hsi : ∀ s : X86.State σ, rsi.read (stateOf p (entriesOf L s) s.external) = rsi.read s)
    (hdi : ∀ s : X86.State σ, rdi.read (stateOf p (entriesOf L s) s.external) = rdi.read s) :
    ∀ s : X86.State σ, s.RIP = p → DataMovsDirPre p len (stateOf p (entriesOf L s) s.external) →
      DataMovsDirPre p len s := by
  rintro s hrip ⟨-, hr, hw⟩
  rw [hsi] at hr
  rw [hdi] at hw
  exact ⟨hrip, hr.of_external_eq (stateOf_external _ _ _).symm,
    hw.of_external_eq (stateOf_external _ _ _).symm⟩

/-- Direction-general `rep movs` step precondition carried over when the instruction state agrees
on RSI, RDI and RCX. -/
theorem RepMovsDirStepPre.of_stateOf
    (hsi : ∀ s : X86.State σ, rsi.read (stateOf p (entriesOf L s) s.external) = rsi.read s)
    (hdi : ∀ s : X86.State σ, rdi.read (stateOf p (entriesOf L s) s.external) = rdi.read s)
    (hci : ∀ s : X86.State σ, rcx.read (stateOf p (entriesOf L s) s.external) = rcx.read s) :
    ∀ s : X86.State σ, s.RIP = p →
      RepMovsDirStepPre p len (stateOf p (entriesOf L s) s.external) →
      RepMovsDirStepPre p len s := by
  rintro s hrip (⟨-, hz⟩ | ⟨h, hc⟩)
  · exact .inl ⟨hrip, hci s ▸ hz⟩
  · exact .inr ⟨DataMovsDirPre.of_stateOf hsi hdi s hrip h, hci s ▸ hc⟩

end Steps

end Step

/-- One iteration of `rep stosw` encoded with `66 F3 AB` (operand-size prefix first). -/
theorem rep_stosw_66_iter_effect_step_data {σ : Type} [PhysicalMemory σ] [inst : Bindings]
    [X86.Helpers.Translate_Linear_To_Physical.Semantics σ]
    [X86.Helpers.Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ] [StringModel σ]
    (hstride : Prelude.UnitStringStride inst) (p : BitVec 64) :
    StepEffectRep (σ := σ) (DataRepStosPre p 2) (codeRange p [0x66, 0xF3, 0xAB])
      (repStosIterEffect 16 p 3) repIterFlag :=
  StepEffectRep.of_repStos (n := 16) (by decide) (by decide) (fun _ h => h)
    fun s h hcode hpre => by
      have hp := hpre.rip
      subst hp
      exact rep_stosw_step_data hstride s h [0x66, 0xF3]
        (by simp [scanPrefix_66, scanPrefix_f3]) (by simp) rfl rfl rfl rfl rfl rfl
        hpre.df hcode.bytesAt (by simpa using hcode.below (by simp) (by simp)) hpre.rcx hpre.write

/-- Exact external memory after one iteration of `rep stosw` (`66 F3 AB`). -/
theorem rep_stosw_66_iter_effect_exact_data {σ : Type} [PhysicalMemory σ] [inst : Bindings]
    [X86.Helpers.Translate_Linear_To_Physical.Semantics σ]
    [X86.Helpers.Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ] [StringModel σ]
    (hstride : Prelude.UnitStringStride inst) (p : BitVec 64) :
    StepExactRep (σ := σ) (DataRepStosPre p 2) (codeRange p [0x66, 0xF3, 0xAB])
      (repStosIterEffect 16 p 3) :=
  StepExactRep.of_repStos fun s h hcode hpre => by
    have hp := hpre.rip
    subst hp
    exact rep_stosw_step_data hstride s h [0x66, 0xF3]
      (by simp [scanPrefix_66, scanPrefix_f3]) (by simp) rfl rfl rfl rfl rfl rfl
      hpre.df hcode.bytesAt (by simpa using hcode.below (by simp) (by simp)) hpre.rcx hpre.write

/-- Zero-count step of `rep stosw` (`66 F3 AB`). -/
theorem rep_stosw_66_zero_effect_step_data {σ : Type} [PhysicalMemory σ] [Bindings]
    [X86.Helpers.Translate_Linear_To_Physical.Semantics σ]
    [X86.Helpers.Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [StringModel σ]
    (p : BitVec 64) :
    StepEffectRep (σ := σ) (RepZeroPre p) (codeRange p [0x66, 0xF3, 0xAB]) (repZeroEffect p 3)
      (fun _ => false) :=
  StepEffectRep.of_repZero fun s h hcode hpre => by
    have hp := hpre.rip
    subst hp
    exact rep_stosw_step_zero_data s h [0x66, 0xF3]
      (by simp [scanPrefix_66, scanPrefix_f3]) (by simp) rfl rfl rfl rfl rfl rfl
      hcode.bytesAt (by simpa using hcode.below (by simp) (by simp)) hpre.rcxZero

/-- Exact external memory after a zero-count step of `rep stosw` (`66 F3 AB`). -/
theorem rep_stosw_66_zero_effect_exact_data {σ : Type} [PhysicalMemory σ] [Bindings]
    [X86.Helpers.Translate_Linear_To_Physical.Semantics σ]
    [X86.Helpers.Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [StringModel σ]
    (p : BitVec 64) :
    StepExactRep (σ := σ) (RepZeroPre p) (codeRange p [0x66, 0xF3, 0xAB]) (repZeroEffect p 3) :=
  StepExactRep.of_repZero fun s h hcode hpre => by
    have hp := hpre.rip
    subst hp
    exact rep_stosw_step_zero_data s h [0x66, 0xF3]
      (by simp [scanPrefix_66, scanPrefix_f3]) (by simp) rfl rfl rfl rfl rfl rfl
      hcode.bytesAt (by simpa using hcode.below (by simp) (by simp)) hpre.rcxZero

end X86Proofs.Lift
