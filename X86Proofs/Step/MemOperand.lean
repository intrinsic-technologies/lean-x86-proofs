import X86Proofs.Step.DecodeAt
import X86Proofs.Step.Address

/-!
# Instructions with a memory operand: decoding and the address after the prefixes

Shared by the step theorems of the memory forms (`Instructions/<Op>/Generated/{RM,MR,…}`,
`Instructions/Call`), which hold for any prefix list `pre` the prefix scan covers and any
addressing shape `am`: the instruction is `pre ++ op :: am.modrm reg :: am.tail` (then any
immediate bytes).

- `AddrContext.rex`, `AddrContext.osz`, `AddrContext.oszRex`, `AddrContext.rep`,
  `AddrContext.repRex`, `AddrContext.repne`, `AddrContext.repneRex`: the decode contexts after a
  REX prefix, `66`, `66` then REX, `F3`, `F3` then REX, `F2`, and `F2` then REX give what the
  address computation reads.
- `decodeLegacy0_run_of_modrm_at`: `Decode_Legacy_0` on the opcode at offset `j` of the instruction
  and the ModRM byte after it, for any opcode decoder (`j` is the number of prefix bytes, as
  `step_scan_legacy0` hands over); `decodeLegacy1_run_of_modrm_at`: the same for `Decode_Legacy_1`
  on the second byte of a `0F` opcode; `decodeLegacy1_run_of_modrm_at_controls`: the same, with
  the opcode decoder also given that the state it starts from has the control registers and
  CPUID configuration of the step's start (an SSE decoder needs the SSE or SSE2 CPUID feature);
  `decodeLegacy1_run_of_modrm_at_controls_partial`: that, for a decoder that may diverge;
  `decodeLegacy1_run_at`: `Decode_Legacy_1` on a `0F` opcode without ModRM (EMMS).
- `getElem?_pre_op`, `getElem?_pre_modrm`, `getElem?_pre_tail`, `getElem?_pre_imm`: the bytes of
  `pre ++ op :: modrm :: rest` by offset (`getElem?_pre_imm`: an immediate after the address bytes);
  `getElem?_pre_esc_op`, `getElem?_pre_esc_modrm`: those of `pre ++ 0x0F :: op :: modrm :: rest`.
- `memAlu_ea`: `Effective_Address` for `am` at offset `pre.length + 2`, run where the decoder leaves
  it; `memAlu_ea_seg`: the same with any segment prefix (`SegAddrContext`; the segment is
  `ctxSegment`); `SegAddrContext.seg_legacy`, `SegAddrContext.seg_rex`: the contexts after an FS or
  GS prefix (and REX); `AddrContext.withSeg`: any context above behind an FS or GS prefix
  (`scanContext_seg_cons`), `segAddr_withSeg` its linear address; `MoffsContext.withSeg`: the same
  for a `moffs` operand (`SegMoffsContext`; `MoffsContext.withAsz` behind `67`,
  `SegMoffsContext32`); `AddrContext.withLock`: any context above behind a
  LOCK prefix (`scanContext_lock_cons`); `AddrContext.withAsz`, `SegAddrContext.withAsz`: behind
  an address-size prefix (`scanContext_asz_cons`), `segAddr_withAsz` its linear address;
  `memAlu_ea32_seg`: `memAlu_ea_seg` at address size 32 (the offset is `AddrMode.offset32`);
  `memAlu_dataReady`: the data-access facts of every state the step passes through before memory
  changes; `memAlu_lockReady` the same for `LockReady` (a
  locked access).
- `add_tail_imm`: the address after the ModRM tail and an immediate byte.

For any machine with a memory model and a data model: `memAlu_ea_seg_data`, `memAlu_ea32_seg_data`
(the segment is `effSegment ctx` of SS or DS), `memAlu_dataReady_data`, and
`memAlu_segAccess_data` with `SegAccess.eff`: the access through that segment is at `segAddr`.
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

/-- The REX context gives what the address computation reads, if REX.X and REX.B are the
shape's. -/
theorem AddrContext.rex (seg : Segment) (rex : BitVec 8) (am : AddrMode)
    (hx : rexX rex = am.rexX) (hb : rexB rex = am.rexB) : AddrContext (rexContext seg rex) am :=
  ⟨rfl, rfl, rfl, rfl, hb, hx⟩

/-- The decode context after `66` (no REX) gives what the address computation reads, if the shape
needs neither REX.X nor REX.B. -/
theorem AddrContext.osz (seg : Segment) (am : AddrMode) (hx : am.rexX = 0) (hb : am.rexB = 0) :
    AddrContext (oszContext seg) am :=
  ⟨rfl, rfl, rfl, rfl, hb.symm, hx.symm⟩

/-- The decode context after `66` and a REX prefix gives what the address computation reads, if
REX.X and REX.B are the shape's. -/
theorem AddrContext.oszRex (seg : Segment) (rex : BitVec 8) (am : AddrMode)
    (hx : rexX rex = am.rexX) (hb : rexB rex = am.rexB) : AddrContext (oszRexContext seg rex) am :=
  ⟨rfl, rfl, rfl, rfl, hb, hx⟩

/-- The decode context after `F3` (no REX) gives what the address computation reads, if the shape
needs neither REX.X nor REX.B. -/
theorem AddrContext.rep (seg : Segment) (am : AddrMode) (hx : am.rexX = 0) (hb : am.rexB = 0) :
    AddrContext (repContext seg) am :=
  ⟨rfl, rfl, rfl, rfl, hb.symm, hx.symm⟩

/-- The decode context after `F3` and a REX prefix gives what the address computation reads, if
REX.X and REX.B are the shape's. -/
theorem AddrContext.repRex (seg : Segment) (rex : BitVec 8) (am : AddrMode)
    (hx : rexX rex = am.rexX) (hb : rexB rex = am.rexB) : AddrContext (repRexContext seg rex) am :=
  ⟨rfl, rfl, rfl, rfl, hb, hx⟩

/-- The decode context after `66 F3` (no REX) gives what the address computation reads, if the
shape needs neither REX.X nor REX.B. -/
theorem AddrContext.oszRep (seg : Segment) (segs : PrefixSegments) (am : AddrMode)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : AddrContext (scanContext seg segs [0x66, 0xF3]) am :=
  ⟨rfl, rfl, rfl, rfl, hb.symm, hx.symm⟩

/-- The decode context after `F2` (no REX) gives what the address computation reads, if the shape
needs neither REX.X nor REX.B. -/
theorem AddrContext.repne (seg : Segment) (am : AddrMode) (hx : am.rexX = 0) (hb : am.rexB = 0) :
    AddrContext (repneContext seg) am :=
  ⟨rfl, rfl, rfl, rfl, hb.symm, hx.symm⟩

/-- The decode context after `F2` and a REX prefix gives what the address computation reads, if
REX.X and REX.B are the shape's. -/
theorem AddrContext.repneRex (seg : Segment) (rex : BitVec 8) (am : AddrMode)
    (hx : rexX rex = am.rexX) (hb : rexB rex = am.rexB) :
    AddrContext (repneRexContext seg rex) am :=
  ⟨rfl, rfl, rfl, rfl, hb, hx⟩

/-- The decode context after a segment prefix for a ready segment `sr` (no REX) gives what the
address computation reads, if the shape needs neither REX.X nor REX.B. -/
theorem SegAddrContext.seg_legacy (seg sr : X86.Helpers.Segment) (hsr : SegReady sr)
    (am : AddrMode) (hx : am.rexX = 0) (hb : am.rexB = 0) : SegAddrContext (segContext seg sr) am :=
  ⟨fun _ => hsr, rfl, rfl, rfl, hb.symm, hx.symm⟩

/-- The decode context after a segment prefix for a ready segment `sr` and a REX prefix gives what
the address computation reads, if REX.X and REX.B are the shape's. -/
theorem SegAddrContext.seg_rex (seg sr : X86.Helpers.Segment) (hsr : SegReady sr) (rex : BitVec 8)
    (am : AddrMode) (hx : rexX rex = am.rexX) (hb : rexB rex = am.rexB) :
    SegAddrContext (segRexContext seg sr rex) am :=
  ⟨fun _ => hsr, rfl, rfl, rfl, hb, hx⟩

@[simp] theorem segAddr_segContext (seg sr : X86.Helpers.Segment) (a : BitVec 64) :
    segAddr (segContext seg sr) a = segBase sr + a := rfl

@[simp] theorem segAddr_segRexContext (seg sr : X86.Helpers.Segment) (rex : BitVec 8)
    (a : BitVec 64) : segAddr (segRexContext seg sr rex) a = segBase sr + a := rfl

/-- A context that gives what the address computation reads, with an FS/GS prefix for a ready
segment `sr` in front (`withSeg`, `scanContext_seg_cons`): any of the prefix shapes above (REX,
`66`, `F3`, …) behind a segment override. -/
theorem AddrContext.withSeg {ctx : Instruction_Context} {am : AddrMode} (h : AddrContext ctx am)
    {sr : X86.Helpers.Segment} (hsr : SegReady sr) : SegAddrContext (withSeg ctx sr) am :=
  ⟨fun _ => hsr, h.mode64, h.b4, h.x4, h.b3, h.x3⟩

/-- A context that gives what the address computation reads still does with a LOCK prefix in front
(`withLock`, `scanContext_lock_cons`). -/
theorem AddrContext.withLock {ctx : Instruction_Context} {am : AddrMode} (h : AddrContext ctx am) :
    AddrContext (withLock ctx) am :=
  ⟨h.seg, h.mode64, h.b4, h.x4, h.b3, h.x3⟩

/-- A context that gives what the address computation reads still does with an address-size
prefix in front (`withAsz`, `scanContext_asz_cons`). -/
theorem AddrContext.withAsz {ctx : Instruction_Context} {am : AddrMode} (h : AddrContext ctx am) :
    AddrContext (withAsz ctx) am :=
  ⟨h.seg, h.mode64, h.b4, h.x4, h.b3, h.x3⟩

/-- `AddrContext.withAsz` for a context that may have a segment override. -/
theorem SegAddrContext.withAsz {ctx : Instruction_Context} {am : AddrMode}
    (h : SegAddrContext ctx am) : SegAddrContext (withAsz ctx) am :=
  ⟨h.seg, h.mode64, h.b4, h.x4, h.b3, h.x3⟩

@[simp] theorem segAddr_withAsz (ctx : Instruction_Context) (a : BitVec 64) :
    segAddr (withAsz ctx) a = segAddr ctx a := rfl

@[simp] theorem segAddr_withSeg (ctx : Instruction_Context) (sr : X86.Helpers.Segment)
    (a : BitVec 64) : segAddr (withSeg ctx sr) a = segBase sr + a := rfl

/-- A context that gives what a `moffs` operand's address reads (`MoffsContext`), with an FS/GS
prefix for a ready segment `sr` in front (`withSeg`). -/
theorem MoffsContext.withSeg {ctx : Instruction_Context} {ds : X86.Helpers.Segment}
    (h : MoffsContext ctx ds) {sr : X86.Helpers.Segment} (hsr : SegReady sr) :
    SegMoffsContext (withSeg ctx sr) ds :=
  ⟨h.addr, fun _ => hsr, h.mode64, fun hs => Bool.noConfusion hs⟩

/-- A context that gives what a `moffs` operand's address reads (`MoffsContext`), behind an
address-size prefix (`withAsz`): its facts at address size 32. -/
theorem MoffsContext.withAsz {ctx : Instruction_Context} {ds : X86.Helpers.Segment}
    (h : MoffsContext ctx ds) : SegMoffsContext32 (withAsz ctx) ds :=
  ⟨rfl, fun hs => absurd (h.seg.symm.trans hs) Bool.false_ne_true, h.mode64, fun _ => h.segment⟩

/-- The address computation of `am` at offset `pre.length + 2` of the instruction
`pre ++ op :: am.modrm reg :: (am.tail ++ rest)`, run where the decoder leaves it (after
`pre.length + 3` fetches): it fetches `am.tail` and returns `am`'s offset, segment, the address
after the tail and whether the operand is RIP-relative. -/
theorem memAlu_ea [Bindings] (s : RamState) (h : ReadyToStep s) (pre : List UInt8) (op : UInt8)
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid) (rest : List UInt8)
    (ctx : Instruction_Context) (hctx : AddrContext ctx am)
    (hcode : BytesAt s s.RIP (pre ++ op :: am.modrm reg :: (am.tail ++ rest)))
    (hlow : s.RIP.toNat + (pre ++ op :: am.modrm reg :: (am.tail ++ rest)).length ≤ 2^32)
    (h15 : pre.length + 2 + am.tail.length ≤ 15) :
    (Effective_Address 64 ctx am.mod am.rm 1 (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2)))).run
        (afterFetches (beforeFetch s) (pre.length + 3)) =
      (.ok (am.offset (beforeFetch s), flatData am.isStack,
        BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length)), am.isRip, am.baseUsesRsp),
        afterFetches (beforeFetch s) (pre.length + 3 + am.tail.length)) := by
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP
      (pre ++ op :: am.modrm reg :: (am.tail ++ rest)) := hcode
  refine effectiveAddress_run (beforeFetch s) (pre.length + 3) h.fetchReady h.ram.cpu.ds h.ram.cpu.ss am
    hv ctx hctx hc hlow (pre.length + 2) (fun j hj => ?_) (by simp; omega) h15
  rw [getElem?_pre_tail, List.getElem?_append_left hj]

/-- `memAlu_ea` with any segment prefix (`SegAddrContext`): the segment returned is
`ctxSegment ctx am.isStack` (FS or GS after a segment prefix, else the flat segment). -/
theorem memAlu_ea_seg [Bindings] (s : RamState) (h : ReadyToStep s) (pre : List UInt8) (op : UInt8)
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid) (rest : List UInt8)
    (ctx : Instruction_Context) (hctx : SegAddrContext ctx am)
    (hcode : BytesAt s s.RIP (pre ++ op :: am.modrm reg :: (am.tail ++ rest)))
    (hlow : s.RIP.toNat + (pre ++ op :: am.modrm reg :: (am.tail ++ rest)).length ≤ 2^32)
    (h15 : pre.length + 2 + am.tail.length ≤ 15) :
    (Effective_Address 64 ctx am.mod am.rm 1 (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2)))).run
        (afterFetches (beforeFetch s) (pre.length + 3)) =
      (.ok (am.offset (beforeFetch s), ctxSegment ctx am.isStack,
        BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length)), am.isRip, am.baseUsesRsp),
        afterFetches (beforeFetch s) (pre.length + 3 + am.tail.length)) := by
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP
      (pre ++ op :: am.modrm reg :: (am.tail ++ rest)) := hcode
  refine effectiveAddress_run_seg (beforeFetch s) (pre.length + 3) h.fetchReady h.ram.cpu.ds h.ram.cpu.ss
    am hv ctx hctx hc hlow (pre.length + 2) (fun j hj => ?_) (by simp; omega) h15
  rw [getElem?_pre_tail, List.getElem?_append_left hj]

/-- `memAlu_ea_seg` at address size 32 (an address-size prefix): `Effective_Address` returns
`am.offset32` (`handleRIPRelativeAddress_addrMode32_run` turns it into `am.addr32`). -/
theorem memAlu_ea32_seg [Bindings] (s : RamState) (h : ReadyToStep s) (pre : List UInt8)
    (op : UInt8) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid) (rest : List UInt8)
    (ctx : Instruction_Context) (hctx : SegAddrContext ctx am)
    (hcode : BytesAt s s.RIP (pre ++ op :: am.modrm reg :: (am.tail ++ rest)))
    (hlow : s.RIP.toNat + (pre ++ op :: am.modrm reg :: (am.tail ++ rest)).length ≤ 2^32)
    (h15 : pre.length + 2 + am.tail.length ≤ 15) :
    (Effective_Address 32 ctx am.mod am.rm 1 (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2)))).run
        (afterFetches (beforeFetch s) (pre.length + 3)) =
      (.ok (am.offset32 (beforeFetch s), ctxSegment ctx am.isStack,
        BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length)), am.isRip, am.baseUsesRsp),
        afterFetches (beforeFetch s) (pre.length + 3 + am.tail.length)) := by
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP
      (pre ++ op :: am.modrm reg :: (am.tail ++ rest)) := hcode
  refine effectiveAddress32_run_seg (beforeFetch s) (pre.length + 3) h.fetchReady h.ram.cpu.ds h.ram.cpu.ss
    am hv ctx hctx hc hlow (pre.length + 2) (fun j hj => ?_) (by simp; omega) h15
  rw [getElem?_pre_tail, List.getElem?_append_left hj]

/-- Every state a step passes through before memory changes (after any number of fetches) has
the data-access facts. -/
theorem memAlu_dataReady [Bindings] {s : RamState} (h : ReadyToStep s) (k : Nat) :
    DataReady (afterFetches (beforeFetch s) k) :=
  h.dataReady.of_sameControls ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl rfl rfl rfl rfl h.ram.memory.tables

/-- What a locked access needs (`LockReady`) holds in every state a step passes through before
memory changes. -/
theorem memAlu_lockReady {σ : Type} [Bindings] {s : X86.State σ} {lin : BitVec 64} {len : Nat}
    (h : LockReady s lin len) (k : Nat) : LockReady (afterFetches (beforeFetch s) k) lin len :=
  h.of_sameControls ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The address after the ModRM tail and the immediate byte: `next + 1`. -/
theorem add_tail_imm (r : BitVec 64) (a : Nat) :
    BitVec.add (BitVec.add r (BitVec.ofNat 64 a)) 1#64 = BitVec.add r (BitVec.ofNat 64 (a + 1)) :=
  add_ofNat_add r a 1

/-! ### For any machine

The same facts for any machine with a memory model and a data model. Without a segment prefix the
operand goes through the null data segment of SS or DS, which is flat on every machine
(`SegAccess.nullData`); after an FS or GS prefix, through that segment. `effSegment` is both. -/

section Generic

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

/-- A data access through the segment `Get_Effective_Segment` picks for default segment `seg`
(`effSegment ctx seg`) is at `segAddr ctx off`, on any machine: through the null data segment of
`seg` (flat) without a segment prefix, through the ready override segment (FS or GS) with one. -/
theorem SegAccess.eff {ctx : Instruction_Context}
    (h : ctx.seg_prefix_present = true → SegReady ctx.segment) (seg : Segment)
    (hcode : seg.is_code.isSome) (hmode : seg.is_64bit_mode_data_segment.isSome) (off : BitVec 64) :
    SegAccess (effSegment ctx seg) off (segAddr ctx off) := by
  unfold effSegment segAddr
  cases hs : ctx.seg_prefix_present
  · exact SegAccess.nullData seg hcode hmode off
  · exact (h hs).access off

/-- `memAlu_ea_seg` for any machine: the segment returned is `effSegment ctx` of SS or DS (the
override segment after a segment prefix, else the null data segment of SS or DS). -/
theorem memAlu_ea_seg_data [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s)
    (pre : List UInt8) (op : UInt8) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (rest : List UInt8) (ctx : Instruction_Context) (hctx : SegAddrContext ctx am)
    (hcode : BytesAt s s.RIP (pre ++ op :: am.modrm reg :: (am.tail ++ rest)))
    (hlow : s.RIP.toNat + (pre ++ op :: am.modrm reg :: (am.tail ++ rest)).length ≤
      memoryLimit σ)
    (h15 : pre.length + 2 + am.tail.length ≤ 15) :
    (Effective_Address 64 ctx am.mod am.rm 1
        (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2)))).run
        (afterFetches (beforeFetch s) (pre.length + 3)) =
      (.ok (am.offset (beforeFetch s), effSegment ctx (if am.isStack = true then s.SS else s.DS),
        BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length)), am.isRip,
        am.baseUsesRsp),
        afterFetches (beforeFetch s) (pre.length + 3 + am.tail.length)) := by
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP
      (pre ++ op :: am.modrm reg :: (am.tail ++ rest)) := hcode
  refine effectiveAddress_run_of_segment (beforeFetch s) (pre.length + 3) h.fetchReady am hv ctx
    hctx (fun b => effSegment ctx (if b = true then s.SS else s.DS)) (fun _ => rfl) hc hlow
    (pre.length + 2) (fun j hj => ?_) (by simp; omega) h15
  rw [getElem?_pre_tail, List.getElem?_append_left hj]

/-- `memAlu_ea_seg_data` at address size 32 (an address-size prefix): `Effective_Address` returns
`am.offset32`. -/
theorem memAlu_ea32_seg_data [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s)
    (pre : List UInt8) (op : UInt8) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (rest : List UInt8) (ctx : Instruction_Context) (hctx : SegAddrContext ctx am)
    (hcode : BytesAt s s.RIP (pre ++ op :: am.modrm reg :: (am.tail ++ rest)))
    (hlow : s.RIP.toNat + (pre ++ op :: am.modrm reg :: (am.tail ++ rest)).length ≤
      memoryLimit σ)
    (h15 : pre.length + 2 + am.tail.length ≤ 15) :
    (Effective_Address 32 ctx am.mod am.rm 1
        (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2)))).run
        (afterFetches (beforeFetch s) (pre.length + 3)) =
      (.ok (am.offset32 (beforeFetch s),
        effSegment ctx (if am.isStack = true then s.SS else s.DS),
        BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length)), am.isRip,
        am.baseUsesRsp),
        afterFetches (beforeFetch s) (pre.length + 3 + am.tail.length)) := by
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP
      (pre ++ op :: am.modrm reg :: (am.tail ++ rest)) := hcode
  refine effectiveAddress32_run_of_segment (beforeFetch s) (pre.length + 3) h.fetchReady am hv
    ctx hctx (fun b => effSegment ctx (if b = true then s.SS else s.DS)) (fun _ => rfl) hc hlow
    (pre.length + 2) (fun j hj => ?_) (by simp; omega) h15
  rw [getElem?_pre_tail, List.getElem?_append_left hj]

/-- `memAlu_dataReady` for any machine: every state a step passes through before memory changes
(after any number of fetches) is ready for a data access. -/
theorem memAlu_dataReady_data [Bindings] [MemoryModel σ] [DataModel σ] {s : X86.State σ}
    (h : ReadyToStep s) (k : Nat) : DataModel.DataReady (afterFetches (beforeFetch s) k) :=
  DataModel.dataReady_of_fixedPart (DataModel.modelReady_dataReady h.model)
    (by simp only [fixedPart, afterFetches, beforeFetch, resetStepFields]) rfl

/-- The access through the segment `memAlu_ea_seg_data` returns: at `segAddr ctx off`, on any
machine (SS and DS can carry a data access in a state ready to step). -/
theorem memAlu_segAccess_data [Bindings] [MemoryModel σ] [DataModel σ] {s : X86.State σ}
    (h : ReadyToStep s) {ctx : Instruction_Context} {am : AddrMode}
    (hctx : SegAddrContext ctx am) (off : BitVec 64) :
    SegAccess (effSegment ctx (if am.isStack = true then s.SS else s.DS)) off (segAddr ctx off) :=
  SegAccess.eff hctx.seg _ (DataModel.modelReady_segments h.model am.isStack).1
    (DataModel.modelReady_segments h.model am.isStack).2 off

/-- `SegAccess.eff` for the segment of an operand's default segment register (SS for a stack
base, else DS) in a state ready to step. -/
theorem SegAccess.eff_ready [Bindings] [MemoryModel σ] [DataModel σ] {s : X86.State σ}
    (h : ReadyToStep s) {ctx : Instruction_Context}
    (hctx : ctx.seg_prefix_present = true → SegReady ctx.segment) (isStack : Bool)
    (off : BitVec 64) :
    SegAccess (effSegment ctx (if isStack = true then s.SS else s.DS)) off (segAddr ctx off) :=
  SegAccess.eff hctx _ (DataModel.modelReady_segments h.model isStack).1
    (DataModel.modelReady_segments h.model isStack).2 off

end Generic

end X86Proofs
