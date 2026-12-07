import X86Proofs.VM.Frame
import X86Proofs.Program.ImageSections
import X86Proofs.Refine.Lemma.Output

/-!
# A statement adapter: a frame contract as a routine statement

A routine statement says, in lean-x86's terms: from a
machine state `initial` with `MachineRamUnitStrideDecodable` and `SupportedIntegerMachineState`,
and a valid call (`ValidCall`: the program loaded, RIP at the routine, DF clear, `Stack.Valid` for
the routine's stack budget, the stack avoiding the program and the page tables
(`InProgram a ∨ pageTables.Contains a.toNat`), a return address in the slot at RSP below 4 GiB and
outside the program, and the inputs and output in memory), the routine returns at a unique final
state: a supported machine state with
`MachineRamUnitStrideDecodable`, RBX, RBP and R12–R15 as at entry, DF clear, memory changed only
in the output and the stack region, and the output the model's.

`Satisfies.sysVRoutine` gives that conclusion from a frame contract (`FrameInfo.withFrame`,
`VM/Frame.lean`) in one application: it builds the frame's `Pre` of the call's activation
`Activation.ofEntry initial stackBytes ret` (`FrameInfo.Pre.of_statement`), the regions' hypothesis
(`Activation.ofEntry_outside`), runs `Satisfies.routine_exit`, and states its conclusion in the
statements' order, with the output as the caller's `result`, which it derives from the core's
`post` (`hresult`). What a statement supplies:

- the machine: `hdecodable` (the statement's `hBindings`), `EntryReady` (from `hMachine`,
  `hBindings` and the program's loading: `CodeSections.entryReady` for a `fetchByte` loading,
  `EntryReady.of_decodable` for a code map's, `Program/ImageSections.lean`);
- the program's addresses: `hcode`, every code byte's address in the statement's `inProgram`
  (`CodeSections.inProgram` for ChaCha20Poly1305's and P256's `InProgram`);
- the call: RIP, DF, `Stack.Valid`, the stack's avoidance (needed only when the frame writes the
  stack below RSP, `0 < m.window`), the return address (the statement's `ValidReturnAddress`,
  destructured), and that the stack region is one of the statement's regions (or empty);
- the core: its footprint inside the statement's regions, its `pre`, and the result from its
  `post` (`readRegion_of_hasBytes` and `Refine.word64At_of_memLoad`, `Refine/Lemma/Output.lean`);
- literals, by `decide`: the page-table region holds the entries `[0x1000, 0x2020)`, the frame's
  window fits the stack, and the frame's and signature's facts `Satisfies.routine` asks.

`BareMetalLiftExamples/Fib/Stage6Theorem.lean` uses it for the exit clauses of Sha2's and P256's
statements, and `X86ProofsTest/VM/SysVRoutine.lean` against ChaCha20Poly1305's.
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift Prelude

/-- An address not apart from the page-table entries (`[0x1000, 0x1008)` and `[0x2000, 0x2020)`)
lies in a region that holds `[0x1000, 0x2020)`: a statement's page tables (ChaCha20Poly1305's
`⟨0x1000, 0x1020⟩`, Sha2's and P256's `⟨0x1000, 0x2000⟩`). -/
theorem contains_of_not_pageTableEntriesApart {pageTables : MemoryRegion}
    (h : pageTables.start ≤ 0x1000 ∧ 0x2020 ≤ pageTables.start + pageTables.size) {a : Nat}
    (ha : ¬ PageTableEntriesApart a 1) : pageTables.Contains a := by
  rw [Refine.contains_iff]
  simp only [PageTableEntriesApart] at ha
  omega

/-- `Pre` of a function with frame `m`, on code `code`, of the activation
`Activation.ofEntry s stackBytes ret` of a System V call at `s`, from a routine statement's facts:

- every code byte's address is in the statement's program (`hcode`), and its page-table region
  holds the entries (`htables`, decidable);
- the stack valid for `stackBytes` (`Stack.Valid`), at least the frame's window, and, when the
  frame writes below RSP (`0 < m.window`), avoiding the program and the page tables (`havoid`);
- the return address `ret` in the slot at RSP, below 4 GiB and outside the program (`hret`, a
  statement's `ValidReturnAddress` once its address is named);
- DF clear.

With a window, `FrameInfo.Pre.of_sysV`; without, the window is vacuous and nothing is asked of the
stack's bytes but the return slot's. -/
theorem FrameInfo.Pre.of_statement {m : FrameInfo} {code : CodeMap} {s : RamState}
    {stackBytes : Nat} {ret : BitVec 64} {inProgram : BitVec 64 → Prop}
    {pageTables : MemoryRegion} (hcode : ∀ x ∈ code, inProgram x.1)
    (htables : pageTables.start ≤ 0x1000 ∧ 0x2020 ≤ pageTables.start + pageTables.size)
    (hstack : Stack.Valid s stackBytes) (hwindow : m.window ≤ stackBytes)
    (havoid : 0 < m.window →
      (Stack.region s stackBytes).Avoids fun a => inProgram a ∨ pageTables.Contains a.toNat)
    (hret : (Stack.returnSlot s).Word64At s.external ret ∧ ret.toNat < userAddressLimit ∧
      ¬ inProgram ret)
    (hdf : RFLAGS.DirectionFlagClear s.RFLAGS) :
    m.Pre code (Activation.ofEntry s stackBytes ret) s := by
  have hretOutside : ∀ x ∈ code, x.1 ≠ ret := fun x hx he => hret.2.2 (he ▸ hcode x hx)
  by_cases hpos : 0 < m.window
  · exact FrameInfo.Pre.of_sysV hstack hwindow (havoid hpos) (fun x hx => .inl (hcode x hx))
      (fun b hb => .inr (contains_of_not_pageTableEntriesApart htables hb))
      (memLoad_returnSlot hret.1) hret.2.1 hretOutside hdf
  · obtain ⟨hbound, halloc, -, halign⟩ := hstack
    have hstart : (Stack.region s stackBytes).start = (s.regValue .rsp).toNat - stackBytes := rfl
    have hend : (Stack.region s stackBytes).start + (Stack.region s stackBytes).size =
        (s.regValue .rsp).toNat + 8 := by
      change (s.regValue .rsp).toNat - stackBytes +
        ((s.regValue .rsp).toNat + 8 - ((s.regValue .rsp).toNat - stackBytes)) = _
      omega
    exact {
      original := rfl
      regs := Activation.ofEntry_regs
      ret := memLoad_returnSlot hret.1
      retLow := hret.2.1
      retOutside := hretOutside
      slot := by
        change Refine.Readable s.external (s.regValue .rsp) 8
        exact Refine.Readable.of_allocated hbound halloc (by rw [hstart]; omega) (by omega)
      window := fun h => absurd h hpos
      room := by
        change (Activation.ofEntry s stackBytes ret).low.toNat + m.window ≤
          (s.regValue .rsp).toNat
        rw [Activation.ofEntry_low_toNat]
        omega
      align := halign
      df := hdf
      mxcsr := rfl
      ftw := rfl
      fcw := rfl
      fs := rfl }

/-- `Satisfies.routine`'s hypothesis on the regions, for the activation
`Activation.ofEntry s stackBytes ret` and a core's footprint `footprint`: the activation's stack
region is empty (`stackBytes = 0`) or inside the statement's stack region, one of `regions`, and
each region of the footprint lies inside one of `regions`. -/
theorem Activation.ofEntry_outside {s : RamState} {stackBytes : Nat} {ret : BitVec 64} {n : Nat}
    {regions : Vector MemoryRegion n} {footprint : List MemoryRegion}
    (hstackIn : stackBytes = 0 ∨ Stack.region s stackBytes ∈ regions)
    (hfootprint : ∀ r ∈ footprint, ∃ r' ∈ regions, ∀ x, r.Contains x → r'.Contains x) :
    ∀ x, (∀ r ∈ regions, ¬ r.Contains x) →
      ∀ r ∈ (Activation.ofEntry s stackBytes ret).region :: footprint, ¬ r.Contains x := by
  intro x hx r hr hc
  rcases List.mem_cons.1 hr with rfl | hr
  · rcases hstackIn with rfl | hin
    · have hlow := Activation.ofEntry_low_toNat (s := s) (stackBytes := 0) (ret := ret)
      have hrsp : (Activation.ofEntry s 0 ret).rsp = s.regValue .rsp := rfl
      simp only [Activation.region, Refine.contains_iff, hrsp] at hc
      omega
    · exact hx _ hin (Activation.ofEntry_region_within x hc)
  · obtain ⟨r', hr', hsub⟩ := hfootprint r hr
    exact hx r' hr' (hsub x hc)

/-- An activation built from `s` returns its full MXCSR when the frame preserves register 39. -/
theorem FrameInfo.Post.mxcsr_ofEntry {m : FrameInfo} {s t : RamState} {stackBytes : Nat}
    {ret : BitVec 64} {footprint : List MemoryRegion}
    (h : m.Post (Activation.ofEntry s stackBytes ret) footprint t)
    (hwhole : 39 ∈ m.fpPreserved := by decide) : t.MXCSR = s.MXCSR :=
  (Value.eq_bits (h.mxcsrWhole hwhole)).trans
    (Value.eq_bits (rfl : (Reg.ofIndex 39).read s =
      ⟨32, (Activation.ofEntry s stackBytes ret).mxcsr⟩)).symm

/-- The x87 control word at a return with `Post` of the activation
`Activation.ofEntry s stackBytes ret`: as in `s`. -/
theorem FrameInfo.Post.fcw_ofEntry {m : FrameInfo} {s t : RamState} {stackBytes : Nat}
    {ret : BitVec 64} {footprint : List MemoryRegion}
    (h : m.Post (Activation.ofEntry s stackBytes ret) footprint t) :
    t.FP87_Control = s.FP87_Control :=
  (Value.eq_bits h.fcw).trans
    (Value.eq_bits (rfl : (Reg.ofIndex 51).read s =
      ⟨16, (Activation.ofEntry s stackBytes ret).fcw⟩)).symm

/-- **A frame contract as a routine statement.** Function `f` of an image certified at the bare
machine (`G`), registered as `e`, satisfies the contract of its frame `m` and core `core` on the
image's code. Called as a routine statement's valid call calls it, at a machine state `initial`
with `MachineRamUnitStrideDecodable` (`hdecodable`) and the library's entry assumptions
(`hready`), with the activation `fr`, `Activation.ofEntry initial stackBytes ret` (`hfr`, `rfl`):

- the program: each code byte's address in `inProgram` (`hcode`), RIP at `f`'s entry, DF clear;
- the stack: `Stack.Valid initial stackBytes`, avoiding the program and the page tables when the
  frame writes below RSP, and empty or one of `regions` (`hstackIn`);
- the return address `ret` in the slot at RSP, below 4 GiB, not in the program (`hret`);
- the core: each region of its footprint inside one of `regions`, its `pre` at the machine's
  registers and memory;
- `hresult`: what the statement concludes of the final state (`result`), from the VM's output `o`
  related to it (`ThreadRetRel`: its returned registers and its store, the final memory), the
  frame's `Post` (with the bytes present at the call present again, `Post.frame`), the fixed part
  kept and the core's `post`;
- literals: the page-table region holds `[0x1000, 0x2020)`, the frame's window fits in
  `stackBytes`, and `Satisfies.routine`'s facts of `m` and `f`'s signature;

the machine returns at a unique final state with the statement's exit clause: a supported machine
state with `MachineRamUnitStrideDecodable`, RBX, RBP and R12–R15 as at entry
(`CalleeSavedRegistersUnchanged`), DF clear, memory outside `regions` as in `initial`, and
`result`. -/
theorem Satisfies.sysVRoutine [bindings : Bindings] {img : Image Ram}
    (G : Image.Instrs bareMachine img) {f : Sym} {e : Entry Ram} (he : img.entry f = some e)
    {m : FrameInfo} {core : FnCore} (hS : Satisfies img f (m.withFrame img.code core))
    {inProgram : BitVec 64 → Prop} {pageTables : MemoryRegion} {initial : RamState}
    {stackBytes : Nat} {ret : BitVec 64} {fr : Activation} {c : core.Ctx} {n : Nat}
    {regions : Vector MemoryRegion n} {result : RamState → Prop}
    (hdecodable : MachineRamUnitStrideDecodable bindings initial)
    (hready : EntryReady img.code initial) (hcode : ∀ x ∈ img.code, inProgram x.1)
    (hrip : initial.RIP = e.addr) (hdf : RFLAGS.DirectionFlagClear initial.RFLAGS)
    (hstack : Stack.Valid initial stackBytes)
    (havoid : 0 < m.window →
      (Stack.region initial stackBytes).Avoids fun a => inProgram a ∨ pageTables.Contains a.toNat)
    (hret : (Stack.returnSlot initial).Word64At initial.external ret ∧
      ret.toNat < userAddressLimit ∧ ¬ inProgram ret)
    (hfr : fr = Activation.ofEntry initial stackBytes ret)
    (hstackIn : stackBytes = 0 ∨ Stack.region initial stackBytes ∈ regions)
    (hfootprint :
      ∀ r ∈ core.footprint c fr, ∃ r' ∈ regions, ∀ x, r.Contains x → r'.Contains x)
    (hcore : core.pre c fr (regsOf initial) initial.external)
    (hresult : ∀ o final, ThreadRetRel bareMachine img e.fn.sig.ret o final →
      m.Post fr (core.footprint c fr) final → fixedPart final = fixedPart initial →
      core.post c fr o → result final)
    (htables : pageTables.start ≤ 0x1000 ∧ 0x2020 ≤ pageTables.start + pageTables.size)
    (hwindow : m.window ≤ stackBytes) (hfp : m.fpPreserved = [39, 50, 51])
    (hpreserved :
      ∀ r : Fin Reg.count, r.val ∈ Activation.calleeSavedNumbers → r ∈ m.preserved)
    (hlive : ∀ r ∈ [4, 22, 39, 50, 51] ++ m.preserved.map Fin.val, Live e.fn.sig.ret r) :
    ∃ fuel final, UniqueExecution initial fuel final ∧
      SupportedIntegerMachineState bindings.processor final ∧
      MachineRamUnitStrideDecodable bindings final ∧
      (∀ register ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15],
        final.regValue register = initial.regValue register) ∧
      RFLAGS.DirectionFlagClear final.RFLAGS ∧
      MemoryWriteFrame initial final regions ∧ result final := by
  subst hfr
  obtain ⟨fuel, final, hu, hs, hd, hcs, hdf', hw, -, -, hfix, -, hpost, o, hrel, hcore'⟩ :=
    Satisfies.routine_exit G he hS hready hrip
      (FrameInfo.Pre.of_statement hcode htables hstack hwindow havoid hret hdf) hcore
      (Activation.ofEntry_outside hstackIn hfootprint) hfp hpreserved hlive hdecodable
  exact ⟨fuel, final, hu, hs, hd, hcs, hdf', hw, hresult o final hrel hpost hfix hcore'⟩

end X86Proofs.VM
