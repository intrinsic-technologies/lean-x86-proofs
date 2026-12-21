import X86Proofs.Lift.Lemma.Lockstep
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Call.Triple
import X86Proofs.Instructions.Push.Generated.M.Triple
import X86Proofs.Lift.Lemma.Read
import X86Proofs.Instructions.Jmp.Generated.R.Triple
import X86Proofs.Instructions.Jmp.Generated.M.Triple
import X86Proofs.Instructions.Push.Generated.M.Triple

/-!
# Effect footprints and instruction specs for lockstep lifting

`InstrSpec p ib pre e R F cs` (`Lift/Lockstep.lean`) is what lockstep lifting needs of an
instruction. It splits in two:

- **`EffectFootprint p e R F cs`**, about the effect alone (one per effect definition of the
  library, for any operands): its read and write sets, as a `reads`/`modifies` clause or a frame
  rule states them. It reads only the observable state and the status flags `F` besides those it
  keeps (`LocalWith`: `Effect.Local` for `F` empty, `LocalWith.atFlags` for an effect at its
  parameter of the flags, `atFlags`), only the registers `R` and memory (`ReadsOnly`, with all six
  status flags if any, `F` among them), and the components it changes besides memory are exactly
  `cs`.
- **the encoding**: the step theorem `<encoding>_effect_step` with its precondition `pre`, and that
  `pre` depends only on RIP, the registers of `R` other than the flags, and memory. A step theorem
  that takes a flag or a condition as a parameter `c`, its precondition `pre s ∧ f flags = c`, gives
  the effect at the state's own (`StepEffect.atFlags`).

`EffectFootprint.toInstrSpec` puts them together, from a step theorem;
`EffectFootprint.toInstrSpecOfRuns` from a run of several steps (a `rep` string instruction's whole
loop, `Lift/Rep.lean`). `InstrSpec.goesTo` fixes an indirect call's or jump's target (`GoesTo`), and
`InstrFacts.goesTo` on any memory.
The precondition shapes of the library's integer forms
carry over by `pre_rip` (`fun s => s.RIP = p`), `StorePre.of_stateOf` (`PushPre`),
`LoadPre.of_stateOf` (`PopPre`) and `RetPre.of_stateOf`, given that the address they read is the
same at the instruction state (`lift_reads`), and for a memory operand `am` by `LoadPre.of_addr` and
`StorePre.of_addr`, given that its registers are among the instruction's (`addrRegsIn`, by
`rfl`), and on any machine with a data model by `DataLoadPre.of_addr` and `DataStorePre.of_addr`
(`DataLoadPre.of_stateOf`, `DataStorePre.of_stateOf`, which `DataPushPre` and `DataPopPre` are,
`DataRmwPre.of_stateOf`, `DataRmwPre.of_addr`,
`DataRetPre.of_stateOf`, `DataCallPre.of_stateOf`, `DataCallMemPre.of_addr`,
`DataCallMemRexPre.of_addr`, `DataJmpRegPre.of_stateOf`, `DataJmpMemPre.of_addr`); an indirect
call's or jump's by `CallPre.of_stateOf`, `CallMemPre.of_addr`, `CallMemRexPre.of_addr`,
`JmpRegPre.of_stateOf` and `JmpMemPre.of_addr`. An effect with a memory operand reads its own
registers and then the address's: its footprint's registers are `L ++ addrRegs am` (or
`addrRegs am`).

The footprints of the library's effects are in the modules under
`X86Proofs/Lift/Generated/`, proved with the tactics here:

- `lift_reads [defs]` proves `ReadsOnly` (or an address's agreement) by putting every read of both
  states in normal form (`Lift/Lemma/Read.lean`) after unfolding `defs`;
- `lift_components [lemmas]` proves the exact components from the effect's `_components` lemma;
- `lift_closed` proves `Reg.FlagsClosed` of a literal list of registers;
- `lift_fresh [defs]` proves that an effect reading the flags sets some of them without reading
  them but its parameter's (`FlagFresh`, for `InstrInsideOn.fresh`): `<effect>_fresh`, for a shift
  or rotate given a nonzero count, which an instruction's literal count decides, and for ADC and
  SBB from the carry-in;
- `lift_params` proves that the flags of an effect's parameter are among its registers.
-/

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

variable {σ : Type} [PhysicalMemory σ]

/-- What lockstep lifting needs of an effect, for its operands: it reads only the observable state
and the status flags `F` besides those it keeps (`LocalWith`), only the registers `R` and memory
(with all six status flags if any, `F` among them), and changes exactly the components `cs`
besides memory. -/
structure EffectFootprint (p : BitVec 64) (e : X86.State σ → Effect) (R : List Reg)
    (F : List StatusFlag) (cs : List Component) : Prop where
  isLocal : LocalWith F e
  reads : ReadsOnly p e R
  closed : Reg.FlagsClosed R
  params : ∀ f ∈ F, Reg.flag f ∈ R
  components : ∀ s c, c.isMem = false → (c ∈ (e s).components ↔ c ∈ cs)

/-- What the lifted IR needs of an instruction on any memory, from its effect's footprint and its
precondition carried over from the instruction state (`InstrFacts`: an instruction spec without the
machine's run). -/
theorem EffectFootprint.facts {p : BitVec 64} {pre : X86.State σ → Prop}
    {e : X86.State σ → Effect} {R : List Reg} {F : List StatusFlag} {cs : List Component}
    (fp : EffectFootprint p e R F cs)
    (hpre : ∀ s, s.RIP = p → pre (stateOf p (entriesOf (Reg.operands R F) s) s.external) →
      pre s) :
    InstrFacts p pre e R F cs :=
  ⟨fp.isLocal, fp.reads, fp.closed, fp.params, hpre, fp.components⟩

/-- An instruction spec from an effect's footprint, the encoding's run (`RunsEffect`: a `rep`
string instruction's whole loop), and its precondition carried over from the instruction state. -/
theorem EffectFootprint.toInstrSpecOfRuns [Bindings] {p : BitVec 64} {ib : List UInt8}
    {pre : RamState → Prop} {e : RamState → Effect} {R : List Reg} {F : List StatusFlag}
    {cs : List Component}
    (fp : EffectFootprint p e R F cs) (runs : RunsEffect pre (codeRange p ib) e)
    (hpre : ∀ s, s.RIP = p → pre (stateOf p (entriesOf (Reg.operands R F) s) s.external) →
      pre s) :
    InstrSpec p ib pre e R F cs :=
  ⟨runs, fp.isLocal, fp.reads, fp.closed, fp.params, hpre, fp.components⟩

/-- An instruction spec from an effect's footprint, the encoding's step theorem, and its
precondition carried over from the instruction state. -/
theorem EffectFootprint.toInstrSpec [Bindings] {p : BitVec 64} {ib : List UInt8}
    {pre : RamState → Prop} {e : RamState → Effect} {R : List Reg} {F : List StatusFlag}
    {cs : List Component}
    (fp : EffectFootprint p e R F cs) (step : StepEffect pre (codeRange p ib) e)
    (hpre : ∀ s, s.RIP = p → pre (stateOf p (entriesOf (Reg.operands R F) s) s.external) →
      pre s) :
    InstrSpec p ib pre e R F cs :=
  fp.toInstrSpecOfRuns (StepEffect.runs step) hpre

/-- An indirect call's or jump's spec with its target fixed to `t` (`GoesTo`): the same run, and
the target carried over from the instruction state as the effect reads it. -/
theorem InstrSpec.goesTo [Bindings] {p : BitVec 64} {ib : List UInt8} {pre : RamState → Prop}
    {e : RamState → Effect} {R : List Reg} {F : List StatusFlag} {cs : List Component}
    (spec : InstrSpec p ib pre e R F cs) (t : BitVec 64) :
    InstrSpec p ib (GoesTo pre e t) e R F cs where
  run s hready hcode h := spec.run s hready hcode h.1
  isLocal := spec.isLocal
  reads := spec.reads
  closed := spec.closed
  params := spec.params
  pre s hrip h := by
    refine ⟨spec.pre s hrip h.1, ?_⟩
    rw [spec.reads s]
    exact (spec.isLocal.rip _ _ (stateOf_obs_of_nonFlags p (nonFlags_operands R F) s)
      (flagsAgree_stateOf p spec.params (fun _ h => mem_operands (R := R) h) s)).trans h.2
  components := spec.components

/-- What the lifted IR needs of an indirect call or jump on any memory, with its target fixed to
`t` (`GoesTo`): the target carried over from the instruction state as the effect reads it. -/
theorem InstrFacts.goesTo {p : BitVec 64} {pre : X86.State σ → Prop} {e : X86.State σ → Effect}
    {R : List Reg} {F : List StatusFlag} {cs : List Component}
    (facts : InstrFacts p pre e R F cs) (t : BitVec 64) :
    InstrFacts p (GoesTo pre e t) e R F cs where
  isLocal := facts.isLocal
  reads := facts.reads
  closed := facts.closed
  params := facts.params
  pre s hrip h := by
    refine ⟨facts.pre s hrip h.1, ?_⟩
    rw [facts.reads s]
    exact (facts.isLocal.rip _ _ (stateOf_obs_of_nonFlags p (nonFlags_operands R F) s)
      (flagsAgree_stateOf p facts.params (fun _ h => mem_operands (R := R) h) s)).trans h.2
  components := facts.components

/-! ### Effects at a parameter of the flags -/

/-- A local effect reads no status flag but those it keeps, whatever `F`. -/
theorem LocalWith.ofLocal {e : X86.State σ → Effect} {F : List StatusFlag}
    (h : Effect.Local e) :
    LocalWith F e :=
  ⟨fun t t' ho _ => h.rip t t' ho, fun t t' ho _ => h.writes t t' ho,
    fun t t' ho _ => h.flagsSome t t' ho, fun t t' ho _ => h.flag t t' ho, h.full⟩

/-- Local effects `e c` at a parameter `f` of the flags that reads only the flags `F` (`hf`:
`carry_congr`, `condHolds_congr`) read only the flags `F` besides those they keep. -/
theorem LocalWith.atFlags {α : Type} {f : StatusFlags → α} {e : α → X86.State σ → Effect}
    {F : List StatusFlag} (hf : ∀ {a b : StatusFlags}, (∀ x ∈ F, a.get x = b.get x) → f a = f b)
    (hl : ∀ c, Effect.Local (e c)) : LocalWith F (atFlags f e) := by
  have hc : ∀ t t' : X86.State σ, FlagsAgree F t t' →
      f (StatusFlags.ofRFLAGS t.RFLAGS) = f (StatusFlags.ofRFLAGS t'.RFLAGS) :=
    fun _ _ h => hf h
  refine ⟨fun t t' ho h => ?_, fun t t' ho h => ?_, fun t t' ho h => ?_, fun t t' ho h i hi => ?_,
    fun t => (hl _).full t⟩
  all_goals simp only [_root_.X86Proofs.Lift.atFlags]; rw [hc t t' h]
  · exact (hl _).rip t t' ho
  · exact (hl _).writes t t' ho
  · exact (hl _).flagsSome t t' ho
  · exact (hl _).flag t t' ho i hi

/-- A step for each value `c` of a parameter `f` of the flags that its precondition fixes is a step
with the effect at the state's own (`atFlags`). -/
theorem StepEffect.atFlags [Bindings] [X86.Helpers.Translate_Linear_To_Physical.Semantics σ]
    [X86.Helpers.Handle_Vectored_Event.Semantics σ] [MemoryModel σ] {α : Type}
    {pre : X86.State σ → Prop} {code : CodeMap} {f : StatusFlags → α}
    {e : α → X86.State σ → Effect}
    (h : ∀ c, StepEffect (fun s => pre s ∧ f (StatusFlags.ofRFLAGS s.RFLAGS) = c) code (e c)) :
    StepEffect pre code (_root_.X86Proofs.Lift.atFlags f e) :=
  fun s hready hcode hpre => h _ s hready hcode ⟨hpre, rfl⟩

/-- An exact step for each value `c` of a parameter `f` of the flags that its precondition fixes is
an exact step with the effect at the state's own (`atFlags`). -/
theorem StepExact.atFlags [Bindings] [X86.Helpers.Translate_Linear_To_Physical.Semantics σ]
    [X86.Helpers.Handle_Vectored_Event.Semantics σ] [MemoryModel σ] {α : Type}
    {pre : X86.State σ → Prop} {code : CodeMap} {f : StatusFlags → α}
    {e : α → X86.State σ → Effect}
    (h : ∀ c, StepExact (fun s => pre s ∧ f (StatusFlags.ofRFLAGS s.RFLAGS) = c) code (e c)) :
    StepExact pre code (_root_.X86Proofs.Lift.atFlags f e) :=
  fun s hready hcode hpre => h _ s hready hcode ⟨hpre, rfl⟩

/-! ### Decided hypotheses of step theorems -/

instance (rex : BitVec 8) : Decidable (RexPrefix rex) := by unfold RexPrefix; infer_instance
instance (rex : BitVec 8) : Decidable (RexWPrefix rex) := by unfold RexWPrefix; infer_instance
instance (rex : BitVec 8) : Decidable (RexNoWPrefix rex) := by unfold RexNoWPrefix; infer_instance

/-! ### Preconditions -/

/-- A precondition that is RIP alone. -/
theorem pre_rip {p : BitVec 64} {L : List Reg} :
    ∀ s : X86.State σ, s.RIP = p →
      (fun t : X86.State σ => t.RIP = p) (stateOf p (entriesOf L s) s.external) →
        (fun t : X86.State σ => t.RIP = p) s :=
  fun _ h _ => h

/-- A store precondition at an address the instruction state agrees on. -/
theorem StorePre.of_stateOf {p : BitVec 64} {codeLen : Nat} {addr : RamState → BitVec 64}
    {len : Nat} {L : List Reg}
    (haddr : ∀ s, addr (stateOf p (entriesOf L s) s.external) = addr s) :
    ∀ s : RamState, s.RIP = p → StorePre p codeLen addr len
      (stateOf p (entriesOf L s) s.external) → StorePre p codeLen addr len s := by
  intro s hrip h
  obtain ⟨-, hw, hc⟩ := h
  rw [haddr] at hw hc
  exact ⟨hrip, hw.of_external_eq (stateOf_external _ _ _).symm, hc⟩

/-- A load precondition at an address the instruction state agrees on. -/
theorem LoadPre.of_stateOf {p : BitVec 64} {addr : RamState → BitVec 64} {len : Nat}
    {L : List Reg} (haddr : ∀ s, addr (stateOf p (entriesOf L s) s.external) = addr s) :
    ∀ s : RamState, s.RIP = p → LoadPre p addr len
      (stateOf p (entriesOf L s) s.external) → LoadPre p addr len s := by
  intro s hrip h
  obtain ⟨-, hr⟩ := h
  rw [haddr] at hr
  exact ⟨hrip, hr.of_external_eq (stateOf_external _ _ _).symm⟩

/-- A load precondition at a memory operand whose address registers the instruction state has. -/
theorem LoadPre.of_addr {p q : BitVec 64} {am : AddrMode} {len : Nat} {L : List Reg}
    (h : addrRegsIn am L = true) :
    ∀ s : RamState, s.RIP = p → LoadPre p (fun s => am.addr s q) len
      (stateOf p (entriesOf L s) s.external) →
        LoadPre p (fun s => am.addr s q) len s :=
  LoadPre.of_stateOf fun s => addr_stateOf am s (fun _ => mem_of_addrRegsIn h) q

/-- A store precondition at a memory operand whose address registers the instruction state
has. -/
theorem StorePre.of_addr {p q : BitVec 64} {codeLen : Nat} {am : AddrMode} {len : Nat}
    {L : List Reg} (h : addrRegsIn am L = true) :
    ∀ s : RamState, s.RIP = p → StorePre p codeLen (fun s => am.addr s q) len
      (stateOf p (entriesOf L s) s.external) →
        StorePre p codeLen (fun s => am.addr s q) len s :=
  StorePre.of_stateOf fun s => addr_stateOf am s (fun _ => mem_of_addrRegsIn h) q

section Data

variable [Bindings] [X86.Helpers.Translate_Linear_To_Physical.Semantics σ]
  [X86.Helpers.Handle_Vectored_Event.Semantics σ]
  [MemoryModel σ] [DataModel σ]

/-- A load precondition of a machine with a data model (`DataLoadPre`) at an address the
instruction state agrees on. -/
theorem DataLoadPre.of_stateOf {p : BitVec 64} {addr : X86.State σ → BitVec 64} {len : Nat}
    {L : List Reg} (haddr : ∀ s, addr (stateOf p (entriesOf L s) s.external) = addr s) :
    ∀ s : X86.State σ, s.RIP = p → DataLoadPre p addr len
      (stateOf p (entriesOf L s) s.external) → DataLoadPre p addr len s := by
  intro s hrip h
  obtain ⟨-, hr⟩ := h
  rw [haddr] at hr
  exact ⟨hrip, hr.of_external_eq (stateOf_external _ _ _).symm⟩

/-- A load precondition of a machine with a data model at a memory operand whose address
registers the instruction state has. -/
theorem DataLoadPre.of_addr {p q : BitVec 64} {am : AddrMode} {len : Nat} {L : List Reg}
    (h : addrRegsIn am L = true) :
    ∀ s : X86.State σ, s.RIP = p → DataLoadPre p (fun s => am.addr s q) len
      (stateOf p (entriesOf L s) s.external) →
        DataLoadPre p (fun s => am.addr s q) len s :=
  DataLoadPre.of_stateOf fun s => addr_stateOf am s (fun _ => mem_of_addrRegsIn h) q

/-- A store precondition of a machine with a data model (`DataStorePre`) at an address the
instruction state agrees on. -/
theorem DataStorePre.of_stateOf {p : BitVec 64} {addr : X86.State σ → BitVec 64} {len : Nat}
    {L : List Reg} (haddr : ∀ s, addr (stateOf p (entriesOf L s) s.external) = addr s) :
    ∀ s : X86.State σ, s.RIP = p → DataStorePre p addr len
      (stateOf p (entriesOf L s) s.external) → DataStorePre p addr len s := by
  intro s hrip h
  obtain ⟨-, hw⟩ := h
  rw [haddr] at hw
  exact ⟨hrip, hw.of_external_eq (stateOf_external _ _ _).symm⟩

/-- A store precondition of a machine with a data model at a memory operand whose address
registers the instruction state has. -/
theorem DataStorePre.of_addr {p q : BitVec 64} {am : AddrMode} {len : Nat} {L : List Reg}
    (h : addrRegsIn am L = true) :
    ∀ s : X86.State σ, s.RIP = p → DataStorePre p (fun s => am.addr s q) len
      (stateOf p (entriesOf L s) s.external) →
        DataStorePre p (fun s => am.addr s q) len s :=
  DataStorePre.of_stateOf fun s => addr_stateOf am s (fun _ => mem_of_addrRegsIn h) q

/-- A read-modify-write precondition of a machine with a data model (`DataRmwPre`) at an address
the instruction state agrees on. -/
theorem DataRmwPre.of_stateOf {p : BitVec 64} {addr : X86.State σ → BitVec 64} {len : Nat}
    {L : List Reg} (haddr : ∀ s, addr (stateOf p (entriesOf L s) s.external) = addr s) :
    ∀ s : X86.State σ, s.RIP = p → DataRmwPre p addr len
      (stateOf p (entriesOf L s) s.external) → DataRmwPre p addr len s := by
  intro s hrip h
  obtain ⟨-, hw, hrmw⟩ := h
  rw [haddr] at hw hrmw
  exact ⟨hrip, hw.of_external_eq (stateOf_external _ _ _).symm, by
    rwa [stateOf_external] at hrmw⟩

/-- A read-modify-write precondition of a machine with a data model at a memory operand whose
address registers the instruction state has. -/
theorem DataRmwPre.of_addr {p q : BitVec 64} {am : AddrMode} {len : Nat} {L : List Reg}
    (h : addrRegsIn am L = true) :
    ∀ s : X86.State σ, s.RIP = p → DataRmwPre p (fun s => am.addr s q) len
      (stateOf p (entriesOf L s) s.external) →
        DataRmwPre p (fun s => am.addr s q) len s :=
  DataRmwPre.of_stateOf fun s => addr_stateOf am s (fun _ => mem_of_addrRegsIn h) q

/-- `ret`'s precondition of a machine with a data model (`DataRetPre`) when the instruction state
has the machine's RSP. -/
theorem DataRetPre.of_stateOf {p : BitVec 64} {L : List Reg}
    (hsp : ∀ s : X86.State σ, stackPtr (stateOf p (entriesOf L s) s.external) = stackPtr s) :
    ∀ s : X86.State σ, s.RIP = p → DataRetPre p (stateOf p (entriesOf L s) s.external) →
      DataRetPre p s := by
  intro s hrip ⟨hpop, htop⟩
  refine ⟨DataLoadPre.of_stateOf hsp s hrip hpop, ?_⟩
  simp only [stackTop, Operand.read_mem_external, stateOf_external, hsp] at htop
  simpa only [stackTop, Operand.read_mem_external] using htop

/-- A call's precondition of a machine with a data model (`DataCallPre`: a push, and the target
below the model's limit) when the instruction state agrees on the push's address and on the
target. -/
theorem DataCallPre.of_stateOf {p : BitVec 64} {target : X86.State σ → BitVec 64} {L : List Reg}
    (hsp : ∀ s : X86.State σ, pushAddr (stateOf p (entriesOf L s) s.external) = pushAddr s)
    (ht : ∀ s, target (stateOf p (entriesOf L s) s.external) = target s) :
    ∀ s : X86.State σ, s.RIP = p → DataCallPre p target (stateOf p (entriesOf L s) s.external) →
      DataCallPre p target s :=
  fun s hrip h => ⟨DataStorePre.of_stateOf hsp s hrip h.1, ht s ▸ h.2⟩

/-- The source uses the original stack pointer when the memory operand is RSP-relative. -/
theorem DataPushMemPre.of_addr {p : BitVec 64} {len : Nat} {am : AddrMode} {L : List Reg}
    (h : addrRegsIn am L = true)
    (hsp : ∀ s : X86.State σ, pushAddr (stateOf p (entriesOf L s) s.external) = pushAddr s) :
    ∀ s : X86.State σ, s.RIP = p → DataPushMemPre p len am (stateOf p (entriesOf L s) s.external) →
      DataPushMemPre p len am s := by
  intro s hrip ⟨hp, hr⟩
  have ha := addr_stateOf am (p := p) (mem := s.external) s (fun _ => mem_of_addrRegsIn h)
    (p + BitVec.ofNat 64 len)
  rw [ha] at hr
  exact ⟨DataStorePre.of_stateOf hsp s hrip hp, hr.of_external_eq (stateOf_external _ _ _).symm⟩

/-- `call [am]`'s precondition of a machine with a data model (`DataCallMemPre`) when the
instruction state agrees on the push's address and has the memory operand's registers. -/
theorem DataCallMemPre.of_addr {p : BitVec 64} {am : AddrMode} {L : List Reg}
    (h : addrRegsIn am L = true)
    (hsp : ∀ s : X86.State σ, pushAddr (stateOf p (entriesOf L s) s.external) = pushAddr s) :
    ∀ s : X86.State σ, s.RIP = p → DataCallMemPre p am (stateOf p (entriesOf L s) s.external) →
      DataCallMemPre p am s := by
  intro s hrip ⟨⟨hpush, ht⟩, hr⟩
  have ha := addr_stateOf am (p := p) (mem := s.external) s (fun _ => mem_of_addrRegsIn h)
    (p + BitVec.ofNat 64 (callMemLen am))
  simp only [callMemPtr, Operand.read_mem_external, stateOf_external, ha] at ht hr
  exact ⟨⟨DataStorePre.of_stateOf hsp s hrip hpush, ht⟩,
    hr.of_external_eq (stateOf_external _ _ _).symm⟩

/-- `call [am]`'s precondition behind a REX prefix, of a machine with a data model
(`DataCallMemRexPre`), when the instruction state agrees on the push's address and has the memory
operand's registers. -/
theorem DataCallMemRexPre.of_addr {p : BitVec 64} {am : AddrMode} {L : List Reg}
    (h : addrRegsIn am L = true)
    (hsp : ∀ s : X86.State σ, pushAddr (stateOf p (entriesOf L s) s.external) = pushAddr s) :
    ∀ s : X86.State σ, s.RIP = p → DataCallMemRexPre p am (stateOf p (entriesOf L s) s.external) →
      DataCallMemRexPre p am s := by
  intro s hrip ⟨⟨hpush, ht⟩, hr⟩
  have ha := addr_stateOf am (p := p) (mem := s.external) s (fun _ => mem_of_addrRegsIn h)
    (p + BitVec.ofNat 64 (callMemRexLen am))
  simp only [callMemRexPtr, Operand.read_mem_external, stateOf_external, ha] at ht hr
  exact ⟨⟨DataStorePre.of_stateOf hsp s hrip hpush, ht⟩,
    hr.of_external_eq (stateOf_external _ _ _).symm⟩

/-- `jmp [am]`'s precondition of a machine with a data model (`DataJmpMemPre`) when the
instruction state has the memory operand's registers. -/
theorem DataJmpMemPre.of_addr {p : BitVec 64} {len : Nat} {am : AddrMode} {L : List Reg}
    (h : addrRegsIn am L = true) :
    ∀ s : X86.State σ, s.RIP = p → DataJmpMemPre p len am (stateOf p (entriesOf L s) s.external) →
      DataJmpMemPre p len am s := by
  intro s hrip ⟨hl, ht⟩
  have ha := addr_stateOf am (p := p) (mem := s.external) s (fun _ => mem_of_addrRegsIn h)
    (p + BitVec.ofNat 64 len)
  simp only [jmpM64Effect, Operand.read_mem_external, stateOf_external, ha] at ht
  exact ⟨DataLoadPre.of_addr h s hrip hl, by simpa only [jmpM64Effect, Operand.read_mem_external]⟩

end Data

/-- `jmp r`'s precondition on any memory (`DataJmpRegPre`) when the instruction state agrees on
the register. -/
theorem DataJmpRegPre.of_stateOf [MemoryLayout σ] {p : BitVec 64} {r : BitVec 5} {L : List Reg}
    (h : ∀ s : X86.State σ,
      (Operand.reg r : Operand 64).read (stateOf p (entriesOf L s) s.external) =
        (Operand.reg r : Operand 64).read s) :
    ∀ s : X86.State σ, s.RIP = p → DataJmpRegPre p r (stateOf p (entriesOf L s) s.external) →
      DataJmpRegPre p r s :=
  fun s hrip ht => ⟨hrip, h s ▸ ht.2⟩

/-- `ret`'s precondition when the instruction state has the machine's RSP. -/
theorem RetPre.of_stateOf {p : BitVec 64} {L : List Reg}
    (hsp : ∀ s : RamState, stackPtr (stateOf p (entriesOf L s) s.external) = stackPtr s) :
    ∀ s : RamState, s.RIP = p → RetPre p (stateOf p (entriesOf L s) s.external) →
      RetPre p s := by
  intro s hrip ⟨hpop, htop⟩
  refine ⟨LoadPre.of_stateOf hsp s hrip hpop, ?_⟩
  simp only [stackTop, Operand.read_mem_external, stateOf_external, hsp] at htop
  simpa only [stackTop, Operand.read_mem_external] using htop

/-- A call's precondition (a push, and the target below 4 GiB) when the instruction state agrees on
the push's address and on the target. -/
theorem CallPre.of_stateOf {p : BitVec 64} {len : Nat} {target : RamState → BitVec 64}
    {L : List Reg} (hsp : ∀ s : RamState, pushAddr (stateOf p (entriesOf L s) s.external) = pushAddr s)
    (ht : ∀ s, target (stateOf p (entriesOf L s) s.external) = target s) :
    ∀ s : RamState, s.RIP = p → CallPre p len target (stateOf p (entriesOf L s) s.external) →
      CallPre p len target s :=
  fun s hrip h => ⟨StorePre.of_stateOf hsp s hrip h.1, ht s ▸ h.2⟩

/-- The source uses the original stack pointer when the memory operand is RSP-relative. -/
theorem PushMemPre.of_addr {p : BitVec 64} {len : Nat} {am : AddrMode} {L : List Reg}
    (h : addrRegsIn am L = true)
    (hsp : ∀ s : RamState, pushAddr (stateOf p (entriesOf L s) s.external) = pushAddr s) :
    ∀ s : RamState, s.RIP = p → PushMemPre p len am (stateOf p (entriesOf L s) s.external) →
      PushMemPre p len am s := by
  intro s hrip ⟨hp, hr⟩
  have ha := addr_stateOf am (p := p) (mem := s.external) s (fun _ => mem_of_addrRegsIn h)
    (p + BitVec.ofNat 64 len)
  rw [ha] at hr
  exact ⟨StorePre.of_stateOf hsp s hrip hp, hr.of_external_eq (stateOf_external _ _ _).symm⟩

/-- `call [am]`'s precondition when the instruction state agrees on the push's address and has the
memory operand's registers. -/
theorem CallMemPre.of_addr {p : BitVec 64} {am : AddrMode} {L : List Reg}
    (h : addrRegsIn am L = true)
    (hsp : ∀ s : RamState, pushAddr (stateOf p (entriesOf L s) s.external) = pushAddr s) :
    ∀ s : RamState, s.RIP = p → CallMemPre p am (stateOf p (entriesOf L s) s.external) →
      CallMemPre p am s := by
  intro s hrip ⟨⟨hpush, ht⟩, hr⟩
  have ha := addr_stateOf am (p := p) (mem := s.external) s (fun _ => mem_of_addrRegsIn h)
    (p + BitVec.ofNat 64 (callMemLen am))
  simp only [callMemPtr, Operand.read_mem_external, stateOf_external, ha] at ht hr
  exact ⟨⟨StorePre.of_stateOf hsp s hrip hpush, ht⟩,
    hr.of_external_eq (stateOf_external _ _ _).symm⟩

/-- `call [am]`'s precondition behind a REX prefix (`CallMemRexPre`) when the instruction state
agrees on the push's address and has the memory operand's registers. -/
theorem CallMemRexPre.of_addr {p : BitVec 64} {am : AddrMode} {L : List Reg}
    (h : addrRegsIn am L = true)
    (hsp : ∀ s : RamState, pushAddr (stateOf p (entriesOf L s) s.external) = pushAddr s) :
    ∀ s : RamState, s.RIP = p → CallMemRexPre p am (stateOf p (entriesOf L s) s.external) →
      CallMemRexPre p am s := by
  intro s hrip ⟨⟨hpush, ht⟩, hr⟩
  have ha := addr_stateOf am (p := p) (mem := s.external) s (fun _ => mem_of_addrRegsIn h)
    (p + BitVec.ofNat 64 (callMemRexLen am))
  simp only [callMemRexPtr, Operand.read_mem_external, stateOf_external, ha] at ht hr
  exact ⟨⟨StorePre.of_stateOf hsp s hrip hpush, ht⟩,
    hr.of_external_eq (stateOf_external _ _ _).symm⟩

/-- `jmp r`'s precondition when the instruction state agrees on the register. -/
theorem JmpRegPre.of_stateOf {p : BitVec 64} {r : BitVec 5} {L : List Reg}
    (h : ∀ s : RamState, (Operand.reg r : Operand 64).read (stateOf p (entriesOf L s) s.external) =
      (Operand.reg r : Operand 64).read s) :
    ∀ s : RamState, s.RIP = p → JmpRegPre p r (stateOf p (entriesOf L s) s.external) →
      JmpRegPre p r s :=
  fun s hrip ht => ⟨hrip, h s ▸ ht.2⟩

/-- `jmp [am]`'s precondition when the instruction state has the memory operand's registers. -/
theorem JmpMemPre.of_addr {p : BitVec 64} {len : Nat} {am : AddrMode} {L : List Reg}
    (h : addrRegsIn am L = true) :
    ∀ s : RamState, s.RIP = p → JmpMemPre p len am (stateOf p (entriesOf L s) s.external) →
      JmpMemPre p len am s := by
  intro s hrip ⟨hl, ht⟩
  have ha := addr_stateOf am (p := p) (mem := s.external) s (fun _ => mem_of_addrRegsIn h)
    (p + BitVec.ofNat 64 len)
  simp only [jmpM64Effect, Operand.read_mem_external, stateOf_external, ha] at ht
  exact ⟨LoadPre.of_addr h s hrip hl, by simpa only [jmpM64Effect, Operand.read_mem_external]⟩

/-! ### Tactics -/

/-- `lift_reads [defs]`: `ReadsOnly p e R` (or `∀ s, f (stateOf …) = f s` for an address `f`), by
unfolding `defs` and putting every read of both states in normal form (a memory operand's address
when `R` is `L ++ addrRegs am` or `addrRegs am`). -/
syntax "lift_reads" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| lift_reads $[[$ls,*]]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    `(tactic| (
      intro s
      simp only [Operand.read_reg_get, Operand.read_byteReg_get, Operand.read_df_get,
        Operand.read_mxcsr_get, stackPtr_get, pushAddr, stackTop, ofRFLAGS_eq_regs,
        Operand.read_mem_external,
        stateOf_external, read_stateOf_entriesOf, addr_stateOf_append,
        addr_stateOf_addrRegs, List.mem_append, List.mem_cons, List.mem_singleton, true_or,
        or_true, Reg.operands, Reg.nonFlags, List.filter_cons, List.filter_nil, List.filter_append,
        List.map_cons, List.map_nil, List.append_nil, Reg.isFlag, Bool.not_false,
        Bool.not_true, ite_true, ite_false, Bool.cond_true, Bool.cond_false, $ls,*]
      -- what is left differs in `Decidable` instances only, which `simp` does not rewrite
      try rfl))

/-- `lift_components [lemmas]`: the exact components of an effect, from its `_components`
lemma. -/
macro "lift_components" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  intro s c hc
  simp only [$ls,*]
  try (cases c <;> simp_all [Component.isMem])))

/-- `lift_closed`: `Reg.FlagsClosed R` for a literal list of registers, or one followed by a memory
operand's (`L ++ addrRegs am`, `addrRegs am`). -/
macro "lift_closed" : tactic =>
  `(tactic| simp [Reg.FlagsClosed, Reg.flags, Reg.isFlag, addrRegs_any_isFlag])

/-- `lift_params`: the flags of an effect's parameter are among its registers
(`∀ f ∈ F, .flag f ∈ R`), for `F` empty or `R` a literal list with the six flags. -/
macro "lift_params" : tactic => `(tactic| (
  intro f hf
  cases f <;> simp_all))

/-- `lift_fresh [defs]`: `∀ f ∈ fs, FlagFresh F e f` for a literal list of flags `fs`, by unfolding
`defs` (the effect and its flags function) at observationally equal states that agree on `F`, with
the hypotheses in context (a nonzero count). -/
macro "lift_fresh" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  intro f hf t t' h hF
  try simp only [FlagsAgree, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
    StatusFlags.get] at hF
  cases f <;> simp_all [$ls,*, Effect.flag, StatusFlagsOutcome.get,
    StatusFlagsOutcome.ofStatusFlags, h.read_reg, h.read_mem, h.read_gpr8, h.read_byteReg,
    AddrMode.addr_obs h]))

end X86Proofs.Lift
