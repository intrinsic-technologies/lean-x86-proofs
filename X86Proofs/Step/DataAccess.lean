import X86Proofs.Step.MemoryModel
import X86Proofs.Step.LogicalToLinear
import X86Proofs.Step.Debug
import X86Proofs.Core.Operand

/-!
# Data accesses, for any machine

A data access of lean-x86's generated code (`Logical_Mem_Read`, `Logical_Mem_Write`) goes through
the same stages on every machine: permission checks, the logical address record (which draws the
oracle bits), logical to linear, the data breakpoint check, linear to physical, and the physical
access byte by byte. The machines differ in three checks of the logical-to-linear stage and in
the translation; `DataModel σ` states those, and the rest is proved here once, for every width.

- `dataAccess s event`: the state after a data access, apart from what it reads or writes.
- `segBase seg`: the base of a segment, as lean-x86's `Get_Segment_Base` reads it (this file is
  the one that looks inside it); `nullSegmentWithBase b`: a 64-bit-mode data segment whose base is
  `b` (`segBase_nullSegmentWithBase`).
- `SegAccess seg off lin`: a data access through `seg` at offset `off` has linear address `lin`,
  under any flat 64-bit code segment (`SegAccess.flat`, `SegAccess.userStack`,
  `SegReady.access`).
- `IdentityAccess p lin count`: the translated record `p` of an access of `count` bytes puts
  byte `i` at physical address `lin + i`, in one fragment or two (an access that crosses a page).
  `physicalMemRead_run`, `physicalMemWrite_run`: the physical access of such a record is
  `memLoad` and `memStore` at `lin`.
- `DataModel σ`: what a data access needs of the state (`DataReady`), which bytes an access of
  each type may touch (`Accessible`), the three checks (`alignmentOff`, `canonical`, `lass`) and
  the translation (`translate`: an `IdentityAccess` record, the state unchanged).
- `DataReadable`, `DataWritable`: the bytes an operand reads or writes can be accessed.

From these, `logicalMemRead_run_seg_align` and `logicalMemWrite_run_seg_align`: a read or write of
8 to 128 bits through a segment, below the model's limit, is the memory operand's read or write at
the linear address plus the bookkeeping, and the access may cross a page. They are in
`Step/Memory.lean`, beside the bare machine's locked accesses, so that one file looks inside
`Logical_Mem_Read` and `Logical_Mem_Write`.

The bare machine's instance is in `Step/Memory.lean`, LinuxUser's in `LinuxUserProofs`.
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers
open X86.Machine.Bindings.PhysicalAccess

variable {σ : Type}

/--
The state after a data access, apart from what the access reads or writes: the address
translation uses up 464 oracle bits, and the physical access appends `event` (`load` or `store`)
to lean-x86's trace of memory accesses.
-/
def dataAccess (s : X86.State σ) (event : String) : X86.State σ :=
  { s with oracle := oracleSkip s.oracle 464,
           traceEventsRev := ("isa.memory", event) :: s.traceEventsRev }

@[simp] theorem Operand.read_reg_dataAccess [PhysicalMemory σ] {n : Nat} (s : X86.State σ)
    (event : String) (r : BitVec 5) :
    (Operand.reg r : Operand n).read (dataAccess s event) = (Operand.reg r : Operand n).read s :=
  rfl

/-! ### Segments -/

theorem flatData_system (isStack : Bool) : Is_System_Segment (flatData isStack) = .ok false := by
  cases isStack <;> rfl

/-- The base of segment `seg`, as lean-x86's `Get_Segment_Base` reads it from the descriptor's
base fields (0 if a base bit is uninitialized; `SegReady` rules that out). FS and GS are the
segments with a nonzero base in 64-bit mode. -/
def segBase (seg : Segment) : BitVec 64 :=
  match Get_Segment_Base seg with
  | .ok b => b
  | .error _ => 0

/-- A 64-bit-mode data segment with base `b`, as `arch_prctl(ARCH_SET_FS, b)` leaves FS (lean-x86's
`Null_Segment`, then `Set_Segment_Base b`): a null selector, the base's bits 0–15, 16–23 and 24–31
in descriptor bits 16–31, 32–39 and 56–63, its bits 32–63 in the low half of the high descriptor,
every other bit 0, and neither a code nor a stack segment. It is the segment the lifted IR's write
of a segment base installs (`Lift.Reg.write`), which needs only that its base reads back
(`segBase_nullSegmentWithBase`). -/
def nullSegmentWithBase (b : BitVec 64) : Segment :=
  { selector := 0
    descriptor := X86.Runtime.InitializedBits.ofValue (BitVec.ofNat 64
      (b.toNat % 2^16 * 2^16 + b.toNat / 2^16 % 2^8 * 2^32 + b.toNat / 2^24 % 2^8 * 2^56))
    descriptor_high := X86.Runtime.InitializedBits.ofValue (BitVec.ofNat 64 (b.toNat / 2^32))
    descriptor_valid := some false
    is_stack := some false
    is_code := some false
    is_64bit_mode_data_segment := some true }

/-- The value of three bit fields of 8, 8 and 16 bits read as one 32-bit field (lean-x86 states
`Segment_Descriptor.Base` at width 32, the fields' widths add up to it). -/
private theorem toNat_append_8_8_16 (x y : BitVec 8) (z : BitVec 16) :
    @BitVec.toNat 32 (BitVec.append (BitVec.append x y) z) =
      x.toNat * 2^24 + y.toNat * 2^16 + z.toNat := by
  have hy := y.isLt
  have hz := z.isLt
  rw [show @BitVec.toNat 32 (BitVec.append (BitVec.append x y) z) =
      (x.toNat <<< 8 ||| y.toNat) <<< 16 ||| z.toNat from rfl,
    ← Nat.shiftLeft_add_eq_or_of_lt hy, ← Nat.shiftLeft_add_eq_or_of_lt hz, Nat.shiftLeft_eq,
    Nat.shiftLeft_eq]
  omega

/-- `BitVec.extractLsb'_toNat` and `BitVec.toNat_ofNat` as rewrites with a proof: `simp` uses the
originals (proved by `rfl`) without one, and the kernel then checks the step by unfolding `/` and
`%` of a value that is not a numeral. -/
private theorem toNat_extractLsb'_div {n : Nat} (s m : Nat) (x : BitVec n) :
    (x.extractLsb' s m).toNat = x.toNat / 2^s % 2^m := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

private theorem toNat_ofNat_mod (w x : Nat) : (BitVec.ofNat w x).toNat = x % 2^w := by
  rw [BitVec.toNat_ofNat]

/-- The base of `nullSegmentWithBase b` reads back as `b`. -/
theorem getSegmentBase_nullSegmentWithBase (b : BitVec 64) :
    Get_Segment_Base (nullSegmentWithBase b) = .ok b := by
  simp only [Get_Segment_Base, Segment_Descriptor.Base.partial, Descriptor_High.Base_High.partial,
    nullSegmentWithBase, x86_runtime, pure_bind]
  refine congrArg Except.ok (BitVec.eq_of_toNat_eq ?_)
  simp only [toNat_append_8_8_16, toNat_extractLsb'_div, toNat_ofNat_mod, Nat.shiftLeft_eq,
    Nat.reducePow, Nat.div_one]
  have hb := b.isLt
  generalize b.toNat = n at hb ⊢
  simp only [Nat.reducePow] at hb
  have hlt : n % 65536 * 65536 + n / 65536 % 256 * 4294967296 +
      n / 16777216 % 256 * 72057594037927936 < 18446744073709551616 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  have h1 : (n % 65536 * 65536 + n / 65536 % 256 * 4294967296 +
      n / 16777216 % 256 * 72057594037927936) / 72057594037927936 % 256 = n / 16777216 % 256 := by
    omega
  have h2 : (n % 65536 * 65536 + n / 65536 % 256 * 4294967296 +
      n / 16777216 % 256 * 72057594037927936) / 4294967296 % 256 = n / 65536 % 256 := by omega
  have h3 : (n % 65536 * 65536 + n / 65536 % 256 * 4294967296 +
      n / 16777216 % 256 * 72057594037927936) / 65536 % 65536 = n % 65536 := by omega
  rw [h1, h2, h3]
  omega

@[simp] theorem segBase_nullSegmentWithBase (b : BitVec 64) :
    segBase (nullSegmentWithBase b) = b := by
  simp only [segBase, getSegmentBase_nullSegmentWithBase]

/-- A segment a segment-override prefix (FS or GS) can use for a 64-bit data access: its base
reads (`segBase`), it is a 64-bit-mode segment (so `Compute_Linear_Address` adds the base), not a
system segment, and its code flag is initialized (the alignment check reads it). -/
structure SegReady (seg : Segment) : Prop where
  base : Get_Segment_Base seg = .ok (segBase seg)
  mode64 : seg.is_64bit_mode_data_segment = some true
  system : Is_System_Segment seg = .ok false
  code : seg.is_code.isSome

/-- What a data access through segment `seg` at offset `off` needs of the segment: in 64-bit mode,
under any flat 64-bit code segment, its linear address is `lin`; it is not a system segment; its
code flag and selector can be read. `SegAccess.flat`: a flat data segment, `lin = off`;
`SegReady.access`: FS or GS, `lin = segBase seg + off`. -/
structure SegAccess (seg : Segment) (off lin : BitVec 64) : Prop where
  linear : ∀ {σ : Type} (s : X86.State σ) (cs : Segment), FlatCode64 cs → s.IA32_EFER.LMA = 1 →
    (Compute_Linear_Address seg off cs).run s = (.ok lin, s)
  system : Is_System_Segment seg = .ok false
  code : seg.is_code.isSome
  null : ∃ b, Is_Null_Segment_Selector seg.selector = .ok b

theorem isNullSegmentSelector_ok (sel : Segment_Selector) :
    ∃ b, Is_Null_Segment_Selector sel = .ok b :=
  ⟨_, rfl⟩

theorem SegAccess.flat (isStack : Bool) (off : BitVec 64) :
    SegAccess (flatData isStack) off off :=
  ⟨fun s _ hcs h => flatData_linear_address s off isStack hcs h, flatData_system isStack,
    by cases isStack <;> rfl, isNullSegmentSelector_ok _⟩

/-- The user profile's stack segment (SS) is flat: an offset is its own linear address (ENTER reads
the enclosing frames' pointers through SS itself). -/
theorem SegAccess.userStack (off : BitVec 64) : SegAccess userStackSegment off off :=
  ⟨fun s _ hcs h => computeLinearAddress_userStackSegment_run s off hcs h, rfl, rfl,
    isNullSegmentSelector_ok _⟩

theorem SegReady.access {seg : Segment} (h : SegReady seg) (off : BitVec 64) :
    SegAccess seg off (segBase seg + off) :=
  ⟨fun s _ hcs hl => computeLinearAddress_of_base s seg off _ hcs hl h.mode64 false h.system
      h.base,
    h.system, h.code, isNullSegmentSelector_ok _⟩

theorem nullDataSegment_system (seg : Segment) :
    Is_System_Segment (nullDataSegment seg) = .ok false :=
  (show Is_System_Segment (nullDataSegment seg) = Is_System_Segment (flatData true) from rfl).trans
    (flatData_system true)

theorem nullDataSegment_base (seg : Segment) : Get_Segment_Base (nullDataSegment seg) = .ok 0 :=
  (show Get_Segment_Base (nullDataSegment seg) = Get_Segment_Base (flatData true) from rfl).trans
    (by rfl)

/-- The null data segment of any segment whose code and 64-bit-mode flags are initialized (SS and
DS, on every machine) is flat: its base is 0, so an offset is its own linear address. It is the
segment a data access without a segment prefix goes through. -/
theorem SegAccess.nullData (seg : Segment) (hcode : seg.is_code.isSome)
    (hmode : seg.is_64bit_mode_data_segment.isSome) (off : BitVec 64) :
    SegAccess (nullDataSegment seg) off off := by
  refine ⟨fun s cs hcs hlma => ?_, nullDataSegment_system seg, hcode, isNullSegmentSelector_ok _⟩
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hmode
  have hm' : (nullDataSegment seg).is_64bit_mode_data_segment = some m := hm
  cases m
  · exact computeLinearAddress_of_unused_base s _ off hcs hlma hm' (nullDataSegment_system seg)
  · have := computeLinearAddress_of_base s (nullDataSegment seg) off 0 hcs hlma hm' false
      (nullDataSegment_system seg) (nullDataSegment_base seg)
    simpa using this

/-- The linear address record of a data access of `n` bits at offset `off` through `seg`, whose
linear address is `lin`. -/
noncomputable def accessLinear (s : X86.State σ) (seg : Segment) (off lin : BitVec 64) (n : Nat) :
    Address_Translation :=
  { (logicalAddressFromOracle s.oracle seg s.CPL off).1 with
    num_bytes := (n / 8 : Nat)
    linear_address := lin
    is_implicit_supervisor_mode_access := false }

/-! ### Checks that pass in 64-bit mode -/

theorem checkReadPermission_run_of_mode (s : X86.State σ) (segment : Segment)
    (hmode : In64BitMode s) : (Check_Read_Permission segment).run s = (.ok (), s) := by
  unfold Check_Read_Permission
  rw [specM_bind_run _ _ hmode]
  rfl

theorem checkWritePermission_run_of_mode (s : X86.State σ) (segment : Segment)
    (hmode : In64BitMode s) : (Check_Write_Permission segment).run s = (.ok (), s) := by
  unfold Check_Write_Permission
  rw [specM_bind_run _ _ hmode]
  rfl

/-! ### Physical accesses -/

theorem traceEvent_run {exception : Type} (s : X86.State σ) (channel message : String) :
    (X86.Runtime.traceEvent (exception := exception) channel message).run s =
      (.ok (), { s with traceEventsRev := (channel, message) :: s.traceEventsRev }) := rfl

section Physical

variable [PhysicalMemory σ]

theorem writePhysicalByte_run [instBindings : Bindings] {exception : Type} (s : X86.State σ)
    (hsmrr : Prelude.SMRRUnblocked instBindings s) (address : BitVec 64) (byte : UInt8)
    (h : (PhysicalMemory.read s.external address).isSome) :
    (writePhysicalByte (σ := σ) (exception := exception) address byte).run s =
      (.ok (), { s with external := PhysicalMemory.write s.external address byte }) := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
  unfold writePhysicalByte
  simp only [smrrBlocked_run s hsmrr, ExceptT.run, bind, ExceptT.bind, ExceptT.mk, StateT.bind,
    get, getThe, MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift,
    Functor.map, StateT.map, StateT.get, pure, ExceptT.bindCont, StateT.pure, Except.mapError,
    Bool.false_eq_true, ↓reduceIte, hb, Option.isNone_some, set, StateT.set]

/-- Writing bytes one state at a time is writing them into memory. -/
theorem foldl_write_external (items : List Nat) (address : Nat → BitVec 64)
    (byte : Nat → UInt8) (s : X86.State σ) :
    items.foldl (fun t i =>
        { t with external := PhysicalMemory.write t.external (address i) (byte i) }) s =
      { s with external :=
        items.foldl (fun m i => PhysicalMemory.write m (address i) (byte i)) s.external } := by
  induction items generalizing s with
  | nil => rfl
  | cons i items ih => exact ih _

/--
A translated access of `count` bytes that the physical layer reads and writes byte for byte at
the linear addresses `lin`, `lin + 1`, …: byte `i` is at physical address `lin + i`, whether the
record has one fragment or two (an access that crosses a page, each page translated on its own),
the fragment boundary lies inside the access, the memory type is write-back and the privilege
level is in range. It is what a model's translation returns for a data access
(`DataModel.translate`).
-/
structure IdentityAccess (p : Address_Translation) (lin : BitVec 64) (count : Nat) : Prop where
  cpl : 0 ≤ p.translation_cpl ∧ p.translation_cpl ≤ 3
  split : p.is_split_access = true →
    0 < p.translation1.size_in_bytes ∧ p.translation1.size_in_bytes < (count : Int)
  byte : ∀ i, physicalByteAddress p i = lin + BitVec.ofNat 64 i
  writeBack : p.translation1.memory_type = .Memory_Type_Write_Back

theorem checkTranslation_run {exception : Type} {p : Address_Translation} {lin : BitVec 64}
    (n : Nat) (hn : n % 8 = 0) (h : IdentityAccess p lin (n / 8)) (s : X86.State σ) :
    (checkTranslation (σ := σ) (exception := exception) p n).run s = (.ok (), s) := by
  unfold checkTranslation
  rw [specM_bind_run _ _ (byteCount_run_nat n hn s)]
  cases hs : p.is_split_access
  · rfl
  · obtain ⟨h1, h2⟩ := h.split hs
    have hfirst : ¬(p.translation1.size_in_bytes ≤ 0 ∨
        p.translation1.size_in_bytes ≥ ((n / 8 : Nat) : Int)) := by omega
    simp only [Bool.true_and, Int.ofNat_eq_natCast]
    split
    · rename_i hc
      exact absurd ((Bool.or_eq_true _ _).mp hc |>.imp of_decide_eq_true of_decide_eq_true) hfirst
    · rfl

theorem memLoad_eq_assembleBytes (m : σ) (addr : BitVec 64) (n : Nat) :
    memLoad m addr n = assembleBytes n (n / 8) fun i => memByte m (addr + BitVec.ofNat 64 i) :=
  rfl

/-- The physical read of `n` bits through a translated record that puts byte `i` at `lin + i`
(`IdentityAccess`), with the bytes present: the value in memory at `lin`, and the access is
traced. -/
theorem physicalMemRead_run [instBindings : Bindings] {p : Address_Translation} {lin : BitVec 64}
    (n : Nat) (hn : n % 8 = 0) (hid : IdentityAccess p lin (n / 8)) (s : X86.State σ)
    (hsmrr : Prelude.SMRRUnblocked instBindings s)
    (h : ∀ i, i < n / 8 → (PhysicalMemory.read s.external (lin + BitVec.ofNat 64 i)).isSome) :
    (Physical_Mem_Read (σ := σ) p n).run s =
      (.ok (memLoad s.external lin n),
        { s with traceEventsRev := ("isa.memory", "load") :: s.traceEventsRev }) := by
  have hc : X86.Runtime.inRange p.translation_cpl 0 3 = true := by
    simp only [x86_runtime, hid.cpl.1, decide_true, hid.cpl.2, Bool.and_self]
  have hread := readBytes_run_nat (exception := Empty) n hn (physicalByteAddress p)
    (fun i => memByte s.external (lin + BitVec.ofNat 64 i)) s hsmrr
    (fun i hi => by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h i hi)
      rw [hid.byte]
      simp [memByte, hb])
  unfold Physical_Mem_Read
  simp only [x86_runtime, pure_bind, hc]
  apply specM_liftNoSourceException_run
  change (do
    checkTranslation p n
    let value ← readBytes n (physicalByteAddress p)
    X86.Runtime.traceEvent "isa.memory" "load"
    pure value).run s = _
  rw [specM_bind_run _ _ (checkTranslation_run n hn hid s), specM_bind_run _ _ hread,
    specM_bind_run _ _ (traceEvent_run s _ _)]
  rfl

end Physical

section Model

variable [PhysicalMemory σ] [instBindings : Bindings] [Translate_Linear_To_Physical.Semantics σ]
  [Handle_Vectored_Event.Semantics σ] [MemoryModel σ]

theorem writeBytes_run {exception : Type} (n : Nat) (hn : n % 8 = 0)
    (address : Nat → BitVec 64) (value : BitVec (n : Int).toNat) (s : X86.State σ)
    (hsmrr : Prelude.SMRRUnblocked instBindings s)
    (h : ∀ i, i < n / 8 → (PhysicalMemory.read s.external (address i)).isSome) :
    (writeBytes (σ := σ) (exception := exception) (n : Int) address value).run s =
      (.ok (), { s with external := (List.range (n / 8)).foldl (fun m i =>
        PhysicalMemory.write m (address i) (UInt8.ofNat (value.toNat >>> (8 * i)))) s.external }) := by
  unfold writeBytes
  rw [specM_bind_run _ _ (byteCount_run_nat n hn s)]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range']
  have hloop := specM_forIn_foldl_run (exception := exception) (List.range (n / 8))
    (fun i (_ : PUnit) => do
      writePhysicalByte (σ := σ) (exception := exception) (address i)
        (UInt8.ofNat (value.toNat >>> (8 * i)))
      pure (.yield ()))
    (fun i t => { t with
      external := PhysicalMemory.write t.external (address i)
        (UInt8.ofNat (value.toNat >>> (8 * i))) })
    (fun t => Prelude.SMRRUnblocked instBindings t ∧
      ∀ i, i < n / 8 → (PhysicalMemory.read t.external (address i)).isSome) s ⟨hsmrr, h⟩
    (by
      intro i hi t ht
      rw [specM_bind_run _ _ (writePhysicalByte_run t ht.1 (address i) _
        (ht.2 i (by simpa using hi)))]
      rfl)
    (by
      intro i hi t ht
      exact ⟨ht.1, fun j hj => MemoryLayout.write_present _ _ _ _ (ht.2 j hj)⟩)
  rw [specM_bind_run _ _ hloop, foldl_write_external]
  rfl

/-- The physical write of `n` bits through a translated record that puts byte `i` at `lin + i`
(`IdentityAccess`), with the bytes present: byte `i` of the value goes to `lin + i`, and the
access is traced. -/
theorem physicalMemWrite_run {p : Address_Translation} {lin : BitVec 64}
    (n : Nat) (hn : n % 8 = 0) (hid : IdentityAccess p lin (n / 8)) (value : BitVec n)
    (s : X86.State σ) (hsmrr : Prelude.SMRRUnblocked instBindings s)
    (h : ∀ i, i < n / 8 → (PhysicalMemory.read s.external (lin + BitVec.ofNat 64 i)).isSome) :
    (Physical_Mem_Write (σ := σ) p n value).run s =
      (.ok (), { s with
        external := memStore s.external lin value
        traceEventsRev := ("isa.memory", "store") :: s.traceEventsRev }) := by
  have hc : X86.Runtime.inRange p.translation_cpl 0 3 = true := by
    simp only [x86_runtime, hid.cpl.1, decide_true, hid.cpl.2, Bool.and_self]
  have hwrite := writeBytes_run (exception := Empty) n hn (physicalByteAddress p) value s hsmrr
    (fun i hi => by rw [hid.byte]; exact h i hi)
  unfold Physical_Mem_Write
  simp only [x86_runtime, pure_bind, hc]
  apply specM_liftNoSourceException_run
  change (do
    checkTranslation p n
    writeBytes n (physicalByteAddress p) value
    X86.Runtime.traceEvent "isa.memory" "store").run s = _
  rw [specM_bind_run _ _ (checkTranslation_run n hn hid s), specM_bind_run _ _ hwrite,
    traceEvent_run]
  simp only [memStore, hid.byte]

/--
What the library's data-access lemmas ask of a machine, beside its `MemoryModel`. Each law is
proved once per machine; the stages of an access that every machine shares are proved from them
in this file.
-/
class DataModel (σ : Type) [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] where
  /-- The facts of the state a data access needs. -/
  DataReady : X86.State σ → Prop
  /-- An access of type `access` may touch the `len` bytes of the memory at linear address
  `lin`: for a read they can be read, for a write or a read-modify-write they can be written. -/
  Accessible : Memory_Access_Type → σ → BitVec 64 → Nat → Prop
  /-- CS is a flat 64-bit code segment. -/
  dataReady_cs : ∀ {s : X86.State σ}, DataReady s → FlatCode64 s.CS
  /-- Long mode is active. -/
  dataReady_lma : ∀ {s : X86.State σ}, DataReady s → s.IA32_EFER.LMA = 1
  /-- Data breakpoints are disabled. -/
  dataReady_debug : ∀ {s : X86.State σ}, DataReady s → Prelude.DR7.BreakpointsDisabled s.DR7
  /-- The privilege level is in the range lean-x86 asserts on a physical access. -/
  dataReady_cpl : ∀ {s : X86.State σ}, DataReady s → 0 ≤ s.CPL ∧ s.CPL ≤ 3
  /-- No physical address is in the SMRR range. -/
  dataReady_smrr : ∀ {s : X86.State σ}, DataReady s → Prelude.SMRRUnblocked ‹Bindings› s
  /-- An access draws oracle bits and changes nothing readiness reads. -/
  dataReady_oracle : ∀ {s : X86.State σ}, DataReady s →
    ∀ o, DataReady { s with oracle := o }
  /-- A state ready to step is ready for a data access. -/
  modelReady_dataReady : ∀ {s : X86.State σ}, MemoryModel.ModelReady s → DataReady s
  /-- `DataReady` reads only what no instruction writes (`fixedPart`) and the memory. -/
  dataReady_of_fixedPart : ∀ {s t : X86.State σ}, DataReady s → fixedPart t = fixedPart s →
    t.external = s.external → DataReady t
  /-- SS and DS can carry a data access: their code and 64-bit-mode flags are initialized. -/
  modelReady_segments : ∀ {s : X86.State σ}, MemoryModel.ModelReady s → ∀ b : Bool,
    (if b = true then s.SS else s.DS).is_code.isSome ∧
      (if b = true then s.SS else s.DS).is_64bit_mode_data_segment.isSome
  /-- A store to the `len` bytes at linear address `lin` leaves the machine ready: on the bare
  machine it misses the page tables; a LinuxUser process's readiness does not read memory. -/
  StoreSafe : BitVec 64 → Nat → Prop
  /-- A safe store below the model's limit keeps the model's facts of a state ready to step. -/
  modelReady_memStore : ∀ {s t : X86.State σ} (lin : BitVec 64) {n : Nat} (v : BitVec n),
    MemoryModel.ModelReady s → lin.toNat + n / 8 ≤ MemoryLayout.limit (σ := σ) →
    StoreSafe lin (n / 8) → fixedPart t = fixedPart s → t.external = memStore s.external lin v →
    MemoryModel.ModelReady t
  /-- Alignment checking is off. -/
  alignmentOff : ∀ {s : X86.State σ}, DataReady s →
    Is_Alignment_Checking_Enabled.run s = (.ok false, s)
  /-- Addresses below the model's limit are canonical, with or without LAM masking (`ignoreLAM`,
  which an instruction fetch and a branch target's check set). -/
  canonical : ∀ {s : X86.State σ}, DataReady s → ∀ (lin : BitVec 64) (count : Nat), 0 < count →
    lin.toNat + count ≤ MemoryLayout.limit (σ := σ) → ∀ (ignoreLAM : Bool := false),
    (Is_Canonical_Wrt_Paging_Mode lin ((count : Int) * 8) ignoreLAM).run s = (.ok true, s)
  /-- The LASS check passes. -/
  lass : ∀ {s : X86.State σ}, DataReady s → ∀ linear : Address_Translation,
    (Check_LASS_Violation linear).run s = (.ok (), s)
  /-- Accessible bytes are present. -/
  accessible_present : ∀ {access : Memory_Access_Type} {m : σ} {lin : BitVec 64} {len : Nat},
    Accessible access m lin len →
    ∀ i, i < len → (PhysicalMemory.read m (lin + BitVec.ofNat 64 i)).isSome
  /-- A byte write keeps which bytes an access may touch. -/
  accessible_write : ∀ {access : Memory_Access_Type} {m : σ} {lin : BitVec 64} {len : Nat}
    (a : BitVec 64) (b : UInt8), Accessible access m lin len →
    Accessible access (PhysicalMemory.write m a b) lin len
  /-- A byte written where a write may touch reads back. -/
  read_write_self : ∀ (m : σ) (lin : BitVec 64) (len : Nat) (b : UInt8),
    Accessible .Memory_Write m lin len → lin.toNat + len ≤ MemoryLayout.limit (σ := σ) →
    ∀ i, i < len →
      PhysicalMemory.read (PhysicalMemory.write m (lin + BitVec.ofNat 64 i) b)
        (lin + BitVec.ofNat 64 i) = some b
  /-- A byte write leaves every address at another offset in its 4 KiB page: an address and the
  storage it reaches share their offset in the page. -/
  read_write_offset : ∀ (m : σ) (a a' : BitVec 64) (b : UInt8), a.toNat % 4096 ≠ a'.toNat % 4096 →
    PhysicalMemory.read (PhysicalMemory.write m a b) a' = PhysicalMemory.read m a'
  /-- The translation of an access of `count` bytes (at most a page, so it touches at most two)
  below the model's limit, to bytes the access may touch: a record that puts byte `i` at its
  linear address (`IdentityAccess`), in one fragment or one per page, and the state is
  unchanged. -/
  translate : ∀ {s : X86.State σ}, DataReady s → ∀ (linear : Address_Translation)
    (access : Memory_Access_Type) (count : Nat), linear.num_bytes = count → 0 < count →
    count ≤ 4096 →
    linear.is_shadow_stack_access = false → linear.is_implicit_supervisor_mode_access = false →
    linear.translation_cpl = s.CPL →
    linear.linear_address.toNat + count ≤ MemoryLayout.limit (σ := σ) →
    Accessible access s.external linear.linear_address count →
    ∃ p, (Translate_Linear_To_Physical.interpreted linear access).run s = (.ok p, s) ∧
      IdentityAccess p linear.linear_address count

variable [DataModel σ]

/-- The `len` bytes at `addr` can be read: they lie below the model's limit and a read may touch
them (present in RAM on the bare machine; mapped readable in a LinuxUser process). -/
structure DataReadable (s : X86.State σ) (addr : BitVec 64) (len : Nat) : Prop where
  low : addr.toNat + len ≤ memoryLimit σ
  mem : DataModel.Accessible .Memory_Read s.external addr len

/-- Readability depends only on memory. -/
theorem DataReadable.of_external_eq {s t : X86.State σ} {addr : BitVec 64} {len : Nat}
    (h : DataReadable s addr len) (he : t.external = s.external) : DataReadable t addr len :=
  ⟨h.low, he ▸ h.mem⟩

/-- The `len` bytes at `addr` can be written in place: they lie below the model's limit, a write
may touch them (present in RAM on the bare machine; mapped writable in a LinuxUser process), and
the store leaves the machine ready (`DataModel.StoreSafe`). They may cross a page. -/
structure DataWritable (s : X86.State σ) (addr : BitVec 64) (len : Nat) : Prop where
  low : addr.toNat + len ≤ memoryLimit σ
  mem : DataModel.Accessible .Memory_Write s.external addr len
  safe : DataModel.StoreSafe (σ := σ) addr len

/-- Writability depends only on memory. -/
theorem DataWritable.of_external_eq {s t : X86.State σ} {addr : BitVec 64} {len : Nat}
    (h : DataWritable s addr len) (he : t.external = s.external) : DataWritable t addr len :=
  ⟨h.low, he ▸ h.mem, h.safe⟩

end Model

end X86Proofs
