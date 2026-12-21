import X86Proofs.Refine.Store
import X86Proofs.Program.ReadWrite.Store
import X86Proofs.Step.Memory

/-!
# Fields: memory facts that say what they read

A layout's atoms (`Refine/Atom.lean`) state registers, loads, words, regions and read-only bytes;
none states an arbitrary proposition about memory (a buffer's bytes as a specification's array, a
record's header, a callee's summary of what it wrote). A **field** is such a proposition, with the
bytes it reads:

- `AgreeOn reads m m'`: memories `m` and `m'` agree on the bytes of `reads`, byte `i` of a region
  `r` at `BitVec.ofNat 64 (r.start + i)` (as lean-x86's `MemoryRegion.HasBytes` indexes a region:
  a region past `2 ^ 64` wraps). Equality, symmetry, transitivity; fewer regions
  (`AgreeOn.of_within`, `AgreeOn.of_subset`); two adjacent regions as one (`AgreeOn.join`).
- `Field`: `holds : Ram → Prop`, the bytes it reads (`reads`), and `stable`: it holds of every
  memory that agrees with one where it holds on those bytes. Atom `.field F` states it
  (`Refine/Atom.lean`), so that a layout, `x86_block`'s hypothesis or a contract's atoms can.
- **Carrying a field** is reading its bytes, as a load's are read: past a write frame whose regions
  each of its read regions lies outside or is empty (`ReadsOutside`, `Outside` per region:
  `Field.produce`, from `AgreeOn.of_frame`), and past a store whose bytes miss each of its read
  regions (`ReadsMiss`, `RangeApart` per region, which an empty one holds of:
  `Field.memStore`). Both are stated per region so that a
  tactic decides each as it decides a load's: `x86_refine` and `x86_block`
  (`Refine/Tactic.lean`'s `fieldOn`) carry a `.field` atom so, through a block's stores and the
  write frame of a call (`FrameInfo.Returned.written`).
- **Loads.** `memLoad_of_agreeOn`: a load inside the regions reads the same in two memories that
  agree on them (from `memLoad_congr`); `AgreeOn.memLoad_at` and `AgreeOn.memLoad_self`, the same
  by an offset into a region at `b.toNat`, which may wrap.
- **Stores.** `AgreeOn.memStore`: one store in two memories keeps their agreement;
  `AgreeOn.memStore_cons`, and they agree on the stored bytes (`memStore_getElem?_congr`). What a
  relational contract (`VM/ReadSets.lean`) is proved from.
- **Bytes.** `Field.bytes a bs`: the `n` bytes at `a` are `bs : Vector UInt8 n`, reading
  `⟨a.toNat, n⟩` (`Atom.bytes a bs`, its atom). `valueBytes v`, the bytes a store of `v` writes:
  `Field.bytes_memStore` (a store makes its field), `Field.bytes_memLoad` (the field read back as
  the value), `Field.bytes_of_memLoad` (a load and its bytes' presence as the field).
-/

namespace X86Proofs.Refine

open X86 X86.Machine X86.UserProcess X86Proofs Prelude

/-! ### Agreement on regions -/

/-- Memories `m` and `m'` agree on the bytes of `reads`: byte `i` of each region `r`, at
`BitVec.ofNat 64 (r.start + i)` (as `MemoryRegion.HasBytes` indexes it). -/
def AgreeOn (reads : List MemoryRegion) (m m' : Ram) : Prop :=
  ∀ r ∈ reads, ∀ i < r.size, m[BitVec.ofNat 64 (r.start + i)]? = m'[BitVec.ofNat 64 (r.start + i)]?

/-- Byte `i` of a region at `a.toNat` is `a + i`. -/
private theorem ofNat_toNat_add' (a : BitVec 64) (i : Nat) :
    BitVec.ofNat 64 (a.toNat + i) = a + BitVec.ofNat 64 i := by
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A memory agrees with itself. -/
theorem AgreeOn.refl (reads : List MemoryRegion) (m : Ram) : AgreeOn reads m m :=
  fun _ _ _ _ => rfl

/-- Agreement is symmetric. -/
theorem AgreeOn.symm {reads : List MemoryRegion} {m m' : Ram} (h : AgreeOn reads m m') :
    AgreeOn reads m' m :=
  fun r hr i hi => (h r hr i hi).symm

/-- Agreement is transitive. -/
theorem AgreeOn.trans {reads : List MemoryRegion} {m m' m'' : Ram} (h : AgreeOn reads m m')
    (h' : AgreeOn reads m' m'') : AgreeOn reads m m'' :=
  fun r hr i hi => (h r hr i hi).trans (h' r hr i hi)

/-- Memories agree on no region. -/
theorem AgreeOn.nil (m m' : Ram) : AgreeOn [] m m' := fun _ h => nomatch h

/-- Agreement on some of the regions. -/
theorem AgreeOn.of_subset {small big : List MemoryRegion} {m m' : Ram} (h : AgreeOn big m m')
    (hs : small ⊆ big) : AgreeOn small m m' :=
  fun r hr => h r (hs hr)

/-- Agreement on regions that lie within others, as numbers. -/
theorem AgreeOn.of_within {small big : List MemoryRegion} {m m' : Ram} (h : AgreeOn big m m')
    (hw : RegionsWithin small big) : AgreeOn small m m' := by
  intro r hr i hi
  obtain ⟨r', hr', h1, h2⟩ := hw r hr
  have := h r' hr' (r.start - r'.start + i) (by omega)
  rwa [show r'.start + (r.start - r'.start + i) = r.start + i by omega] at this

/-- Agreement on a region and on others. -/
theorem agreeOn_cons {r : MemoryRegion} {rs : List MemoryRegion} {m m' : Ram} :
    AgreeOn (r :: rs) m m' ↔ AgreeOn [r] m m' ∧ AgreeOn rs m m' := by
  constructor
  · intro h
    exact ⟨fun r' hr' => h r' (by simp_all), fun r' hr' => h r' (List.mem_cons_of_mem _ hr')⟩
  · rintro ⟨h, h'⟩ r' hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact h _ List.mem_cons_self
    · exact h' r' hr'

/-- Agreement on two lists of regions. -/
theorem agreeOn_append {rs rs' : List MemoryRegion} {m m' : Ram} :
    AgreeOn (rs ++ rs') m m' ↔ AgreeOn rs m m' ∧ AgreeOn rs' m m' := by
  constructor
  · intro h
    exact ⟨fun r hr => h r (List.mem_append_left _ hr),
      fun r hr => h r (List.mem_append_right _ hr)⟩
  · rintro ⟨h, h'⟩ r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact h r hr
    · exact h' r hr

/-- **Two adjacent regions as one**: the `k` bytes at `a` and the `l` after them (modulo
`2 ^ 64`). -/
theorem AgreeOn.join {a : BitVec 64} {k l : Nat} {rest : List MemoryRegion} {m m' : Ram}
    (h : AgreeOn (⟨a.toNat, k⟩ :: ⟨(a + BitVec.ofNat 64 k).toNat, l⟩ :: rest) m m') :
    AgreeOn (⟨a.toNat, k + l⟩ :: rest) m m' := by
  intro r hr i hi
  rcases List.mem_cons.mp hr with rfl | hr
  · dsimp only at hi ⊢
    by_cases hik : i < k
    · exact h _ List.mem_cons_self i hik
    · have := h _ (List.mem_cons_of_mem _ List.mem_cons_self) (i - k) (by dsimp only; omega)
      dsimp only at this
      rwa [ofNat_toNat_add', BitVec.add_assoc, ← BitVec.ofNat_add,
        Nat.add_sub_cancel' (by omega), ← ofNat_toNat_add'] at this
  · exact h r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)) i hi

/-! ### Loads -/

/-- **A load from two memories that agree on its bytes**: the `n / 8` bytes at `a`, inside a
region of `reads`, read the same in both. -/
theorem memLoad_of_agreeOn {reads : List MemoryRegion} {m m' : Ram} (h : AgreeOn reads m m')
    {a : BitVec 64} {n : Nat} (hin : InRegions reads a (n / 8)) :
    memLoad m a n = memLoad m' a n := by
  obtain ⟨r, hr, h1, h2, -⟩ := hin
  apply memLoad_congr
  intro i hi
  have hx : a + BitVec.ofNat 64 i = BitVec.ofNat 64 (r.start + (a.toNat - r.start + i)) := by
    rw [show r.start + (a.toNat - r.start + i) = a.toNat + i by omega, ofNat_toNat_add']
  simp only [memByte, PhysicalMemory.read]
  rw [hx, h r hr _ (by omega)]

/-- A load `off` bytes into a region `⟨b.toNat, k⟩` of `reads`, inside it (modulo `2 ^ 64`),
reads the same in two memories that agree on `reads`. -/
theorem AgreeOn.memLoad_at {reads : List MemoryRegion} {m m' : Ram} (h : AgreeOn reads m m')
    {b : BitVec 64} {k : Nat} (hr : ⟨b.toNat, k⟩ ∈ reads) (off : Nat) {n : Nat}
    (hk : off + n / 8 ≤ k) :
    memLoad m (b + BitVec.ofNat 64 off) n = memLoad m' (b + BitVec.ofNat 64 off) n := by
  apply memLoad_congr
  intro i hi
  have hx :
      b + BitVec.ofNat 64 off + BitVec.ofNat 64 i = BitVec.ofNat 64 (b.toNat + (off + i)) := by
    rw [ofNat_toNat_add', BitVec.ofNat_add, BitVec.add_assoc]
  simp only [memByte, PhysicalMemory.read]
  rw [hx, h _ hr (off + i) (show off + i < k by omega)]

/-- A load at the start of a region `⟨a.toNat, k⟩` of `reads`, inside it, reads the same in two
memories that agree on `reads`. -/
theorem AgreeOn.memLoad_self {reads : List MemoryRegion} {m m' : Ram} (h : AgreeOn reads m m')
    {a : BitVec 64} {k : Nat} (hr : ⟨a.toNat, k⟩ ∈ reads) {n : Nat} (hk : n / 8 ≤ k) :
    memLoad m a n = memLoad m' a n := by
  have := h.memLoad_at hr 0 (n := n) (by omega)
  simpa using this

/-! ### Stores -/

/-- A store's byte at `x` in two memories: the same where the store writes `x`, else as the two
memories' bytes at `x`. -/
theorem memStore_getElem?_congr {m₁ m₂ : Ram} (a : BitVec 64) {n : Nat} (v : BitVec n)
    {x : BitVec 64} (h : (∃ i < n / 8, a + BitVec.ofNat 64 i = x) ∨ m₁[x]? = m₂[x]?) :
    (memStore m₁ a v)[x]? = (memStore m₂ a v)[x]? := by
  rw [memStore_eq_foldl, memStore_eq_foldl]
  have h' : (∃ i ∈ List.range (n / 8), a + BitVec.ofNat 64 i = x) ∨ m₁[x]? = m₂[x]? := by
    rcases h with ⟨i, hi, he⟩ | h
    · exact .inl ⟨i, List.mem_range.mpr hi, he⟩
    · exact .inr h
  clear h
  generalize List.range (n / 8) = items at h' ⊢
  induction items generalizing m₁ m₂ with
  | nil =>
    rcases h' with ⟨i, hi, -⟩ | h'
    · simp at hi
    · exact h'
  | cons j items ih =>
    simp only [List.foldl_cons]
    apply ih
    by_cases hj : a + BitVec.ofNat 64 j = x
    · exact .inr (by simp [hj])
    · rcases h' with ⟨i, hi, he⟩ | h'
      · rcases List.mem_cons.mp hi with rfl | hi
        · exact absurd he hj
        · exact .inl ⟨i, hi, he⟩
      · exact .inr (by simp [Std.ExtHashMap.getElem?_insert, hj, h'])

/-- **One store in two memories keeps their agreement.** -/
theorem AgreeOn.memStore {reads : List MemoryRegion} {m₁ m₂ : Ram} (h : AgreeOn reads m₁ m₂)
    (a : BitVec 64) {n : Nat} (v : BitVec n) :
    AgreeOn reads (memStore m₁ a v) (memStore m₂ a v) :=
  fun r hr i hi => memStore_getElem?_congr a v (.inr (h r hr i hi))

/-- One store in two memories: they agree on the stored bytes too. -/
theorem AgreeOn.memStore_cons {reads : List MemoryRegion} {m₁ m₂ : Ram} (h : AgreeOn reads m₁ m₂)
    (a : BitVec 64) {n : Nat} (v : BitVec n) :
    AgreeOn (⟨a.toNat, n / 8⟩ :: reads) (X86Proofs.memStore m₁ a v)
      (X86Proofs.memStore m₂ a v) := by
  intro r hr i hi
  rcases List.mem_cons.mp hr with rfl | hr
  · exact memStore_getElem?_congr a v (.inl ⟨i, hi, (ofNat_toNat_add' a i).symm⟩)
  · exact h.memStore a v r hr i hi

/-! ### Carrying: past a frame, past a store -/

/-- Each region of `reads`, as the bytes at `BitVec.ofNat 64 r.start`, is empty or lies outside
`regions` (`Outside`): a write frame of `regions` keeps them (`AgreeOn.of_frame`). An empty region
(a list that may be empty, and then anywhere) has no byte to keep, wherever it is. -/
def ReadsOutside (regions reads : List MemoryRegion) : Prop :=
  ∀ r ∈ reads, r.size = 0 ∨ Outside regions (BitVec.ofNat 64 r.start) r.size

/-- The `n` bytes at `a` miss each region of `reads`, as addresses (`RangeApart`, a load's test): a
store there keeps them (`AgreeOn.of_memStore`). -/
def ReadsMiss (reads : List MemoryRegion) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ r ∈ reads, RangeApart a n (BitVec.ofNat 64 r.start) r.size

/-- No region lies anywhere: outside every frame. -/
theorem ReadsOutside.nil (regions : List MemoryRegion) : ReadsOutside regions [] :=
  fun _ h => nomatch h

/-- One region more, empty or outside the frame's regions. -/
theorem ReadsOutside.cons_or_empty {regions rs : List MemoryRegion} {s k : Nat}
    (h : k = 0 ∨ Outside regions (BitVec.ofNat 64 s) k) (t : ReadsOutside regions rs) :
    ReadsOutside regions (⟨s, k⟩ :: rs) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact h
  · exact t r hr

/-- One region more, outside the frame's regions. -/
theorem ReadsOutside.cons {regions rs : List MemoryRegion} {s k : Nat}
    (h : Outside regions (BitVec.ofNat 64 s) k) (t : ReadsOutside regions rs) :
    ReadsOutside regions (⟨s, k⟩ :: rs) :=
  .cons_or_empty (.inr h) t

/-- One region more at an address, `⟨b.toNat, k⟩`: empty, or its `k` bytes at `b` outside the
frame's regions (a list that may be empty, and then anywhere: a fact `n = 0 ∨ …`). -/
theorem ReadsOutside.cons_toNat_or_empty {regions rs : List MemoryRegion} {b : BitVec 64}
    {k : Nat} (h : k = 0 ∨ Outside regions b k) (t : ReadsOutside regions rs) :
    ReadsOutside regions (⟨b.toNat, k⟩ :: rs) :=
  .cons_or_empty (by rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq]) t

/-- One region more at an address, `⟨b.toNat, k⟩`, its `k` bytes at `b` outside the frame's
regions. -/
theorem ReadsOutside.cons_toNat {regions rs : List MemoryRegion} {b : BitVec 64} {k : Nat}
    (h : Outside regions b k) (t : ReadsOutside regions rs) :
    ReadsOutside regions (⟨b.toNat, k⟩ :: rs) :=
  .cons_toNat_or_empty (.inr h) t

/-- No region: a store misses it. -/
theorem ReadsMiss.nil (a : BitVec 64) (n : Nat) : ReadsMiss [] a n := fun _ h => nomatch h

/-- One region more, which the store's bytes miss. -/
theorem ReadsMiss.cons {rs : List MemoryRegion} {a : BitVec 64} {n s k : Nat}
    (h : RangeApart a n (BitVec.ofNat 64 s) k) (t : ReadsMiss rs a n) :
    ReadsMiss (⟨s, k⟩ :: rs) a n := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact h
  · exact t r hr

/-- One region more at an address, `⟨b.toNat, k⟩`, which the store's bytes miss. -/
theorem ReadsMiss.cons_toNat {rs : List MemoryRegion} {a b : BitVec 64} {n k : Nat}
    (h : RangeApart a n b k) (t : ReadsMiss rs a n) : ReadsMiss (⟨b.toNat, k⟩ :: rs) a n :=
  .cons (by rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq]) t

/-- Byte `i` of bytes outside the regions is outside them. -/
private theorem outside_byte {regions : List MemoryRegion} {s : BitVec 64} {k i : Nat}
    (h : Outside regions s k) (hi : i < k) : Outside regions (s + BitVec.ofNat 64 i) 1 := by
  have hw := h.1
  have hx : (s + BitVec.ofNat 64 i).toNat = s.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, fun r hr => ?_⟩
  rcases h.2 r hr with h' | h' <;> omega

/-- **A write frame keeps the bytes outside its regions**: the memories before and after it agree
on `reads` when each region of `reads` is empty or lies outside the frame's regions. -/
theorem AgreeOn.of_frame {o m : Ram} {regions reads : List MemoryRegion}
    (hf : RamWriteFrame o m regions) (h : ReadsOutside regions reads) : AgreeOn reads o m := by
  intro r hr i hi
  rcases h r hr with h0 | ho
  · omega
  rw [BitVec.ofNat_add]
  exact (hf.outside _ (outside_byte ho hi)).symm

/-- **A store keeps the bytes it misses**: the memories before and after a store agree on `reads`
when its bytes miss each region of `reads`. -/
theorem AgreeOn.of_memStore {reads : List MemoryRegion} {m : Ram} {a : BitVec 64} {n : Nat}
    (v : BitVec n) (h : ReadsMiss reads a (n / 8)) :
    AgreeOn reads m (X86Proofs.memStore m a v) := by
  intro r hr i hi
  rw [memStore_getElem?_of_ne m a v _ fun j hj => by
    rw [BitVec.ofNat_add]
    exact h r hr j hj i hi]

/-! ### Fields -/

/-- A fact about memory with the bytes it reads: `holds`, true of every memory that agrees on
`reads` with one where it is (`stable`). An atom states one (`Atom.field`). -/
structure Field where
  /-- The fact, of a memory. -/
  holds : Ram → Prop
  /-- The regions whose bytes it reads. -/
  reads : List MemoryRegion
  /-- It reads no other bytes. -/
  stable : ∀ m m', AgreeOn reads m m' → holds m → holds m'

/-- **A field across a write frame** whose regions each of its read regions lies outside. -/
theorem Field.produce (F : Field) {o m : Ram} {regions : List MemoryRegion} (h : F.holds o)
    (hf : RamWriteFrame o m regions) (hout : ReadsOutside regions F.reads) : F.holds m :=
  F.stable o m (AgreeOn.of_frame hf hout) h

/-- **A field across a store** whose bytes miss each of its read regions. -/
theorem Field.memStore (F : Field) {m : Ram} (h : F.holds m) {a : BitVec 64} {n : Nat}
    (v : BitVec n) (hmiss : ReadsMiss F.reads a (n / 8)) : F.holds (X86Proofs.memStore m a v) :=
  F.stable m _ (AgreeOn.of_memStore v hmiss) h

/-! ### Bytes -/

/-- The `n` bytes at `a` are `bs` (each present): a field reading `⟨a.toNat, n⟩`. -/
def Field.bytes (a : BitVec 64) {n : Nat} (bs : Vector UInt8 n) : Field where
  holds m := ∀ i (hi : i < n), m[a + BitVec.ofNat 64 i]? = some bs[i]
  reads := [⟨a.toNat, n⟩]
  stable m m' h hb i hi := by
    have := h _ List.mem_cons_self i hi
    dsimp only at this
    rw [ofNat_toNat_add'] at this
    rw [← this]
    exact hb i hi

/-- `Field.bytes a bs` holds: byte `i` at `a + i` is `bs[i]`. -/
theorem Field.bytes_holds {a : BitVec 64} {n : Nat} {bs : Vector UInt8 n} {m : Ram} :
    (Field.bytes a bs).holds m ↔ ∀ i (hi : i < n), m[a + BitVec.ofNat 64 i]? = some bs[i] :=
  Iff.rfl

/-- The bytes a store of `v` writes: byte `i` of `v`, little-endian (`storedByte`). -/
def valueBytes {n : Nat} (v : BitVec n) : Vector UInt8 (n / 8) :=
  Vector.ofFn fun i => storedByte v i

/-- Byte `i` of `valueBytes v`. -/
@[simp] theorem valueBytes_getElem {n : Nat} (v : BitVec n) {i : Nat} (hi : i < n / 8) :
    (valueBytes v)[i] = storedByte v i := by
  simp [valueBytes]

/-- **A store makes its field**: after a store of `v` at `a` (of at most `2 ^ 64` bytes), the bytes
at `a` are `v`'s. -/
theorem Field.bytes_memStore (m : Ram) (a : BitVec 64) {n : Nat} (v : BitVec n)
    (hn : n / 8 ≤ 2 ^ 64) : (Field.bytes a (valueBytes v)).holds (X86Proofs.memStore m a v) := by
  intro i hi
  rw [valueBytes_getElem]
  exact memStore_getElem?_self_of_le m a v hn i hi

/-- **A load as its field**: where the `n / 8` bytes at `a` are present and the `n`-bit load there
is `v`, the bytes at `a` are `v`'s (a return slot's frame atoms, `.readable` and `.mem`, as a
field). -/
theorem Field.bytes_of_memLoad {m : Ram} {a : BitVec 64} {n : Nat} {v : BitVec n}
    (hp : ∀ i < n / 8, (m[a + BitVec.ofNat 64 i]?).isSome) (h : memLoad m a n = v) :
    (Field.bytes a (valueBytes v)).holds m := by
  intro i hi
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hp i hi)
  rw [valueBytes_getElem, ← h, storedByte_memLoad m a i hi, hb]
  simp [memByte, PhysicalMemory.read, hb]

/-- **A field of a value's bytes, read**: where the bytes at `a` are `v`'s (`n` a multiple of 8),
the `n`-bit load at `a` is `v`. -/
theorem Field.bytes_memLoad {m : Ram} {a : BitVec 64} {n : Nat} {v : BitVec n} (hn : n % 8 = 0)
    (h : (Field.bytes a (valueBytes v)).holds m) : memLoad m a n = v := by
  apply memLoad_eq_of_memByte hn
  intro i hi
  simp only [memByte, PhysicalMemory.read]
  rw [h i hi, valueBytes_getElem]
  rfl

end X86Proofs.Refine
