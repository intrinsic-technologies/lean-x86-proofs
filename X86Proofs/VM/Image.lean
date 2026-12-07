import X86Proofs.VM.Func

/-!
# The image: the program a VM runs

An image registers each function a program
uses under its name, with its placement (`Entry`), maps the entry address of every function a
pointer may name to that function (`fnAt`), and holds the code of every function, which no store
may write. It is the only closed thing in the VM: calling a name it does not register, or an
address `fnAt` does not resolve, is stuck.

- `Image.func img f` is `f`'s blocks at its placement, `Image.blockAddr img f b` the address of its
  block `b`. `Entry.func` and `Entry.addr` are the same for one entry (its entry address is its
  entry block's).
- **Generated images.** `Image.ofList entries code` is the image of a literal list of entries:
  `entry` looks a name up in the list (`lookupBy`), and `fnAt` an address among the entries whose
  signature conforms to System V's (`FnSig.Conforms FnSig.abi`), so that an address resolves only
  to a function safe to enter with the ABI's registers. Its lookups are proved by position:
  `Image.ofList_entry` and `Image.ofList_fnAt` from an entry's index in the list, with the names'
  (or the conforming entries' addresses') distinctness decided once on the literal list
  (`Image.ofList.NamesNodup`, `Image.ofList.AddrsNodup`; `Image.ofList.namesNodup` and
  `Image.ofList.addrsNodup` decide them as numbers, with `decide +kernel`, in `n log n`);
  `Image.ofList_entry_eq_some` and `Image.ofList_fnAt_eq_some` say what a lookup that succeeds
  found. No proof compares strings in a `match` (doc section 8, "Symbols are strings"). The
  entries' signatures in a table of the keys of those that are not System V's (`FnSig.ofKeys`) are
  proved by position, `Image.ofList.sig_ofKeys`, the table checked once against the entries. A
  lookup deep in a long literal list may need `set_option maxRecDepth` for the elaborator to check
  `entries[i]? = some e` by `rfl`.
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

/-- A function registered in an image: the lifted function and its placement. -/
structure Entry (σ : Type) where
  fn : LiftedFn σ
  place : Placement

/-- The program a VM runs: the functions, by name; the function whose entry is at an address
(only functions that conform to System V's signature, which a pointer may name); and the code of
every function, which no store may write. -/
structure Image (σ : Type) where
  entry : Sym → Option (Entry σ)
  fnAt : BitVec 64 → Option Sym
  code : CodeMap

variable {σ : Type}

/-- An entry's function at its placement. -/
def Entry.func (e : Entry σ) : Func σ := e.fn.ir e.place

/-- An entry's entry address: its entry block's. -/
def Entry.addr (e : Entry σ) : BitVec 64 := e.place.blockAddr e.fn.code e.func.entry

/-- Function `f` of the image at its placement. -/
def Image.func (img : Image σ) (f : Sym) : Option (Func σ) :=
  (img.entry f).map fun e => e.fn.ir e.place

/-- The address of block `b` of function `f` of the image. -/
def Image.blockAddr (img : Image σ) (f : Sym) (b : Nat) : Option (BitVec 64) :=
  (img.entry f).map fun e => e.place.blockAddr e.fn.code b

/-- A registered function at its placement. -/
@[simp] theorem Image.func_of_entry {img : Image σ} {f : Sym} {e : Entry σ}
    (h : img.entry f = some e) : img.func f = some e.func := by
  simp [Image.func, h, Entry.func]

/-- A registered function's block address. -/
@[simp] theorem Image.blockAddr_of_entry {img : Image σ} {f : Sym} {e : Entry σ}
    (h : img.entry f = some e) (b : Nat) :
    img.blockAddr f b = some (e.place.blockAddr e.fn.code b) := by
  simp [Image.blockAddr, h]

/-- A function of the image is a registered one's at its placement. -/
theorem Image.func_eq_some {img : Image σ} {f : Sym} {F : Func σ} (h : img.func f = some F) :
    ∃ e, img.entry f = some e ∧ e.func = F := by
  simp only [Image.func, Option.map_eq_some_iff] at h
  exact h

/-! ## Generated images -/

/-- An entry may be named by an address: its signature conforms to System V's. -/
def Entry.pointable (e : Entry σ) : Bool := decide (e.fn.sig.Conforms FnSig.abi)

/-- The image of a literal list of entries and the code: a name is the first entry with it, and
an address the first entry that conforms to System V's signature (`Entry.pointable`) and whose
entry address it is. -/
def Image.ofList (entries : List (Entry σ)) (code : CodeMap) : Image σ where
  entry f := lookupBy (fun e => e.fn.name) entries f
  fnAt a := (lookupBy Entry.addr (entries.filter Entry.pointable) a).map fun e => e.fn.name
  code := code

/-- The entries' names are distinct (decided once on a literal list). -/
abbrev Image.ofList.NamesNodup (entries : List (Entry σ)) : Prop :=
  (entries.map fun e => e.fn.name).Nodup

/-- The entry addresses of the entries that conform to System V's signature are distinct (decided
once on a literal list). -/
abbrev Image.ofList.AddrsNodup (entries : List (Entry σ)) : Prop :=
  ((entries.filter Entry.pointable).map Entry.addr).Nodup

variable {entries : List (Entry σ)} {code : CodeMap}

/-- The names of a literal list of entries are distinct if their numbers are found distinct
(`natDistinct`, decided once with `decide +kernel`: a sort of numbers, not a comparison of every
pair of strings). -/
theorem Image.ofList.namesNodup
    (h : natDistinct (entries.map fun e => symKey e.fn.name) = true) :
    Image.ofList.NamesNodup entries :=
  Sym.nodup_of_keys h

/-- The entry addresses of a literal list's conforming entries are distinct if they are found
distinct as numbers (`natDistinct`, decided once with `decide +kernel`). -/
theorem Image.ofList.addrsNodup
    (h : natDistinct ((entries.filter Entry.pointable).map fun e => e.addr.toNat) = true) :
    Image.ofList.AddrsNodup entries := by
  have hn : ((entries.filter Entry.pointable).map fun e => e.addr.toNat).Pairwise (· ≠ ·) :=
    nodup_of_natDistinct h
  rw [List.pairwise_map] at hn
  exact List.pairwise_map.mpr (hn.imp fun hne e => hne (congrArg BitVec.toNat e))

/-- The entries' signatures from a table of the keys (`symKey`) and signatures of those that are
not System V's, in the entries' order (`h`, decided once on literals: each such entry's key and
signature compared with its own row, not every name with every other), the entries' keys distinct
(`hkeys`, decided as `namesNodup` is): every entry's name has its signature in the table's map
(`FnSig.ofKeys`; System V's for an entry not listed). -/
theorem Image.ofList.sig_ofKeys (hkeys : (entries.map fun e => symKey e.fn.name).Nodup)
    {table : List (Nat × FnSig)}
    (h : (entries.filter fun e => !decide (e.fn.sig = FnSig.abi)).map
      (fun e => (symKey e.fn.name, e.fn.sig)) = table) :
    ∀ e ∈ entries, FnSig.ofKeys table e.fn.name = e.fn.sig := by
  subst h
  intro e he
  have hmap : ∀ k, lookupBy Prod.fst ((entries.filter fun e => !decide (e.fn.sig = FnSig.abi)).map
      (fun e => (symKey e.fn.name, e.fn.sig))) k =
      (lookupBy (fun e : Entry σ => symKey e.fn.name)
        (entries.filter fun e => !decide (e.fn.sig = FnSig.abi)) k).map
        (fun e => (symKey e.fn.name, e.fn.sig)) := fun k => by
    simp only [lookupBy, List.find?_map]
    rfl
  simp only [FnSig.ofKeys, hmap]
  by_cases hs : e.fn.sig = FnSig.abi
  · rcases hf : lookupBy (fun e : Entry σ => symKey e.fn.name)
      (entries.filter fun e => !decide (e.fn.sig = FnSig.abi)) (symKey e.fn.name) with _ | e'
    · simp [hs]
    · obtain ⟨hm, hn⟩ := lookupBy_eq_some hf
      obtain ⟨hm, hp⟩ := List.mem_filter.mp hm
      obtain rfl := eq_of_key_eq hkeys hm he hn
      simp [hs] at hp
  · have hm : e ∈ entries.filter fun e => !decide (e.fn.sig = FnSig.abi) :=
      List.mem_filter.mpr ⟨he, by simpa using hs⟩
    have hnd : ((entries.filter fun e => !decide (e.fn.sig = FnSig.abi)).map
        fun e => symKey e.fn.name).Nodup :=
      hkeys.sublist ((List.filter_sublist).map _)
    simp [lookupBy_of_mem (key := fun e : Entry σ => symKey e.fn.name) hnd hm]

/-- The code of a generated image. -/
@[simp] theorem Image.ofList_code : (Image.ofList entries code).code = code := rfl

/-- A listed entry, by its index: the entry of its name. -/
theorem Image.ofList_entry (hnames : Image.ofList.NamesNodup entries) {i : Nat} {e : Entry σ}
    (h : entries[i]? = some e) : (Image.ofList entries code).entry e.fn.name = some e :=
  lookupBy_of_mem (key := fun e : Entry σ => e.fn.name) hnames (List.mem_of_getElem? h)

/-- A listed entry, by its index: its name's function. -/
theorem Image.ofList_func (hnames : Image.ofList.NamesNodup entries) {i : Nat} {e : Entry σ}
    (h : entries[i]? = some e) : (Image.ofList entries code).func e.fn.name = some e.func :=
  Image.func_of_entry (Image.ofList_entry hnames h)

/-- A listed entry, by its index: its name's block addresses. -/
theorem Image.ofList_blockAddr (hnames : Image.ofList.NamesNodup entries) {i : Nat} {e : Entry σ}
    (h : entries[i]? = some e) (b : Nat) :
    (Image.ofList entries code).blockAddr e.fn.name b = some (e.place.blockAddr e.fn.code b) :=
  Image.blockAddr_of_entry (Image.ofList_entry hnames h) b

/-- What a generated image's entry of a name is: a listed entry with the name. -/
theorem Image.ofList_entry_eq_some {f : Sym} {e : Entry σ}
    (h : (Image.ofList entries code).entry f = some e) : e ∈ entries ∧ e.fn.name = f :=
  lookupBy_eq_some h

/-- A listed entry that conforms to System V's signature, by its index: the function at its entry
address. -/
theorem Image.ofList_fnAt (haddrs : Image.ofList.AddrsNodup entries) {i : Nat} {e : Entry σ}
    (h : entries[i]? = some e) (hc : e.fn.sig.Conforms FnSig.abi) :
    (Image.ofList entries code).fnAt e.addr = some e.fn.name := by
  have hmem : e ∈ entries.filter Entry.pointable :=
    List.mem_filter.mpr ⟨List.mem_of_getElem? h, decide_eq_true hc⟩
  simp [Image.ofList, lookupBy_of_mem (key := Entry.addr) haddrs hmem]

/-- What a generated image's function at an address is: a listed entry that conforms to System V's
signature, whose entry address it is. -/
theorem Image.ofList_fnAt_eq_some {a : BitVec 64} {f : Sym}
    (h : (Image.ofList entries code).fnAt a = some f) :
    ∃ e ∈ entries, e.fn.name = f ∧ e.addr = a ∧ e.fn.sig.Conforms FnSig.abi := by
  simp only [Image.ofList, Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  obtain ⟨hmem, haddr⟩ := lookupBy_eq_some he
  obtain ⟨hmem, hp⟩ := List.mem_filter.mp hmem
  exact ⟨e, hmem, rfl, haddr, of_decide_eq_true hp⟩

/-- The function at an address of a generated image with distinct names is registered, its entry
address is the address, and it conforms to System V's signature. -/
theorem Image.ofList_fnAt_entry (hnames : Image.ofList.NamesNodup entries) {a : BitVec 64}
    {f : Sym} (h : (Image.ofList entries code).fnAt a = some f) :
    ∃ e, (Image.ofList entries code).entry f = some e ∧ e.addr = a ∧
      e.fn.sig.Conforms FnSig.abi := by
  obtain ⟨e, hmem, rfl, haddr, hc⟩ := Image.ofList_fnAt_eq_some h
  exact ⟨e, lookupBy_of_mem (key := fun e : Entry σ => e.fn.name) hnames hmem, haddr, hc⟩

end X86Proofs.VM
