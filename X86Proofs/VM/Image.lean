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
- **Images from a list of entries.** `Image.ofList entries code` is the image of a literal list of
  entries: `entry` looks a name up in the list (`lookupBy`), and `fnAt` an address among the entries
  whose signature conforms to System V's (`FnSig.Conforms FnSig.abi`), so that an address resolves
  only to a function safe to enter with the ABI's registers. Its lookups are proved by position:
  `Image.ofList_entry` and `Image.ofList_fnAt` from an entry's index in the list, with the names'
  (or the conforming entries' addresses') distinctness decided once on the literal list
  (`Image.ofList.NamesNodup`, `Image.ofList.AddrsNodup`; `Image.ofList.namesNodup` and
  `Image.ofList.addrsNodup` decide them as numbers, with `decide +kernel`, in `n log n`);
  `Image.ofList_entry_eq_some` and `Image.ofList_fnAt_eq_some` say what a lookup that succeeds
  found. No proof compares strings in a `match`. The entries' signatures in a table of the keys of
  those that are not System V's (`FnSig.ofKeys`) are proved by position, `Image.ofList.sig_ofKeys`,
  the table checked once against the entries. A lookup deep in a long literal list may need
  `set_option maxRecDepth` for the elaborator to check `entries[i]? = some e` by `rfl`.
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

/-! ## Images from a list of entries -/

/-- An entry may be named by an address: its signature conforms to System V's. -/
def Entry.pointable (e : Entry σ) : Bool := decide (e.fn.sig.Conforms FnSig.abi)

/-- The image of a literal list of entries, code, and optional symbol aliases `(alias, target)`
(resolved to `target`'s entry when `alias` is not itself an entry's name): a name is the first
entry with it (or its alias's target), and an address the first entry that conforms to System V's
signature (`Entry.pointable`) and whose entry address it is. -/
def Image.ofList (entries : List (Entry σ)) (code : CodeMap)
    (aliases : List (Sym × Sym) := []) : Image σ where
  entry f :=
    if aliases.isEmpty then lookupBy (fun e => e.fn.name) entries f
    else match lookupBy (fun e => e.fn.name) entries f with
      | some e => some e
      | none => (lookupBy Prod.fst aliases f).bind fun p => lookupBy (fun e => e.fn.name) entries p.2
  fnAt a := (lookupBy Entry.addr (entries.filter Entry.pointable) a).map fun e => e.fn.name
  code := code

/-- The entries' names are distinct (decided once on a literal list). -/
abbrev Image.ofList.NamesNodup (entries : List (Entry σ)) : Prop :=
  (entries.map fun e => e.fn.name).Nodup

/-- The entries' names and the alias names are all distinct (decided once on a literal list). -/
abbrev Image.ofList.AllNamesNodup (entries : List (Entry σ)) (aliases : List (Sym × Sym)) : Prop :=
  ((entries.map fun e => e.fn.name) ++ aliases.map Prod.fst).Nodup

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

/-- The entries' names and alias names are all distinct if their keys are found distinct. -/
theorem Image.ofList.allNamesNodup {aliases : List (Sym × Sym)}
    (h : natDistinct ((entries.map fun e => symKey e.fn.name) ++ aliases.map fun p => symKey p.1) =
      true) :
    Image.ofList.AllNamesNodup entries aliases := by
  have hk : (((entries.map fun e => e.fn.name) ++ aliases.map Prod.fst).map symKey).Nodup := by
    rw [List.map_append, List.map_map, List.map_map]
    exact nodup_of_natDistinct h
  exact (List.pairwise_map.mp hk).imp fun hne heq => hne (congrArg symKey heq)

theorem Image.ofList.AllNamesNodup.names {aliases : List (Sym × Sym)}
    (h : Image.ofList.AllNamesNodup entries aliases) : Image.ofList.NamesNodup entries :=
  (List.nodup_append.mp h).1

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

/-- The code of an image given as a list of entries. -/
@[simp] theorem Image.ofList_code {aliases : List (Sym × Sym)} :
    (Image.ofList entries code aliases).code = code := rfl

/-- A listed entry, from membership: the entry of its name (with or without aliases). -/
theorem Image.ofList_entry_of_mem {aliases : List (Sym × Sym)}
    (hnames : Image.ofList.NamesNodup entries) {e : Entry σ} (h : e ∈ entries) :
    (Image.ofList entries code aliases).entry e.fn.name = some e := by
  have hl := lookupBy_of_mem (key := fun e : Entry σ => e.fn.name) hnames h
  simp only [Image.ofList]
  split
  · exact hl
  · simp [hl]

/-- A listed entry, by its index: the entry of its name (with or without aliases). -/
theorem Image.ofList_entry {aliases : List (Sym × Sym)} (hnames : Image.ofList.NamesNodup entries)
    {i : Nat} {e : Entry σ} (h : entries[i]? = some e) :
    (Image.ofList entries code aliases).entry e.fn.name = some e :=
  Image.ofList_entry_of_mem hnames (List.mem_of_getElem? h)

/-- A listed symbol alias, from membership: the alias's entry is its target's. -/
theorem Image.ofList_entry_alias_of_mem {aliases : List (Sym × Sym)}
    (hall : Image.ofList.AllNamesNodup entries aliases)
    {a t : Sym} (hmem_a : (a, t) ∈ aliases)
    {e : Entry σ} (hmem_e : e ∈ entries) (ht : e.fn.name = t) :
    (Image.ofList entries code aliases).entry a = some e := by
  obtain ⟨hnames, halias, hdisj⟩ := List.nodup_append.mp hall
  have hne : aliases.isEmpty = false := by
    cases aliases with
    | nil => nomatch hmem_a
    | cons _ _ => rfl
  have hnot : lookupBy (fun e : Entry σ => e.fn.name) entries a = none := by
    cases hfind : lookupBy (fun e : Entry σ => e.fn.name) entries a with
    | none => rfl
    | some e' =>
      obtain ⟨hm', hn'⟩ := lookupBy_eq_some hfind
      exact absurd hn' (hdisj e'.fn.name (List.mem_map.mpr ⟨e', hm', rfl⟩)
        a (List.mem_map.mpr ⟨(a, t), hmem_a, rfl⟩))
  have hl_a : lookupBy Prod.fst aliases a = some (a, t) :=
    lookupBy_of_mem (key := Prod.fst) halias hmem_a
  have hl_t : lookupBy (fun e : Entry σ => e.fn.name) entries t = some e := by
    rw [← ht]
    exact lookupBy_of_mem (key := fun e : Entry σ => e.fn.name) hnames hmem_e
  simp only [Image.ofList, hne, Bool.false_eq_true, ↓reduceIte, hnot, hl_a, Option.bind_some, hl_t]

/-- A listed symbol alias, by its index and its target's index: the alias's entry is its target's. -/
theorem Image.ofList_entry_alias {aliases : List (Sym × Sym)}
    (hall : Image.ofList.AllNamesNodup entries aliases)
    {k : Nat} {a t : Sym} (ha : aliases[k]? = some (a, t))
    {i : Nat} {e : Entry σ} (he : entries[i]? = some e) (ht : e.fn.name = t) :
    (Image.ofList entries code aliases).entry a = some e :=
  Image.ofList_entry_alias_of_mem hall (List.mem_of_getElem? ha) (List.mem_of_getElem? he) ht

/-- A listed entry, by its index: its name's function. -/
theorem Image.ofList_func {aliases : List (Sym × Sym)} (hnames : Image.ofList.NamesNodup entries)
    {i : Nat} {e : Entry σ} (h : entries[i]? = some e) :
    (Image.ofList entries code aliases).func e.fn.name = some e.func :=
  Image.func_of_entry (Image.ofList_entry hnames h)

/-- A listed entry, by its index: its name's block addresses. -/
theorem Image.ofList_blockAddr {aliases : List (Sym × Sym)}
    (hnames : Image.ofList.NamesNodup entries) {i : Nat} {e : Entry σ} (h : entries[i]? = some e)
    (b : Nat) :
    (Image.ofList entries code aliases).blockAddr e.fn.name b =
      some (e.place.blockAddr e.fn.code b) :=
  Image.blockAddr_of_entry (Image.ofList_entry hnames h) b

/-- What the entry of a name is in an image from a list of entries (with no aliases): a listed entry
with the name. -/
theorem Image.ofList_entry_eq_some {f : Sym} {e : Entry σ}
    (h : (Image.ofList entries code).entry f = some e) : e ∈ entries ∧ e.fn.name = f :=
  lookupBy_eq_some h

/-- What the entry of a name is in an image from a list of entries (with aliases): a listed entry
whose name is `f` or that `f` aliases. -/
theorem Image.ofList_entry_eq_some_aliases {aliases : List (Sym × Sym)} {f : Sym} {e : Entry σ}
    (h : (Image.ofList entries code aliases).entry f = some e) :
    e ∈ entries ∧ (e.fn.name = f ∨ (f, e.fn.name) ∈ aliases) := by
  simp only [Image.ofList] at h
  split at h
  · obtain ⟨hm, hn⟩ := lookupBy_eq_some h
    exact ⟨hm, .inl hn⟩
  · cases h1 : lookupBy (fun e : Entry σ => e.fn.name) entries f with
    | some e' =>
      rw [h1] at h
      cases h
      obtain ⟨hm, hn⟩ := lookupBy_eq_some h1
      exact ⟨hm, .inl hn⟩
    | none =>
      rw [h1] at h
      cases h2 : lookupBy Prod.fst aliases f with
      | none => rw [h2] at h; cases h
      | some p =>
        rw [h2] at h
        simp only [Option.bind_some] at h
        obtain ⟨hm_a, hfst⟩ := lookupBy_eq_some h2
        obtain ⟨hm_e, hname⟩ := lookupBy_eq_some h
        refine ⟨hm_e, .inr ?_⟩
        rcases p with ⟨a, t⟩
        dsimp only at hfst hname
        rw [← hfst, hname]
        exact hm_a

/-- A listed entry that conforms to System V's signature, from membership: the function at its
entry address. -/
theorem Image.ofList_fnAt_of_mem {aliases : List (Sym × Sym)}
    (haddrs : Image.ofList.AddrsNodup entries)
    {e : Entry σ} (h : e ∈ entries) (hc : e.fn.sig.Conforms FnSig.abi) :
    (Image.ofList entries code aliases).fnAt e.addr = some e.fn.name := by
  have hmem : e ∈ entries.filter Entry.pointable :=
    List.mem_filter.mpr ⟨h, decide_eq_true hc⟩
  simp [Image.ofList, lookupBy_of_mem (key := Entry.addr) haddrs hmem]

/-- A listed entry that conforms to System V's signature, by its index: the function at its entry
address. -/
theorem Image.ofList_fnAt {aliases : List (Sym × Sym)} (haddrs : Image.ofList.AddrsNodup entries)
    {i : Nat} {e : Entry σ} (h : entries[i]? = some e) (hc : e.fn.sig.Conforms FnSig.abi) :
    (Image.ofList entries code aliases).fnAt e.addr = some e.fn.name :=
  Image.ofList_fnAt_of_mem haddrs (List.mem_of_getElem? h) hc

/-- What the function at an address is in an image from a list of entries: a listed entry that
conforms to System V's signature, whose entry address it is. -/
theorem Image.ofList_fnAt_eq_some {aliases : List (Sym × Sym)} {a : BitVec 64} {f : Sym}
    (h : (Image.ofList entries code aliases).fnAt a = some f) :
    ∃ e ∈ entries, e.fn.name = f ∧ e.addr = a ∧ e.fn.sig.Conforms FnSig.abi := by
  simp only [Image.ofList, Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  obtain ⟨hmem, haddr⟩ := lookupBy_eq_some he
  obtain ⟨hmem, hp⟩ := List.mem_filter.mp hmem
  exact ⟨e, hmem, rfl, haddr, of_decide_eq_true hp⟩

/-- The function at an address of an image from a list of entries with distinct names is
registered, its entry address is the address, and it conforms to System V's signature. -/
theorem Image.ofList_fnAt_entry {aliases : List (Sym × Sym)}
    (hnames : Image.ofList.NamesNodup entries) {a : BitVec 64} {f : Sym}
    (h : (Image.ofList entries code aliases).fnAt a = some f) :
    ∃ e, (Image.ofList entries code aliases).entry f = some e ∧ e.addr = a ∧
      e.fn.sig.Conforms FnSig.abi := by
  obtain ⟨e, hmem, rfl, haddr, hc⟩ := Image.ofList_fnAt_eq_some h
  have hl := lookupBy_of_mem (key := fun e : Entry σ => e.fn.name) hnames hmem
  refine ⟨e, ?_, haddr, hc⟩
  simp only [Image.ofList]
  split
  · exact hl
  · simp [hl]

end X86Proofs.VM
