import X86Proofs.Lift.Lockstep

/-!
# Lifted functions: blocks by target, code, placement and signature

A lifted function is one function of a binary, lifted on
its own: CFG blocks over the lifted IR's operations (`OpOn σ`, `Lift/IR.lean`) whose labels are
`Target`s, numbered within the function, and whose calls name their callees by symbol. Nothing in
it is an address: it is generic in its placement.

- **Targets.** `Target` is where a block's transfer goes: a block of the same function (`local`),
  a function by name (`fn`), the function at an address passed as the last argument (`dyn`), the
  kernel by `syscall` (`sys`) or by a trap (`trap`), or back to where a signal interrupted the
  thread (`sigreturn`). Every target takes the `Reg.count` registers but `dyn`, which takes the
  address after them (`Target.sig`). `Body σ` is a block of a lifted function.
- **Code.** `FuncCode` is the function's code as the linker found it: its bytes with each
  relocation's field zero, where its instructions and blocks start, its relocations (`Reloc`), and
  the functions it runs into at its end with no field to relocate (`links`).
- **Placement.** `Placement` is where the function is (`base`) and where every symbol it refers to
  is (`sym`). `π.pc code j` is instruction `j`'s address (its offset read from `code.offsets`, a
  balanced table, `NatTable`: `log n` steps for `decide` and `rfl`, where the list `code.instrs`
  takes `j`), `π.blockAddr code b` block `b`'s (its first instruction's, from `code.firsts`, a
  `NatTable` too), and
  `π.rel32 code r` relocation `r`'s 32-bit field (`S + A − P` for a PC-relative one, `P` the field's
  address). `code.fill π` is the code with every relocation's field filled in, little-endian, and
  `code.Placed π mem` says that it is in the code map `mem` at `π.base` and that each relocation's
  value fits its field and each function the code runs into without a field (`links`) is placed
  where it does (an instruction's bytes are then in the code map at its address:
  `FuncCode.Placed.instr_bytes`). `Placement.symOf` makes a placement's symbol map from a list,
  its lookups proved by position (`Placement.symOf_eq`); `Placement.symOfKeys` from a list of
  symbols' keys (`symKey`), a lookup comparing numbers rather than strings, its lookups for a list
  of things whose names and addresses are the table's first rows proved at once
  (`Placement.symOfKeys_of_take`).
- **Signatures.** `FnSig` is what a call passes (`args`) and a return fixes (`ret`), as masks over
  register positions (`Lift.Reg.index`). `FnSig.abi` is System V's, and `FnSig.Conforms s abi`
  says that a function with signature `s` may be entered with `abi`'s registers and returns
  every register `abi` fixes (decided with `maskLe`). `FnSig.ofKeys` is a signature map from a
  list of names' keys, System V's for a name not listed.
- **Functions.** `Func σ` is a placed function's blocks, instruction counts, liveness, signature
  and entry block; `LiftedFn σ` is a function as the generator writes it: its name, its code, its
  signature and its IR for every placement.

Lookups by name go through `lookupBy`, a `List.find?` on a key, whose result is proved by
membership once the keys are known to be distinct (`lookupBy_of_mem`), so that no proof compares
strings in a `match` (doc section 8, "Symbols are strings"). That the names of a literal list are
distinct is decided once, on numbers: `Sym.nodup_of_keys` from `natDistinct` of the names' keys
(`symKey`), which sorts the numbers rather than comparing every pair of strings.
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

/-- A symbol: the name of a function or a datum, as the binary's symbol table writes it. -/
abbrev Sym := String

/-- Where a block of a lifted function goes. -/
inductive Target where
  /-- Block `b` of the same function. -/
  | «local» (b : Nat)
  /-- The entry of function `f`. -/
  | fn (f : Sym)
  /-- The entry of the function at the address passed as the last argument. -/
  | dyn
  /-- The kernel, by `syscall`. -/
  | sys
  /-- The kernel, by a trap (`hlt`, `ud2`, `int3`). -/
  | trap
  /-- The kernel, by `rt_sigreturn`: back to where a signal interrupted the thread. -/
  | sigreturn
  deriving DecidableEq, Repr, Inhabited

/-- How many arguments a target takes: the registers, and for `dyn` the address after them. -/
@[reducible] def Target.sig : Target → Nat
  | .dyn => Reg.count + 1
  | _ => Reg.count

/-- A block of a lifted function with `n` values in scope: the lifted IR's operations on the
memory `σ`, labels `Target`, every return returning the registers. -/
abbrev Body (σ : Type) (n : Nat := Reg.count) :=
  CFG.Block (OpOn σ) Target Target.sig Reg.count n

/-! ## Tables by position -/

/-- A table of numbers by position, balanced (a Braun tree): entry `0` at the root, entry `2k + 1`
the left subtree's entry `k`, entry `2k + 2` the right subtree's. A lookup (`get`) takes about
`log₂ n` steps where a list's `getD` takes `n`, so that the address of an instruction deep in a
long function evaluates in a few steps (`decide`, `rfl`, the kernel), whatever the function's
length. `ofList` builds one from a list (`get_ofList`); `tools/lift` writes it as a literal. -/
inductive NatTable where
  | nil
  | node (v : Nat) (l r : NatTable)
  deriving Inhabited, Repr

namespace NatTable

/-- Entry `k` of the table, `0` past its end. -/
def get : NatTable → Nat → Nat
  | .nil, _ => 0
  | .node v _ _, 0 => v
  | .node _ l r, k + 1 => if k % 2 = 0 then l.get (k / 2) else r.get (k / 2)

/-- The table with `v` before its entries: the root `v`, the old root and right subtree on the
left, the old left subtree on the right. -/
def cons (v : Nat) : NatTable → NatTable
  | .nil => .node v .nil .nil
  | .node w l r => .node v (cons w r) l

/-- The table of a list of numbers, in order. -/
def ofList (l : List Nat) : NatTable := l.foldr cons .nil

/-- The first entry of `cons v t` is `v`. -/
@[simp] theorem get_cons_zero (v : Nat) (t : NatTable) : (cons v t).get 0 = v := by
  cases t <;> rfl

/-- The entries after the first of `cons v t` are `t`'s. -/
@[simp] theorem get_cons_succ (v : Nat) (t : NatTable) (k : Nat) :
    (cons v t).get (k + 1) = t.get k := by
  induction t generalizing v k with
  | nil => simp only [cons, get, ite_self]
  | node w l r _ ihr =>
    show (if k % 2 = 0 then (cons w r).get (k / 2) else l.get (k / 2)) = (node w l r).get k
    cases k with
    | zero => exact get_cons_zero w r
    | succ m =>
      simp only [get]
      rcases Nat.mod_two_eq_zero_or_one m with h | h
      · rw [ite_eq_right (show ¬(m + 1) % 2 = 0 by omega), ite_eq_left h,
          show (m + 1) / 2 = m / 2 by omega]
      · rw [ite_eq_left (show (m + 1) % 2 = 0 by omega), ite_eq_right (show ¬m % 2 = 0 by omega),
          show (m + 1) / 2 = m / 2 + 1 by omega, ihr]

/-- Entry `k` of a list's table is the list's element `k`. -/
theorem get_ofList (l : List Nat) (k : Nat) : (ofList l).get k = l.getD k 0 := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons v l ih =>
    cases k with
    | zero => exact get_cons_zero v _
    | succ k => exact (get_cons_succ v _ k).trans (ih k)

/-- Two lists' elements alternately, the first's first. -/
def interleave : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => x :: interleave ys xs
termination_by xs ys => xs.length + ys.length

/-- The table's entries in order (entry `2k + 1` its left subtree's `k`, `2k + 2` its right's): the
list it is the table of (`toList_ofList`). -/
def toList : NatTable → List Nat
  | .nil => []
  | .node v l r => v :: interleave l.toList r.toList

/-- The entries of `cons v t` are `v`, then `t`'s. -/
theorem toList_cons (v : Nat) (t : NatTable) : (cons v t).toList = v :: t.toList := by
  induction t generalizing v with
  | nil => simp [cons, toList, interleave]
  | node w l r _ ihr =>
    show v :: interleave (cons w r).toList l.toList = v :: w :: interleave l.toList r.toList
    rw [ihr, interleave]

/-- A list's table lists the list. -/
theorem toList_ofList (l : List Nat) : (ofList l).toList = l := by
  induction l with
  | nil => rfl
  | cons v l ih => exact (toList_cons v _).trans (congrArg _ ih)

end NatTable

/-! ## Code and relocations -/

/-- What a relocation's field holds (ELF's x86-64 relocation types). -/
inductive RelocKind where
  /-- `R_X86_64_PC32`: 32 bits of `S + A − P`, sign-extended. -/
  | pc32
  /-- `R_X86_64_PLT32`: as `pc32`, to a function (the linker resolved any PLT entry). -/
  | plt32
  /-- `R_X86_64_32`: 32 bits of `S + A`, zero-extended. -/
  | abs32
  /-- `R_X86_64_64`: 64 bits of `S + A`. -/
  | abs64
  /-- `R_X86_64_32S`: 32 bits of `S + A`, sign-extended (an immediate or a displacement the
  instruction sign-extends, as `mov $foo, %rax`: ld's relaxation of a GOT load in a static
  executable that is not position-independent). -/
  | abs32s
  deriving DecidableEq, Repr, Inhabited

/-- How many bytes a relocation's field has. -/
def RelocKind.size : RelocKind → Nat
  | .abs64 => 8
  | _ => 4

/-- The 64-bit value `v` of a relocation of this kind fits its field: it is the field's bytes
extended as the instruction reads them. -/
def RelocKind.fits : RelocKind → BitVec 64 → Bool
  | .pc32, v => decide ((v.setWidth 32).signExtend 64 = v)
  | .plt32, v => decide ((v.setWidth 32).signExtend 64 = v)
  | .abs32, v => v.toNat.blt (2 ^ 32)
  | .abs64, _ => true
  | .abs32s, v => decide ((v.setWidth 32).signExtend 64 = v)

/-- A reference out of a function's code: the field at byte `offset` of the code holds the
address of symbol `sym` plus `addend`, relative to the field's own address for a PC-relative
kind. -/
structure Reloc where
  offset : Nat
  kind : RelocKind
  sym : Sym
  addend : Int
  deriving DecidableEq, Repr, Inhabited

/-- A function's code, the same wherever it is linked. -/
structure FuncCode where
  /-- The code, each relocation's field zero. -/
  bytes : List UInt8
  /-- Instruction `j`: its offset from the function's base, and its length. -/
  instrs : List (Nat × Nat)
  /-- The code's relocations. -/
  relocs : List Reloc
  /-- Links with no field to relocate: `(off, S)` says that the code goes on into function `S` at
  offset `off` (a fall-through, or an 8-bit jump, at the end of the function into another), so
  the placement must put `S` there. -/
  links : List (Nat × Sym) := []
  /-- The instructions' offsets (`instrs`') as a balanced table, which `Placement.pc` reads in
  `log n` steps (`NatTable.get_ofList`: by default the table of `instrs`' offsets; `tools/lift`
  writes it as a literal, so that no lookup builds it). -/
  offsets : NatTable := .ofList (instrs.map Prod.fst)
  /-- Block `b`: the index of its first instruction, as a balanced table, which
  `Placement.blockAddr` reads in `log n` steps (`tools/lift` writes it as a literal; the registry
  records its list, `NatTable.toList`): a list's `getD` takes `b` steps for block `b`, so that a
  function's blocks would take a square of them, and the elaborator runs out of recursion depth
  past a few hundred. -/
  firsts : NatTable
  deriving Inhabited

/-- Where a function is, and where each symbol it refers to is. -/
structure Placement where
  base : BitVec 64
  sym : Sym → BitVec 64

namespace Placement

/-- The address of instruction `j` of code `fc` placed at `π`: the base plus the instruction's
offset, read from the balanced table `fc.offsets` (`log n` steps). -/
def pc (π : Placement) (fc : FuncCode) (j : Nat) : BitVec 64 :=
  π.base + BitVec.ofNat 64 (fc.offsets.get j)

/-- The address of block `b` of code `fc` placed at `π`: its first instruction's, read from the
balanced table `fc.firsts` (`log n` steps). -/
def blockAddr (π : Placement) (fc : FuncCode) (b : Nat) : BitVec 64 :=
  π.pc fc (fc.firsts.get b)

/-- The 64-bit value of relocation `rl` at placement `π`: `S + A − P` for a PC-relative kind,
`S + A` for an absolute one, where `S` is the symbol's address, `A` the addend and `P` the field's
address. -/
def relocValue (π : Placement) (rl : Reloc) : BitVec 64 :=
  match rl.kind with
  | .pc32 | .plt32 =>
    π.sym rl.sym + BitVec.ofInt 64 rl.addend - (π.base + BitVec.ofNat 64 rl.offset)
  | .abs32 | .abs64 | .abs32s => π.sym rl.sym + BitVec.ofInt 64 rl.addend

/-- Relocation `r` of code `fc` at placement `π`, as its 32-bit field: `S + A − P` for a
PC-relative relocation (a RIP-relative operand's displacement, a direct call's or jump's
immediate), so that the operand's address is the symbol's plus the addend whatever the base. -/
def rel32 (π : Placement) (fc : FuncCode) (r : Nat) : BitVec 32 :=
  (π.relocValue (fc.relocs.getD r default)).setWidth 32

/-- The relocation's field `rl` at `π`, its little-endian bytes. -/
def field (π : Placement) (rl : Reloc) : List UInt8 :=
  (List.range rl.kind.size).map fun i => UInt8.ofNat ((π.relocValue rl).toNat >>> (8 * i))

end Placement

/-- Dispatch edges use the actual placement of each local block. -/
def tableEdges (π : Placement) (fc : FuncCode) (blocks : List Nat)
    (args : Vector (Fin n) Reg.count) : List (Nat × Edge Target Target.sig n) :=
  blocks.map fun b => ((π.blockAddr fc b).toNat, ⟨.local b, args⟩)

/-- Targets of a checked indirect function transfer, keyed by their placed machine addresses. -/
def functionEdges (π : Placement) (names : List Sym) (args : Vector (Fin n) Reg.count) :
    List (Nat × Edge Target Target.sig n) :=
  names.map fun g => ((π.sym g).toNat, ⟨.fn g, args⟩)

/-- `bytes` with `field` written at `offset`. -/
def patchBytes (bytes : List UInt8) (offset : Nat) (field : List UInt8) : List UInt8 :=
  bytes.take offset ++ field ++ bytes.drop (offset + field.length)

/-- The code placed at `π`: its bytes with each relocation's field filled in. -/
def FuncCode.fill (fc : FuncCode) (π : Placement) : List UInt8 :=
  fc.relocs.foldl (fun bytes rl => patchBytes bytes rl.offset (π.field rl)) fc.bytes

/-- Code `fc` is placed at `π` in the code map `code`: its filled code is in `code` from `π.base`
on, each relocation's value fits its field, and each function the code goes on into without a
field (`links`) is where the code reaches it. -/
def FuncCode.Placed (fc : FuncCode) (π : Placement) (code : CodeMap) : Prop :=
  (∀ x ∈ codeRange π.base (fc.fill π), x ∈ code) ∧
    (∀ rl ∈ fc.relocs, rl.kind.fits (π.relocValue rl) = true) ∧
    ∀ l ∈ fc.links, π.sym l.2 = π.base + BitVec.ofNat 64 l.1

/-- Bytes of placed code: bytes the filled code has at offset `off` are in the code map at the
base plus `off`. -/
theorem FuncCode.Placed.bytes_at {fc : FuncCode} {π : Placement} {code : CodeMap}
    (h : fc.Placed π code) {off : Nat} {bytes : List UInt8}
    (hb : ((fc.fill π).drop off).take bytes.length = bytes) :
    ∀ x ∈ codeRange (π.base + BitVec.ofNat 64 off) bytes, x ∈ code :=
  fun x hx => h.1 x (codeRange_mem_of_drop off hb x hx)

/-- An instruction of placed code: the bytes the filled code has at instruction `j`'s offset are
in the code map at its address. -/
theorem FuncCode.Placed.instr_bytes {fc : FuncCode} {π : Placement} {code : CodeMap}
    (h : fc.Placed π code) {j : Nat} {bytes : List UInt8}
    (hb : ((fc.fill π).drop (fc.offsets.get j)).take bytes.length = bytes) :
    ∀ x ∈ codeRange (π.pc fc j) bytes, x ∈ code :=
  h.bytes_at hb

/-! ## Lookups by name -/

/-- The first element of `l` whose key is `k`. A table by name is looked up this way, and the
result proved by membership (`lookupBy_of_mem`) once the keys are known to be distinct. -/
def lookupBy {α κ : Type} [DecidableEq κ] (key : α → κ) (l : List α) (k : κ) : Option α :=
  l.find? fun x => decide (key x = k)

/-- In a list whose keys are distinct, the element of a key is the one listed with it. -/
theorem lookupBy_of_mem {α κ : Type} [DecidableEq κ] {key : α → κ} {l : List α}
    (hl : (l.map key).Nodup) {x : α} (hx : x ∈ l) : lookupBy key l (key x) = some x := by
  induction l with
  | nil => exact absurd hx List.not_mem_nil
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    simp only [lookupBy, List.find?_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · have hne : key a ≠ key x := fun h => hl.1 (h ▸ List.mem_map_of_mem hx)
      simp only [hne, decide_false]
      exact ih hl.2 hx

/-- What a lookup finds is listed, with the key looked up. -/
theorem lookupBy_eq_some {α κ : Type} [DecidableEq κ] {key : α → κ} {l : List α} {k : κ} {x : α}
    (h : lookupBy key l k = some x) : x ∈ l ∧ key x = k := by
  have hmem := List.mem_of_find?_eq_some h
  have hkey := List.find?_some h
  exact ⟨hmem, of_decide_eq_true hkey⟩

/-- A symbol map from a list of symbols and their addresses (`0` for a symbol not listed). -/
def Placement.symOf (table : List (Sym × BitVec 64)) (s : Sym) : BitVec 64 :=
  ((lookupBy Prod.fst table s).map Prod.snd).getD 0

/-- A listed symbol's address, in a table whose symbols are distinct (decided once on the literal
table, `Sym.nodup_of_keys`). -/
theorem Placement.symOf_eq {table : List (Sym × BitVec 64)} (hl : (table.map Prod.fst).Nodup)
    {s : Sym} {a : BitVec 64} (h : (s, a) ∈ table) : Placement.symOf table s = a := by
  simp [Placement.symOf, lookupBy_of_mem hl h]

/-- Two listed things with the same key are the same, when the keys are distinct. -/
theorem eq_of_key_eq {α κ : Type} [DecidableEq κ] {key : α → κ} {l : List α}
    (hl : (l.map key).Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (h : key x = key y) : x = y := by
  have h1 := lookupBy_of_mem hl hx
  rw [h, lookupBy_of_mem hl hy] at h1
  exact (Option.some.inj h1).symm

/-! ## Deciding that keys are distinct

`(l.map key).Nodup` decided on a literal list by `decide` compares every pair, and comparing two
strings in the kernel expands both literals to their UTF-8 bytes, so a few hundred names take tens
of seconds. Instead each symbol is turned into a number once (`symKey`, its bytes), and the numbers
are sorted by a merge sort with structural recursion (`natSort`, which the kernel reduces) and
checked ascending (`natDistinct`, `nodup_of_natDistinct`): `n log n` comparisons of numbers.
`Sym.nodup_of_keys` gives distinct names from distinct keys; a generated table proves it once with
`decide +kernel`. -/

/-- Merge two lists of numbers by `Nat.ble`, in at most `fuel` steps (then they are appended). -/
def natMerge : Nat → List Nat → List Nat → List Nat
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x.ble y then x :: natMerge fuel xs (y :: ys) else y :: natMerge fuel (x :: xs) ys

/-- A list of numbers split in two, alternately. -/
def natSplit : List Nat → List Nat × List Nat
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: l => match natSplit l with | (xs, ys) => (a :: xs, b :: ys)

/-- A merge sort of numbers, at most `fuel` levels deep (structural, so the kernel reduces it). -/
def natSort : Nat → List Nat → List Nat
  | 0, l => l
  | _ + 1, [] => []
  | _ + 1, [a] => [a]
  | fuel + 1, l =>
    match natSplit l with
    | (xs, ys) => natMerge l.length (natSort fuel xs) (natSort fuel ys)

/-- The numbers are strictly ascending. -/
def natAscending : List Nat → Bool
  | a :: b :: l => a.blt b && natAscending (b :: l)
  | _ => true

/-- The numbers are distinct: sorted, they are strictly ascending. -/
def natDistinct (l : List Nat) : Bool := natAscending (natSort l.length l)

/-- A merge is a permutation of the two lists. -/
theorem natMerge_perm : ∀ (fuel : Nat) (xs ys : List Nat), (natMerge fuel xs ys).Perm (xs ++ ys)
  | 0, xs, ys => .refl _
  | _ + 1, [], ys => .refl _
  | _ + 1, x :: xs, [] => by simp [natMerge]
  | fuel + 1, x :: xs, y :: ys => by
    simp only [natMerge]
    split
    · exact (natMerge_perm fuel xs (y :: ys)).cons x
    · exact ((natMerge_perm fuel (x :: xs) ys).cons y).trans List.perm_middle.symm

/-- A split is a permutation of the list. -/
theorem natSplit_perm : ∀ l : List Nat, ((natSplit l).1 ++ (natSplit l).2).Perm l
  | [] => .refl _
  | [a] => .refl _
  | a :: b :: l => by
    have ih := natSplit_perm l
    simp only [natSplit]
    revert ih
    cases natSplit l with
    | mk xs ys =>
      intro ih
      simp only [List.cons_append]
      exact (List.perm_middle.trans (ih.cons b)).cons a

/-- A sort is a permutation of the list. -/
theorem natSort_perm : ∀ (fuel : Nat) (l : List Nat), (natSort fuel l).Perm l
  | 0, l => .refl _
  | _ + 1, [] => .refl _
  | _ + 1, [a] => .refl _
  | fuel + 1, a :: b :: l => by
    have hsplit := natSplit_perm (a :: b :: l)
    simp only [natSort]
    revert hsplit
    cases natSplit (a :: b :: l) with
    | mk xs ys =>
      intro hsplit
      exact (natMerge_perm _ _ _).trans
        (((natSort_perm fuel xs).append (natSort_perm fuel ys)).trans hsplit)

/-- Strictly ascending numbers are pairwise increasing. -/
theorem pairwise_of_natAscending : ∀ {l : List Nat}, natAscending l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    simp only [natAscending, Bool.and_eq_true, Nat.blt_eq] at h
    have ih := pairwise_of_natAscending h.2
    refine List.Pairwise.cons (fun c hc => ?_) ih
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact Nat.lt_trans h.1 (List.rel_of_pairwise_cons ih hc)

/-- Numbers found distinct are distinct. -/
theorem nodup_of_natDistinct {l : List Nat} (h : natDistinct l = true) : l.Nodup :=
  (natSort_perm l.length l).nodup_iff.mp ((pairwise_of_natAscending h).imp Nat.ne_of_lt)

/-- A number for a symbol: its UTF-8 bytes, big-endian after a leading 1. Equal symbols have equal
numbers, so symbols with distinct numbers are distinct. -/
def symKey (s : Sym) : Nat := s.toByteArray.data.toList.foldl (fun n b => n * 256 + b.toNat) 1

/-- Names whose numbers are found distinct are distinct (`natDistinct`, decided once on a literal
list with `decide +kernel`). -/
theorem Sym.nodup_of_keys {α : Type} {l : List α} {name : α → Sym}
    (h : natDistinct (l.map fun x => symKey (name x)) = true) : (l.map name).Nodup := by
  have hn : (l.map fun x => symKey (name x)).Pairwise (· ≠ ·) := nodup_of_natDistinct h
  rw [List.pairwise_map] at hn
  exact List.pairwise_map.mpr (hn.imp fun hne e => hne (congrArg symKey e))

/-- A symbol map from a table of symbols' keys (`symKey`) and addresses (`0` for a symbol not
listed): a lookup computes the symbol's key once and compares numbers. Comparing strings, as
`symOf` does, expands both literals for every row, in the kernel and by `decide` alike: 100 lookups
in P256's table of 113 names take 7.4 s through `symOf` and 0.45 s through `symOfKeys`. -/
def Placement.symOfKeys (table : List (Nat × BitVec 64)) (s : Sym) : BitVec 64 :=
  ((lookupBy Prod.fst table (symKey s)).map Prod.snd).getD 0

/-- The names of the things `l`, linked to their addresses: in a table whose keys are distinct,
every `x ∈ l` has the address `addr x` if the table's first rows are `l`'s names' keys and
addresses, in order (`h`, decided once on literals: `l.length` rows, each compared with its own
thing's, not every name with every other). -/
theorem Placement.symOfKeys_of_take {α : Type} {table : List (Nat × BitVec 64)}
    (hl : (table.map Prod.fst).Nodup) {l : List α} {name : α → Sym} {addr : α → BitVec 64}
    (h : l.map (fun x => (symKey (name x), addr x)) = table.take l.length) :
    ∀ x ∈ l, Placement.symOfKeys table (name x) = addr x := by
  intro x hx
  have hm : (symKey (name x), addr x) ∈ table.take l.length := h ▸ List.mem_map.mpr ⟨x, hx, rfl⟩
  simp [Placement.symOfKeys, lookupBy_of_mem hl (List.mem_of_mem_take hm)]

/-! ## Signatures -/

/-- What a function's caller passes and its returns fix: the registers it may read at its entry
(`args`) and those its returns fix (`ret`), as masks over register positions (`Lift.Reg.index`). -/
structure FnSig where
  args : Nat
  ret : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The mask of register positions `ps`. -/
def maskOf (ps : List Nat) : Nat := ps.foldr (fun i m => m ||| 1 <<< i) 0

/-- System V's argument registers, by position: RAX (AL, the number of vector arguments of a
variadic call), RCX, RDX, RBX, RSP, RBP, RSI, RDI, R8, R9, R12–R15, DF, XMM0–7, MXCSR, the x87
tag and control words, and the bases of FS and GS. -/
def FnSig.abiArgs : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 22, 23, 24, 25, 26, 27, 28, 29, 30, 39, 50, 51, 53,
    54]

/-- The registers a System V return fixes, by position: the argument registers (`abiArgs`) with
RAX, RDX, RSP, the callee-saved registers (RBX, RBP, R12–R15), DF, MXCSR and the x87 tag and
control words (all of which are among them). -/
def FnSig.abiRet : List Nat := FnSig.abiArgs ++ [0, 2, 3, 4, 5, 12, 13, 14, 15, 22, 39, 50, 51]

/-- System V's signature: the argument registers, AL, RSP, the callee-saved registers, DF, MXCSR,
the x87 tag and control words, the bases of FS and GS and XMM0–7 passed (`abiArgs`); those same
registers with RAX, RDX, RSP, the callee-saved registers, DF, MXCSR and the x87 tag and control
words returned (`abiRet`, as a mask the same as `abiArgs`). No status flag is in it.

A signature's `ret` says which registers the relation to the machine tracks at a return, not that
a callee preserves them (a contract says what a return holds). So it includes the argument
registers: a caller that calls again after a call passes them (RCX, RSI, RDI, R8, R9, XMM0–7,
the bases of FS and GS) from its registers after the first call, and they are live at the first
call's continuation, which the liveness checks require to be among the callee's `ret`. -/
def FnSig.abi : FnSig := ⟨maskOf FnSig.abiArgs, maskOf FnSig.abiRet⟩

/-- `abi`'s masks as literals. -/
theorem FnSig.abi_eq : FnSig.abi = ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩ := by decide

/-- A function with signature `s` conforms to `abi`: it reads no register `abi` does not pass, and
it returns every register `abi` fixes. -/
def FnSig.Conforms (s abi : FnSig) : Prop :=
  maskLe s.args abi.args = true ∧ maskLe abi.ret s.ret = true

/-- Conformance is decided on the masks. -/
instance (s abi : FnSig) : Decidable (s.Conforms abi) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A signature map from a table of names' keys (`symKey`) and signatures: a listed name's
signature, System V's for any other; a lookup compares numbers, not strings (`Placement.symOfKeys`).
-/
def FnSig.ofKeys (table : List (Nat × FnSig)) (g : Sym) : FnSig :=
  ((lookupBy Prod.fst table (symKey g)).map Prod.snd).getD FnSig.abi

/-- Every signature conforms to itself. -/
theorem FnSig.Conforms.refl (s : FnSig) : s.Conforms s := by
  simp [FnSig.Conforms, maskLe, Nat.and_self]

/-! ## Functions -/

/-- A lifted function at a placement: its blocks, by number, each taking the registers; per block
the number of operations of each instruction (`counts`) and the registers live at its entry (a
mask, `live`); its signature; and its entry block. -/
structure Func (σ : Type) where
  blocks : Nat → Option (Body σ)
  counts : Nat → List Nat
  live : Nat → Nat
  sig : FnSig
  entry : Nat := 0

/-- A lifted function as the generator writes it: its name, its code, its signature, and its
blocks at every placement. -/
structure LiftedFn (σ : Type) where
  name : Sym
  code : FuncCode
  sig : FnSig
  ir : Placement → Func σ

end X86Proofs.VM
