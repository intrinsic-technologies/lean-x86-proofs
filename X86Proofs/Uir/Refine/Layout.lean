import X86Proofs.Uir.Refine.Lemma
import X86Proofs.Uir.Lang
import X86Proofs.Refine.Lemma.Atom

/-!
# Layouts of UIR programs: how values, references and the memory lie on the machine

A layout (`VM/Refine/Layout.lean`) of a `Uir.Program` under `Uir.dialect` gives, per label, the
UIR's arguments and memory as functions of the label's parameters (`args`, `store`), and the atoms
(`Refine/Atom.lean`) that say where the parameters are in the lifted registers and memory. UIR has
no registers, addresses or calling convention: they are all here.

## The convention `uir_refine` evaluates

**Parameters** (`Params l`, a flat structure) are the *contents*: words (`BitVec w`), and for an
array whose length is a value of the program a list (`List (BitVec w)`). Addresses are not
parameters: they are the activation's (`fr.rdi`), or of the context.

**The memory** (`store l p`) is a literal list of objects built from the parameters,
`Mem.ofList [o₀, o₁, …]` (or `⟨some o₀ :: … :: p.rest⟩`, with a tail the function does not touch):

| Object | Its value in `store` | Its atoms |
|---|---|---|
| a struct | `.tuple [.word 64 p.a, .word 32 p.b]` | `.mem a 64 p.a`, `.mem (a + 8) 32 p.b`, `.writable a 16` (or `.readable`) |
| an array of a literal length | `.words 64 [p.x0, …, p.x7]` | `.words a 64 #v[p.x0, …, p.x7]`, `.writable a 64`; or its words in registers (`.gpr r p.x0`) where the function keeps them there |
| an array of a run-time length | `.words w p.xs`, `.bytes p.bs` | `Atom.list a w p.xs` (`listAt`: with `.readable a (w / 8 * p.xs.length)`) and a fact for the length (`p.xs.length = fr.rsi.toNat`) |

An object need not be in machine memory at every label: SHA-512's state is in eight registers
around its loop, and the layout there says so (`.gpr 11 p.h0`, …) with no atom at its address.

**Arguments** (`args l p`):

| UIR value | In `args` | Its atoms |
|---|---|---|
| a 64-bit word | `.word 64 p.x` | `.gpr r p.x` |
| a narrower word | `.word 32 p.x` | `.low r 32 p.x` |
| a reference to object `k` | `.ref { obj := k }` (`writable := false` for `&T`) | `.gpr r a`, the object's atoms at `a` |
| a slice of object `k` | `.ref { obj := k, window := some (0, p.xs.length) }` | `.gpr r a` (the pointer), `.gpr r' n` with `.fact (p.xs.length = n.toNat)` (the length), `listAt a w p.xs` |
| a reference into an object | `.ref { obj := k, path := [j] }` | `.gpr r (a + off j)` |

A reference is literal: its object's number and its path are numerals, so `Mem.read` and
`Mem.write` on the literal memory are computed, not searched. What this costs is said at
`Uir/Refine/Tactic.lean` ("Calls").

**Facts** the evaluator needs are `.fact` atoms: every side condition of the UIR block (an index
in bounds, a slice inside its array) is proved from them (`omega`, `bv_omega`), never assumed.

**A region of a literal length where the function reads a buffer in parts.** `x86_refine` finds a
load apart from the block's stores, and its guard, through a region atom of the load's own base
and of a *literal* length (`Refine/Tactic.lean`, `regionOf?`); a buffer's `.readable a (w / 8 *
xs.length)` is neither where the function addresses the buffer from a pointer it advances. So a
label inside such a loop also states the part its block reads, at the pointer the function holds:
`.readable (a + (p.i <<< 7)) 128` (SHA-512's block `i`). It is proved from the buffer's region
where the label is entered, and without it every load is found apart from every store by
arithmetic, one pair at a time, which is slow.

## The definitions

`Atom.list a w xs`: the words `xs` at `a` (`Uir.ListAt`, a field: carried through the stores that
miss its bytes; at a target after stores into its elements, `xs.set k v`, read along them by
`ListAt.memStore_set`, the stored words' equations left where they do not close:
`UirRefine.listFieldCloser`). `listAt`: with the region readable. `sliceAt`: a slice's pointer and
length in two registers, with its words.
-/

namespace X86Proofs.Refine

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

/-- The words `xs`, of `w` bits each, at `a` (`Uir.ListAt`): an array of a run-time length. -/
abbrev Atom.list (a : BitVec 64) (w : Nat) (xs : List (BitVec w)) : Atom :=
  .field (Uir.listField a w xs)

end X86Proofs.Refine

namespace X86Proofs.Uir

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.Refine

/-- An array of a run-time length at `a`, readable: its words, the region, and the region's size as
a number (so that offsets into it do not wrap). -/
@[refine_layout] def listAt (a : BitVec 64) (w : Nat) (xs : List (BitVec w)) : List Atom :=
  [.list a w xs, .readable a (w / 8 * xs.length)]

/-- A slice argument: its pointer in register `ptr`, its length in register `len` (whose entry
value is `n`), its words at the pointer. -/
@[refine_layout] def sliceAt (ptr len : Fin Reg.count) (a n : BitVec 64) (w : Nat)
    (xs : List (BitVec w)) : List Atom :=
  .gpr ptr a :: .gpr len n :: .fact (xs.length = n.toNat) :: listAt a w xs

/-! A list the program updated (an element stored, `List.set`; arrays joined, `++`) has the length
the layout states facts and regions over: in the normal form, and where a layout is read. (A fill's,
`List.replicate`, is read only in a UIR run: `UirRefine.fillLengthCloser`.) -/
attribute [refine_layout, refine_norm] List.length_set List.length_append

end X86Proofs.Uir
