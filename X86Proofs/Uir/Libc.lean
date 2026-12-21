import X86Proofs.Uir.Reason
import X86Proofs.Uir.Lemma.Mem

/-!
# C's `memcpy` and `memset`, given by their specifications

Two functions a compiled program calls and does not contain the source of, as UIR
specifications (`Spec`, `Uir/Lang.lean`): a caller's program gives each a label whose block is the
operation `Op.spec`, and calls it as any function:

```lean
| .memcpy => .letOp (.spec Libc.memcpy) #v[%0, %1, %2] (.terminate (.ret #v[%3]))
```

* `memcpy dst src n`: the first `n` elements of `src`'s place copied to the first `n` of `dst`'s;
  its value `dst`.
* `memset dst c n`: the first `n` elements of `dst`'s place filled with the low byte of the 32-bit
  `c`; its value `dst`.

Each place is an array of at least `n` elements, of which the function reads or writes the first
`n` (`front`: the place itself where it has `n`, else the slice of them). Stuck, as the C function
is undefined there: a place of fewer than `n` elements (it would read or write past the object),
and a `memcpy` of `n ≠ 0` elements whose source and destination overlap (`overlap`; the machine's
contract asks for them apart). The store checks that `dst`'s elements have the shape of what is
stored (a trap otherwise, `Trap.shape`). So they are stated over places, not bytes: a caller passes
references to objects or to slices of them (`refSlice`), as its source does.

The machine's `memcpy` and `memset` contracts in atoms, which `uir_refine` uses at a call by these
specifications (`memcpy_atoms`, `memset_atoms`), are in `X86Proofs/UserProofs/UirCalls.lean`. No
theorem relates these specifications to those atoms once; they meet at each caller's call.

`memcpy_run` and `memset_run` state what they do on any memory, for a proof about a program that
calls them (with `exec_spec_block`, `Program.Exec.call`); `front_self`, `front_slice` and
`overlap_of_obj_ne` give their premises.
-/

namespace X86Proofs.Uir.Libc

open X86Proofs.CFG

/-- A place of bytes, by its type: a reference to an array of bytes or a slice of them, writable
if `wr`. -/
def bytesPlace (t : Ty) (wr : Bool) : Bool :=
  match t with
  | .ref (.array (.word 8)) w | .slice (.word 8) w => !wr || w
  | _ => false

/-- The index of the first element of `r`'s place, an array, in the array at its path: its
window's offset, 0 without one. -/
def offset (r : Ref) : Nat :=
  match r.window with
  | some (off, _) => off
  | none => 0

/-- The reference to the first `n` elements of `r`'s place: `r` itself where the place is an array
of `n` elements, the slice of the first `n` (as `refSlice r 0 n`) where it has more. Stuck where it
is not an array of at least `n` elements. -/
def front (m : Mem) (r : Ref) (n : Nat) : Res Ref :=
  (m.read r).bind fun
    | .array vs =>
        if vs.length = n then .ok r
        else if n < vs.length then .ok { r with window := some (offset r, n) }
        else .stuck
    | _ => .stuck

/-- Whether runs of `n ≠ 0` elements of one value, from `a` of the array at the path `p` and from
`b` of the one at `q`, share an element: at one path, the ranges meeting; else the shorter path's
run holding the element the longer goes through. -/
def runsMeet (n : Nat) : List Nat → Nat → List Nat → Nat → Bool
  | [], a, [], b => a < b + n && b < a + n
  | [], a, i :: _, _ => a ≤ i && i < a + n
  | i :: _, _, [], b => b ≤ i && i < b + n
  | i :: p, a, j :: q, b => i == j && runsMeet n p a q b

/-- Whether the first `n` elements of the places of `d` and `s`, arrays, share one: one object,
`n ≠ 0`, and their runs meeting (`runsMeet`). -/
def overlap (d s : Ref) (n : Nat) : Bool :=
  d.obj == s.obj && n != 0 && runsMeet n d.path (offset d) s.path (offset s)

/-- **`memcpy(dst, src, n)`**: the first `n` elements of the place `src` is to stored to the first
`n` of the place `dst` is to (of their shape: `n` bytes where `src`'s are); its value `dst`. Stuck
where the arguments are not two references and a 64-bit word, a place is not an array of at least
`n` elements (`front`), or the two runs of `n` overlap (`overlap`). -/
def memcpy : Spec 3 where
  name := "memcpy"
  run args m :=
    match args[0], args[1], args[2] with
    | .ref d, .ref s, .word 64 n =>
      (front m s n.toNat).bind fun s' => (front m d n.toNat).bind fun d' =>
        if overlap d s n.toNat then .stuck
        else (m.read s').bind fun v => (m.write d' v).bind fun m' => .ok (.ref d, m')
    | _, _, _ => .stuck
  check ts := if bytesPlace ts[0] true && bytesPlace ts[1] false && ts[2] == .u64 then some ts[0]
    else none

/-- **`memset(dst, c, n)`**: the first `n` elements of the place `dst` is to filled with `n` bytes
of the low byte of `c` (C's `int`, a 32-bit word); its value `dst`. Stuck where the arguments are
not a reference, a 32-bit and a 64-bit word, or `dst`'s place is not an array of at least `n`
elements (`front`). -/
def memset : Spec 3 where
  name := "memset"
  run args m :=
    match args[0], args[1], args[2] with
    | .ref d, .word 32 c, .word 64 n =>
      (front m d n.toNat).bind fun d' =>
        (m.write d' (.bytes (List.replicate n.toNat (c.setWidth 8)))).bind fun m' =>
          .ok (.ref d, m')
    | _, _, _ => .stuck
  check ts := if bytesPlace ts[0] true && ts[1] == .u32 && ts[2] == .u64 then some ts[0] else none

/-- A place of `n` elements: its first `n` are the place itself. -/
theorem front_self {m : Mem} {r : Ref} {vs : List Val} {n : Nat}
    (h : m.read r = .ok (.array vs)) (hn : vs.length = n) : front m r n = .ok r := by
  simp [front, h, hn]

/-- A place of more than `n` elements: its first `n` are the slice of them. -/
theorem front_slice {m : Mem} {r : Ref} {vs : List Val} {n : Nat}
    (h : m.read r = .ok (.array vs)) (hn : n < vs.length) :
    front m r n = .ok { r with window := some (offset r, n) } := by
  simp [front, h, hn, Nat.ne_of_gt hn]

/-- Places in two objects do not overlap. -/
theorem overlap_of_obj_ne {d s : Ref} (h : d.obj ≠ s.obj) (n : Nat) : overlap d s n = false := by
  simp [overlap, h]

/-- What `memcpy` does: where `src`'s and `dst`'s places are arrays of at least `n` elements, whose
first `n` are `s'` and `d'` (`front`) and do not overlap, and `s'` reads `v`, the memory with `d'`
holding `v`, as `Mem.write` makes it. -/
theorem memcpy_run {m m' : Mem} {d s d' s' : Ref} {n : BitVec 64} {v : Val}
    (hs : front m s n.toNat = .ok s') (hd : front m d n.toNat = .ok d')
    (hap : overlap d s n.toNat = false) (hr : m.read s' = .ok v) (hw : m.write d' v = .ok m') :
    memcpy.run #v[.ref d, .ref s, .word 64 n] m = .ok (.ref d, m') := by
  show (front m s n.toNat).bind _ = _
  rw [hs]
  show (front m d n.toNat).bind _ = _
  rw [hd]
  show (if overlap d s n.toNat = true then _ else _) = _
  rw [ite_eq_right (by simp [hap])]
  show (m.read s').bind _ = _
  rw [hr]
  show (m.write d' v).bind _ = _
  rw [hw]
  rfl

/-- What `memset` does: where `dst`'s place is an array of at least `n` elements, whose first `n`
are `d'` (`front`), the memory with `d'` holding `n` bytes `c.setWidth 8`, as `Mem.write` makes
it. -/
theorem memset_run {m m' : Mem} {d d' : Ref} {c : BitVec 32} {n : BitVec 64}
    (hd : front m d n.toNat = .ok d')
    (hw : m.write d' (.bytes (List.replicate n.toNat (c.setWidth 8))) = .ok m') :
    memset.run #v[.ref d, .word 32 c, .word 64 n] m = .ok (.ref d, m') := by
  show (front m d n.toNat).bind _ = _
  rw [hd]
  show (m.write d' _).bind _ = _
  rw [hw]
  rfl

end X86Proofs.Uir.Libc
