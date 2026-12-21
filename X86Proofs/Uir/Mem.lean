import X86Proofs.Uir.Value

/-!
# UIR memory

The memory (`Mem`) is a list of **objects**, each a value, numbered in order of allocation; a
freed object's number is never used again. There are no addresses and no bytes: an object is
reached only through a reference (`Ref`) to it or to a place inside it, and a program derives
references only from the ones it is given or allocates. Two references alias when their places
overlap, which is decided from their objects, paths and windows.

`Mem.read` and `Mem.write` read and replace the place of a reference: the whole value, or the
elements of a slice. A write keeps the place's shape (`Val.sameShape`), so an object never changes
size. A dangling or read-only reference written through is stuck.
-/

namespace X86Proofs.Uir

/-- The memory: each object's value, `none` for a freed object. -/
structure Mem where
  objs : List (Option Val) := []
  deriving Repr

namespace Mem

/-- The memory of the objects `vs`, numbered from 0. -/
def ofList (vs : List Val) : Mem := ⟨vs.map some⟩

/-- Object `o`'s value. -/
def obj? (m : Mem) (o : Nat) : Option Val := (m.objs[o]?).join

/-- The part `window` of `v`: all of it, or the elements of the array `v` in the window. -/
def windowGet : Val → Option (Nat × Nat) → Res Val
  | v, none => .ok v
  | .array vs, some (off, len) =>
      if off + len ≤ vs.length then .ok (.array ((vs.drop off).take len)) else .trap .bounds
  | _, some _ => .stuck

/-- `old` with its part `window` replaced by `new`, of the same shape. -/
def windowSet (new : Val) : Val → Option (Nat × Nat) → Res Val
  | old, none => if old.sameShape new then .ok new else .trap .shape
  | .array vs, some (off, len) =>
      if off + len ≤ vs.length then
        match new with
        | .array ws =>
            if Val.sameShapes ((vs.drop off).take len) ws then
              .ok (.array (vs.take off ++ ws ++ vs.drop (off + len)))
            else .trap .shape
        | _ => .trap .shape
      else .trap .bounds
  | _, some _ => .stuck

/-- The value of the place `r` refers to. -/
def read (m : Mem) (r : Ref) : Res Val :=
  match m.obj? r.obj with
  | some root => (root.getPath r.path).bind (windowGet · r.window)
  | none => .stuck

/-- The memory with the place `r` refers to holding `v`. -/
def write (m : Mem) (r : Ref) (v : Val) : Res Mem :=
  if r.writable then
    match m.obj? r.obj with
    | some root =>
        (root.modifyPath (windowSet v · r.window) r.path).bind fun root' =>
          .ok ⟨m.objs.set r.obj (some root')⟩
    | none => .stuck
  else .stuck

/-- A new object holding `v`: the reference to it, and the memory with it. -/
def alloc (m : Mem) (v : Val) : Ref × Mem :=
  (⟨m.objs.length, [], none, true⟩, ⟨m.objs ++ [some v]⟩)

/-- The memory without the object `r` refers to, a writable reference to the whole of it. -/
def free (m : Mem) (r : Ref) : Res Mem :=
  if r.writable && r.path.isEmpty && r.window.isNone && (m.obj? r.obj).isSome then
    .ok ⟨m.objs.set r.obj none⟩
  else .stuck

/-! ### Reads after writes -/

theorem obj?_set (m : Mem) (o o' : Nat) (v : Option Val) :
    (Mem.mk (m.objs.set o v)).obj? o' = if o = o' ∧ o < m.objs.length then v else m.obj? o' := by
  unfold obj?
  rw [List.getElem?_set]
  by_cases h : o = o'
  · subst h
    by_cases hl : o < m.objs.length <;> simp [hl]
  · simp [h]

/-- A write changes its reference's object only: another object reads as before. -/
theorem read_write_of_ne {m m' : Mem} {r r' : Ref} {v : Val} (h : m.write r v = .ok m')
    (hne : r.obj ≠ r'.obj) : m'.read r' = m.read r' := by
  unfold write at h
  split at h
  · split at h
    · obtain ⟨root', -, hm⟩ := Res.bind_eq_ok.mp h
      cases hm
      unfold read
      rw [obj?_set]
      simp [hne]
    · cases h
  · cases h

/-- A new object is read whole as the value it was given, and the others as before. -/
theorem read_alloc (m : Mem) (v : Val) : (m.alloc v).2.read (m.alloc v).1 = .ok v := by
  simp [alloc, read, obj?, windowGet]

theorem read_alloc_of_lt (m : Mem) (v : Val) {r : Ref} (h : r.obj < m.objs.length) :
    (m.alloc v).2.read r = m.read r := by
  simp [alloc, read, obj?, List.getElem?_append_left h]

end Mem

end X86Proofs.Uir
