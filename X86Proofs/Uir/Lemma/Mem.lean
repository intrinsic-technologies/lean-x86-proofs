import X86Proofs.Uir.Mem

/-!
# UIR memory: reads after writes

What a reference reads after a store through it (`write_read_same`), a field of a tuple a
reference reads (`read_field`, `write_field`), paths in two parts (`getPath_append`,
`modifyPath_append`), a store of bytes to a window (`windowSet_bytes`), and the shape of arrays of
words (`sameShapes_words`). Stated of any memory and references: what a proof about a UIR program
on a symbolic memory uses. The lemmas `uir_refine` evaluates
a literal memory with are in `Uir/Lemma/Eval.lean`.
-/

namespace X86Proofs.Uir

/-! #### Reading what was written -/

/-- Replacing the value at a path that has one: the value there is the new one. -/
theorem modifyPath_getPath {f : Val → Res Val} {old new : Val} :
    ∀ {path : List Nat} {v : Val}, v.getPath path = .ok old → f old = .ok new →
      ∃ v', Val.modifyPath f v path = .ok v' ∧ v'.getPath path = .ok new
  | [], v, hg, hf => by
      rw [Val.getPath_nil] at hg
      cases hg
      exact ⟨new, by rw [Val.modifyPath_nil, hf], Val.getPath_nil _⟩
  | i :: path, .tuple vs, hg, hf => by
      rw [Val.getPath] at hg
      split at hg
      · rename_i x hx
        obtain ⟨x', hm, hg'⟩ := modifyPath_getPath hg hf
        have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hx).1
        refine ⟨.tuple (vs.set i x'), by simp [Val.modifyPath, hx, hm], ?_⟩
        simp [Val.getPath, hi, hg']
      · cases hg
  | i :: path, .array vs, hg, hf => by
      rw [Val.getPath] at hg
      split at hg
      · rename_i x hx
        obtain ⟨x', hm, hg'⟩ := modifyPath_getPath hg hf
        have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hx).1
        refine ⟨.array (vs.set i x'), by simp [Val.modifyPath, hx, hm], ?_⟩
        simp [Val.getPath, hi, hg']
      · cases hg
  | _ :: _, .word _ _, hg, _ => by simp [Val.getPath] at hg
  | _ :: _, .ref _, hg, _ => by simp [Val.getPath] at hg

/-- A store of a value of the place's shape through a writable reference to a whole place that
reads: the place then reads as the value. -/
theorem write_read_same {m : Mem} {r : Ref} {old v : Val} (hw : r.writable = true)
    (hwin : r.window = none) (hr : m.read r = .ok old) (hs : old.sameShape v = true) :
    ∃ m', m.write r v = .ok m' ∧ m'.read r = .ok v := by
  unfold Mem.read at hr
  split at hr
  · rename_i root hroot
    rw [hwin] at hr
    obtain ⟨old', hg, hwg⟩ := Res.bind_eq_ok.mp hr
    cases hwg
    obtain ⟨root', hm, hg'⟩ := modifyPath_getPath (f := (Mem.windowSet v · none)) (new := v) hg
      (by simp [Mem.windowSet, hs])
    have hlt : r.obj < m.objs.length := by
      unfold Mem.obj? at hroot
      cases h : m.objs[r.obj]? with
      | none => simp [h] at hroot
      | some _ => exact (List.getElem?_eq_some_iff.mp h).1
    refine ⟨⟨m.objs.set r.obj (some root')⟩, by simp [Mem.write, hw, hroot, hwin, hm], ?_⟩
    simp [Mem.read, Mem.obj?_set, hlt, hg', hwin, Mem.windowGet]
  · cases hr

/-! #### A field of a tuple that a reference reads -/

theorem getPath_append : ∀ (p q : List Nat) (v : Val),
    v.getPath (p ++ q) = (v.getPath p).bind (·.getPath q)
  | [], q, v => by simp
  | i :: p, q, .tuple vs => by
      simp only [List.cons_append, Val.getPath]
      split <;> simp [getPath_append p q]
  | i :: p, q, .array vs => by
      simp only [List.cons_append, Val.getPath]
      split <;> simp [getPath_append p q]
  | _ :: _, _, .word _ _ => by simp [Val.getPath]
  | _ :: _, _, .ref _ => by simp [Val.getPath]

theorem modifyPath_append (f : Val → Res Val) : ∀ (p q : List Nat) (v : Val),
    Val.modifyPath f v (p ++ q) = Val.modifyPath (Val.modifyPath f · q) v p
  | [], q, v => by simp
  | i :: p, q, .tuple vs => by
      simp only [List.cons_append, Val.modifyPath]
      split <;> simp [modifyPath_append f p q]
  | i :: p, q, .array vs => by
      simp only [List.cons_append, Val.modifyPath]
      split <;> simp [modifyPath_append f p q]
  | _ :: _, _, .word _ _ => by simp [Val.modifyPath]
  | _ :: _, _, .ref _ => by simp [Val.modifyPath]

/-- What a reference to a whole place reads, as the object's value at its path. -/
theorem read_whole {m : Mem} {r : Ref} {v : Val} (hwin : r.window = none)
    (hr : m.read r = .ok v) :
    ∃ root, m.obj? r.obj = some root ∧ root.getPath r.path = .ok v ∧ r.obj < m.objs.length := by
  unfold Mem.read at hr
  split at hr
  · rename_i root hroot
    rw [hwin] at hr
    obtain ⟨v', hg, hwg⟩ := Res.bind_eq_ok.mp hr
    cases hwg
    refine ⟨root, hroot, hg, ?_⟩
    unfold Mem.obj? at hroot
    cases h : m.objs[r.obj]? with
    | none => simp [h] at hroot
    | some _ => exact (List.getElem?_eq_some_iff.mp h).1
  · cases hr

/-- A field of a tuple a reference reads: the field's reference reads the field. -/
theorem read_field {m : Mem} {r : Ref} {vs : List Val} {k : Nat} {x : Val}
    (hwin : r.window = none) (hr : m.read r = .ok (.tuple vs)) (hk : vs[k]? = some x) :
    m.read { r with path := r.path ++ [k] } = .ok x := by
  obtain ⟨root, hroot, hg, -⟩ := read_whole hwin hr
  simp [Mem.read, hroot, getPath_append, hg, Val.getPath, hk, hwin, Mem.windowGet]

/-- A store to a field, or to a window of it, of a tuple a reference reads: the reference then
reads the tuple with that field changed, and the other objects read as before. -/
theorem write_field {m : Mem} {r : Ref} {vs : List Val} {k : Nat} {x x' v : Val}
    {w : Option (Nat × Nat)} (hw : r.writable = true) (hwin : r.window = none)
    (hr : m.read r = .ok (.tuple vs)) (hk : vs[k]? = some x) (hset : Mem.windowSet v x w = .ok x') :
    ∃ m', m.write { r with path := r.path ++ [k], window := w } v = .ok m' ∧
      m'.read r = .ok (.tuple (vs.set k x')) ∧ ∀ r' : Ref, r'.obj ≠ r.obj → m'.read r' = m.read r' := by
  obtain ⟨root, hroot, hg, hlt⟩ := read_whole hwin hr
  obtain ⟨root', hm, hg'⟩ := modifyPath_getPath
    (f := (Val.modifyPath (Mem.windowSet v · w) · [k])) (new := .tuple (vs.set k x')) hg
    (by simp [Val.modifyPath, hk, hset])
  have hwrite : m.write { r with path := r.path ++ [k], window := w } v
      = .ok ⟨m.objs.set r.obj (some root')⟩ := by
    simp [Mem.write, hw, hroot, modifyPath_append, hm]
  refine ⟨_, hwrite, ?_, fun r' hne => Mem.read_write_of_ne hwrite (Ne.symm hne)⟩
  simp [Mem.read, Mem.obj?_set, hlt, hg', hwin, Mem.windowGet]

/-- Arrays of words of one width and one length have one shape. -/
theorem sameShapes_words {w : Nat} : ∀ (xs ys : List (BitVec w)), xs.length = ys.length →
    Val.sameShapes (xs.map (.word w)) (ys.map (.word w)) = true
  | [], [], _ => by simp [Val.sameShapes]
  | x :: xs, y :: ys, h => by
      simp [Val.sameShapes, Val.sameShape, sameShapes_words xs ys (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- A store of `data` to a window of an array of bytes: the bytes of the window replaced. -/
theorem windowSet_bytes {off : Nat} (buffer data : List (BitVec 8))
    (h : off + data.length ≤ buffer.length) :
    Mem.windowSet (.bytes data) (.bytes buffer) (some (off, data.length))
      = .ok (.bytes (buffer.take off ++ data ++ buffer.drop (off + data.length))) := by
  have hs : Val.sameShapes (((buffer.map (Val.word 8)).drop off).take data.length)
      (data.map (Val.word 8)) = true := by
    rw [← List.map_drop, ← List.map_take]
    exact sameShapes_words _ _ (by simp; omega)
  simp [Mem.windowSet, Val.words, h, hs]

end X86Proofs.Uir
