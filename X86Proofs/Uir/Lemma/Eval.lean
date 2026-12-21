import X86Proofs.Uir.Reason
import X86Proofs.Uir.Lemma.Mem

/-!
# UIR evaluation, a step at a time

The lemmas `uir_refine`'s evaluator (`Uir/Refine/Eval.lean`) builds a block's transfer from. Each
states one step of `Expr.eval`, of a primitive operation, of `Mem.read` and `Mem.write`, or of a
block, **forward**: from the values of the parts, the value of the whole, every side condition a
hypothesis. The evaluator computes the value and applies the lemma; nothing is found by
unification or by `simp`.

* **Expressions**: `Expr.eval_var`, `_lit` (a literal that holds no reference), `_un`, `_bin`,
  `_tern`, `_ite_true`, `_ite_false`, `_ite_both`, `_bind`, `_rep` with `iterate_step` (a loop of
  a literal count, a turn at a time), `_tab` with `tabulate_step`.
* **Operations on words**: one lemma per operation (`Bin.eval_add`, `Bin.eval_rotr`, …), so that
  the kernel checks an application, not an evaluation of `Bin.eval`'s match. A word's bytes
  (`Un.toBytes`) are the bytes `extract` reads (`bytesOfWord`, `Un.eval_toBytes`).
* **Views.** `window xs off len` is the `len` elements of the list `xs` from `off`. An array of
  words whose length is not a literal (a buffer, a slice of one) is `Val.words w xs` or
  `Val.words w (window xs off len)`, never a list of elements: `Tern.eval_slice_window`,
  `Bin.eval_get_window`, `Un.eval_ofBytes_window`, `Mem.read_words_window`. `wordOfBytes` and
  `leWord` name the word of some bytes (`Un.ofBytes`'s value).
* **Memory**, of a literal list of objects: `Mem.read_obj`, `Mem.read_words_window`,
  `Mem.read_words_elem`, `Mem.write_obj`, `Mem.write_obj_window` (through a slice),
  `Mem.write_words_elem` (an element of an array of words at a run-time index). A read or a
  write whose path and values are literal is an equation the kernel checks by evaluation
  (`Eq.refl`); these are the cases it cannot evaluate. An array of words of a run-time length
  read or written whole, or through a slice of all of it (a copy, a fill):
  `Mem.read_words_window_all`, `Mem.write_words_all`, `Mem.write_words_window_all`.
* **Blocks**: `blockExec_letOp`, `blockExec_terminate`, `condBr_eval`.
* **Specifications** (`Op.spec`): `Op.exec_spec'`; a specification's term a step at a time,
  `Res.bind_ok_eq` (a bind whose first part has a value), `Res.ite_pos`, `Res.ite_neg` (a check
  whose condition is decided or proved).
-/

namespace X86Proofs.Uir

open X86Proofs.CFG

/-! ### Views of lists -/

/-- The `len` elements of `xs` from `off`. -/
def window {α : Type} (xs : List α) (off len : Nat) : List α := (xs.drop off).take len

theorem window_length {α : Type} {xs : List α} {off len : Nat} (h : off + len ≤ xs.length) :
    (window xs off len).length = len := by
  simp [window]
  omega

/-- A window's length, whatever its bounds: what `omega` reads a side condition about it by. -/
theorem window_length_eq {α : Type} (xs : List α) (off len : Nat) :
    (window xs off len).length = min len (xs.length - off) := by
  simp [window]

/-- A window of a window. -/
theorem window_window {α : Type} (xs : List α) {a n b m c : Nat} (h : b + m ≤ n)
    (hc : a + b = c) : window (window xs a n) b m = window xs c m := by
  subst hc
  simp only [window, List.drop_take, List.take_take, List.drop_drop]
  congr 1
  omega

/-- The bound of a window inside a window that is inside its list. -/
theorem window_bound {a n b m c L : Nat} (hb : a + n ≤ L) (h : b + m ≤ n) (hc : a + b = c) :
    c + m ≤ L := by omega

theorem window_getElem? {α : Type} (xs : List α) {off len i : Nat} (h : i < len) :
    (window xs off len)[i]? = xs[off + i]? := by
  simp [window, h]

theorem map_window {α β : Type} (f : α → β) (xs : List α) (off len : Nat) :
    (window xs off len).map f = window (xs.map f) off len := by
  simp [window, List.map_take, List.map_drop]

/-- The word, of `w` bits, of the bytes `bs`, the most significant first if `bigEndian`:
`Un.ofBytes`'s value. -/
def wordOfBytes (bigEndian : Bool) (w : Nat) (bs : List (BitVec 8)) : BitVec w :=
  BitVec.ofNat w (ofLeBytes (if bigEndian then bs.reverse else bs))

/-- The little-endian word of the `w / 8` bytes of `bs` from `off`: what a `w`-bit load at byte
`off` of a buffer holding `bs` reads. -/
def leWord (w : Nat) (bs : List (BitVec 8)) (off : Nat) : BitVec w :=
  wordOfBytes false w (window bs off (w / 8))

theorem asBytes_map (bs : List (BitVec 8)) : asBytes (bs.map (Val.word 8)) = some bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [asBytes, ih]

/-! ### Expressions -/

theorem Expr.eval_var {env : List Val} {i : Nat} {v : Val} (h : env[i]? = some v) :
    (Expr.var i).eval env = .ok v := by
  simp [Expr.eval, h, Res.ofOption]

/-- A literal that holds no reference: its value (`v'`, `v` in normal form). For a value whose
lists are literal (every closed one), `hv` is `Eq.refl true`, the kernel evaluating `Val.refFree`;
for an array of words, `Val.refFree_words`. -/
theorem Expr.eval_lit {env : List Val} {v v' : Val} (h : v = v') (hv : v'.refFree = true) :
    (Expr.lit v).eval env = .ok v' := by
  subst h
  simp [Expr.eval, hv]

theorem Expr.eval_nil (env : List Val) (t : Ty) : (Expr.nil t).eval env = .ok (.array []) := rfl

theorem Expr.eval_un {env : List Val} {op : Un} {a : Expr} {x v : Val}
    (ha : a.eval env = .ok x) (h : op.eval x = .ok v) : (Expr.un op a).eval env = .ok v := by
  simp [Expr.eval, ha, h]

theorem Expr.eval_bin {env : List Val} {op : Bin} {a b : Expr} {x y v : Val}
    (ha : a.eval env = .ok x) (hb : b.eval env = .ok y) (h : op.eval x y = .ok v) :
    (Expr.bin op a b).eval env = .ok v := by
  simp [Expr.eval, ha, hb, h]

theorem Expr.eval_tern {env : List Val} {op : Tern} {a b c : Expr} {x y z v : Val}
    (ha : a.eval env = .ok x) (hb : b.eval env = .ok y) (hc : c.eval env = .ok z)
    (h : op.eval x y z = .ok v) : (Expr.tern op a b c).eval env = .ok v := by
  simp [Expr.eval, ha, hb, hc, h]

theorem Expr.eval_ite_true {env : List Val} {c t e : Expr} {cv v : Val}
    (hc : c.eval env = .ok cv) (hb : cv.cond = .ok true) (ht : t.eval env = .ok v) :
    (Expr.ite c t e).eval env = .ok v := by
  simp [Expr.eval, hc, hb, ht]

theorem Expr.eval_ite_false {env : List Val} {c t e : Expr} {cv v : Val}
    (hc : c.eval env = .ok cv) (hb : cv.cond = .ok false) (he : e.eval env = .ok v) :
    (Expr.ite c t e).eval env = .ok v := by
  simp [Expr.eval, hc, hb, he]

/-- A conditional whose two branches both have values: the value chosen. -/
theorem Expr.eval_ite_both {env : List Val} {c t e : Expr} {cv v v' : Val} {b : Bool}
    (hc : c.eval env = .ok cv) (hb : cv.cond = .ok b) (ht : t.eval env = .ok v)
    (he : e.eval env = .ok v') :
    (Expr.ite c t e).eval env = .ok (if b = true then v else v') := by
  cases b <;> simp [Expr.eval, hc, hb, ht, he]

/-- A choice between two words is the word of the choice. -/
theorem ite_word {w : Nat} (b : Bool) (x y : BitVec w) :
    (if b = true then Val.word w x else Val.word w y) = Val.word w (if b = true then x else y) := by
  cases b <;> rfl

theorem Expr.eval_bind {env : List Val} {v body : Expr} {x y : Val}
    (hv : v.eval env = .ok x) (hb : body.eval (x :: env) = .ok y) :
    (Expr.bind v body).eval env = .ok y := by
  simp [Expr.eval, hv, hb]

/-- A loop, from its count and its turns. -/
theorem Expr.eval_rep {env : List Val} {n init body : Expr} {nv a r : Val} {k : Nat}
    (hn : n.eval env = .ok nv) (hk : nv.count = .ok k) (hi : init.eval env = .ok a)
    (hit : iterate k (fun i acc => body.eval (.idx i :: acc :: env)) a = .ok r) :
    (Expr.rep n init body).eval env = .ok r := by
  simp [Expr.eval, hn, hk, hi, hit]

/-- One more turn of a loop. -/
theorem iterate_step {α : Type} {f : Nat → α → Res α} {k : Nat} {a b c : α}
    (h : iterate k f a = .ok b) (hs : f k b = .ok c) : iterate (k + 1) f a = .ok c := by
  rw [iterate_succ, h]
  exact hs

/-- An array of a function of the index, from its count and its elements. -/
theorem Expr.eval_tab {env : List Val} {n body : Expr} {nv : Val} {k : Nat} {xs : List Val}
    (hn : n.eval env = .ok nv) (hk : nv.count = .ok k)
    (ht : tabulate k (fun i => body.eval (.idx i :: env)) = .ok xs) :
    (Expr.tab n body).eval env = .ok (.array xs) := by
  simp [Expr.eval, hn, hk, ht]

theorem tabulate_zero {α : Type} (f : Nat → Res α) : tabulate 0 f = .ok [] := rfl

/-- One more element. -/
theorem tabulate_step {α : Type} {f : Nat → Res α} {k : Nat} {xs ys : List α} {x : α}
    (h : tabulate k f = .ok xs) (hx : f k = .ok x) (hy : xs ++ [x] = ys) :
    tabulate (k + 1) f = .ok ys := by
  subst hy
  simp [tabulate, h, hx]

/-- A value's word replaced by an equal one. -/
theorem ok_word_congr {w : Nat} {r : Res Val} {x y : BitVec w} (p : r = .ok (.word w x))
    (h : x = y) : r = .ok (.word w y) := h ▸ p

/-! ### Operations on words -/

section Words

variable {w : Nat} (a b : BitVec w)

theorem Bin.eval_add : (Bin.arith .add).eval (.word w a) (.word w b) = .ok (.word w (a + b)) :=
  Bin.eval_arith a b .add
theorem Bin.eval_sub : (Bin.arith .sub).eval (.word w a) (.word w b) = .ok (.word w (a - b)) :=
  Bin.eval_arith a b .sub
theorem Bin.eval_mul : (Bin.arith .mul).eval (.word w a) (.word w b) = .ok (.word w (a * b)) :=
  Bin.eval_arith a b .mul
theorem Bin.eval_and : (Bin.arith .and).eval (.word w a) (.word w b) = .ok (.word w (a &&& b)) :=
  Bin.eval_arith a b .and
theorem Bin.eval_or : (Bin.arith .or).eval (.word w a) (.word w b) = .ok (.word w (a ||| b)) :=
  Bin.eval_arith a b .or
theorem Bin.eval_xor : (Bin.arith .xor).eval (.word w a) (.word w b) = .ok (.word w (a ^^^ b)) :=
  Bin.eval_arith a b .xor

variable {w' : Nat} (k : BitVec w') {n : Nat}

theorem Bin.eval_shl (h : k.toNat = n) :
    (Bin.shift .shl).eval (.word w a) (.word w' k) = .ok (.word w (a <<< n)) := by subst h; rfl
theorem Bin.eval_lshr (h : k.toNat = n) :
    (Bin.shift .lshr).eval (.word w a) (.word w' k) = .ok (.word w (a >>> n)) := by subst h; rfl
theorem Bin.eval_ashr (h : k.toNat = n) :
    (Bin.shift .ashr).eval (.word w a) (.word w' k) = .ok (.word w (a.sshiftRight n)) := by
  subst h; rfl
theorem Bin.eval_rotl (h : k.toNat = n) :
    (Bin.shift .rotl).eval (.word w a) (.word w' k) = .ok (.word w (a.rotateLeft n)) := by
  subst h; rfl
theorem Bin.eval_rotr (h : k.toNat = n) :
    (Bin.shift .rotr).eval (.word w a) (.word w' k) = .ok (.word w (a.rotateRight n)) := by
  subst h; rfl

/-- A comparison: the 1-bit word of its truth. -/
theorem Bin.eval_cmp' (op : Cmp) {c : Bool} (h : op.eval a b = c) :
    (Bin.cmp op).eval (.word w a) (.word w b) = .ok (.word 1 (BitVec.ofBool c)) := by
  subst h
  exact Bin.eval_cmp a b op

theorem Bin.eval_udiv (h : b ≠ 0) :
    (Bin.div .udiv).eval (.word w a) (.word w b) = .ok (.word w (a / b)) := by
  have h' : ¬ b = 0#w := h
  simp [Div.eval, h']
theorem Bin.eval_urem (h : b ≠ 0) :
    (Bin.div .urem).eval (.word w a) (.word w b) = .ok (.word w (a % b)) := by
  have h' : ¬ b = 0#w := h
  simp [Div.eval, h']

theorem Val.cond_ofBool (c : Bool) : (Val.word 1 (BitVec.ofBool c)).cond = .ok c :=
  Val.cond_bool c

theorem Val.truth_ofBool (c : Bool) : (Val.word 1 (BitVec.ofBool c)).truth = c :=
  Val.truth_bool c

/-- A selection between two words. -/
theorem Tern.eval_select_word {wc : Nat} (c : BitVec wc) (x y : BitVec w) :
    Tern.select.eval (.word wc c) (.word w x) (.word w y)
      = .ok (.word w (if (c.toNat != 0) = true then x else y)) := by
  rw [Tern.eval_select]
  cases c.toNat != 0 <;> rfl

end Words

/-! ### A selection as a sum

`(x ∧ y) ⊕ (¬x ∧ z)` (SHA-2's `Ch`): its two parts have no bit in common, so a compiler adds
them, and the sum joins the round's other additions. The evaluator writes it as the sum
(`Uir/Refine/Eval.lean`), so that the UIR's value and the machine's are sums of the same
operands; where the compiler kept an exclusive or instead, the alignment of the target's atoms
reads the sum back (`Uir/Refine/Align.lean`, `bitwise`). -/

/-- `(x ∧ y) ⊕ (¬x ∧ z)`: its parts share no bit, so it is their sum. -/
theorem xor_and_not_eq_add {w : Nat} (x y z : BitVec w) :
    (x &&& y) ^^^ (~~~x &&& z) = (x &&& y) + (~~~x &&& z) := by
  have h : (x &&& y) &&& (~~~x &&& z) = 0#w := by
    ext i hi
    simp
    intro hx _ hx'
    simp [hx] at hx'
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ h]
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
  cases x[i] <;> cases y[i] <;> cases z[i] <;> rfl

/-! ### The bytes of a word -/

/-- The `k` bytes of `a`, least significant first: byte `i` is `(a >>> 8 i).setWidth 8`, the value
`extract (8 i) 8 a` has. What `Un.toBytes` evaluates to (`Un.eval_toBytes`). -/
protected def bytesOfWord {w : Nat} (a : BitVec w) (k : Nat) : List Val :=
  (List.range k).map fun i => .word 8 ((a >>> (8 * i)).setWidth 8)

theorem leBytes_eq_map (n k : Nat) :
    leBytes n k = (List.range k).map fun i => BitVec.ofNat 8 (n / 256 ^ i) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [leBytes, ih, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Nat.pow_zero, Nat.div_one]
    congr 1
    apply List.map_congr_left
    intro i _
    simp [Function.comp, Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]

theorem setWidth_shiftRight_eq {w : Nat} (a : BitVec w) (i : Nat) :
    (a >>> (8 * i)).setWidth 8 = BitVec.ofNat 8 (a.toNat / 256 ^ i) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

/-- A word's bytes, as an array of the bytes `extract` reads, the most significant first if
`be`; `vs` is that list written out (the evaluator's, checked by evaluation). -/
theorem Un.eval_toBytes {w k : Nat} (be : Bool) (a : BitVec w) {vs : List Val} (hw : w = 8 * k)
    (h : (if be then (Uir.bytesOfWord a k).reverse else Uir.bytesOfWord a k) = vs) :
    (Un.toBytes be).eval (.word w a) = .ok (.array vs) := by
  subst h hw
  have hk : 8 * k / 8 = k := by omega
  have hb : (leBytes a.toNat k).map (Val.word 8) = Uir.bytesOfWord a k := by
    simp [Uir.bytesOfWord, leBytes_eq_map, setWidth_shiftRight_eq]
  cases be <;> simp [Un.eval, hk, Val.words, List.map_reverse, hb]

/-! ### Operations on arrays and references -/

/-- An element of a literal array. -/
theorem Bin.eval_get_lit {w : Nat} {i : BitVec w} {vs : List Val} {x : Val}
    (h : vs[i.toNat]? = some x) : Bin.get.eval (.array vs) (.word w i) = .ok x :=
  Bin.eval_get i h

/-- An element of a table of words, at a literal index. -/
theorem Bin.eval_get_words_lit {w w' : Nat} {i : BitVec w} {xs : List (BitVec w')}
    {x : BitVec w'} (h : xs[i.toNat]? = some x) :
    Bin.get.eval (.words w' xs) (.word w i) = .ok (.word w' x) := by
  apply Bin.eval_get
  simp [h]

/-- An element of an array of words at any index in bounds. -/
theorem Bin.eval_get_words' {w w' : Nat} {i : BitVec w} {xs : List (BitVec w')} {k : Nat}
    (hk : i.toNat = k) (h : k < xs.length) :
    Bin.get.eval (.words w' xs) (.word w i) = .ok (.word w' (xs.getD k 0)) := by
  subst hk
  apply Bin.eval_get
  simp [List.getD, h]

/-- An element of a window. -/
theorem Bin.eval_get_window {w w' : Nat} {i : BitVec w} {xs : List (BitVec w')}
    {off len k : Nat} (hb : off + len ≤ xs.length) (hk : off + i.toNat = k)
    (h : i.toNat < len) :
    Bin.get.eval (.words w' (window xs off len)) (.word w i) = .ok (.word w' (xs.getD k 0)) := by
  subst hk
  apply Bin.eval_get
  have : off + i.toNat < xs.length := by omega
  simp [window_getElem? _ h, List.getD, this]

/-- An element replaced in a literal array. -/
theorem Tern.eval_set_lit {w : Nat} {i : BitVec w} {vs vs' : List Val} {x : Val}
    (h : decide (i.toNat < vs.length) = true) (hs : vs.set i.toNat x = vs') :
    Tern.set.eval (.array vs) (.word w i) x = .ok (.array vs') := by
  subst hs
  cases x <;> simp [Tern.eval, of_decide_eq_true h]

/-- An element replaced in an array of words, at any index in bounds. -/
theorem Tern.eval_set_words' {w w' : Nat} {i : BitVec w} {xs : List (BitVec w')} {k : Nat}
    {x : BitVec w'} (hk : i.toNat = k) (h : k < xs.length) :
    Tern.set.eval (.words w' xs) (.word w i) (.word w' x) = .ok (.words w' (xs.set k x)) := by
  subst hk
  simp [h]

/-- Two arrays of words of one width, joined. -/
theorem Bin.eval_append_words {w : Nat} (xs ys : List (BitVec w)) :
    Bin.append.eval (.words w xs) (.words w ys) = .ok (.words w (xs ++ ys)) := by
  simp [Val.words]

/-- A range of an array of words. -/
theorem Tern.eval_slice_words {w w1 w2 : Nat} {xs : List (BitVec w)} {off : BitVec w1}
    {len : BitVec w2} {o l : Nat} (ho : off.toNat = o) (hl : len.toNat = l)
    (h : o + l ≤ xs.length) :
    Tern.slice.eval (.words w xs) (.word w1 off) (.word w2 len)
      = .ok (.words w (window xs o l)) := by
  subst ho hl
  simp [Tern.eval, Val.words, h, window, List.map_take, List.map_drop]

/-- A range of a window. -/
theorem Tern.eval_slice_window {w w1 w2 : Nat} {xs : List (BitVec w)} {off : BitVec w1}
    {len : BitVec w2} {a n c l : Nat} (hb : a + n ≤ xs.length) (hl : len.toNat = l)
    (h : off.toNat + l ≤ n) (hc : a + off.toNat = c) :
    Tern.slice.eval (.words w (window xs a n)) (.word w1 off) (.word w2 len)
      = .ok (.words w (window xs c l)) := by
  rw [Tern.eval_slice_words rfl hl (by rw [window_length hb]; exact h), window_window _ h hc]

/-- A length of an array of words. -/
theorem Un.eval_len_words' {w : Nat} (xs : List (BitVec w)) :
    Un.len.eval (.words w xs) = .ok (.word 64 (BitVec.ofNat 64 xs.length)) :=
  Un.eval_len_words xs

/-- A window's length. -/
theorem Un.eval_len_window {w : Nat} {xs : List (BitVec w)} {off len : Nat}
    (hb : off + len ≤ xs.length) :
    Un.len.eval (.words w (window xs off len)) = .ok (.word 64 (BitVec.ofNat 64 len)) := by
  rw [Un.eval_len_words, window_length hb]

/-- The word of an array of bytes. -/
theorem Un.eval_ofBytes_words {be : Bool} {k w : Nat} {bs : List (BitVec 8)} (hw : 8 * k = w)
    (h : bs.length = k) :
    (Un.ofBytes be k).eval (.words 8 bs) = .ok (.word w (wordOfBytes be w bs)) := by
  subst hw
  simp [Un.eval, Val.words, asBytes_map, h, wordOfBytes]

/-- The little-endian word of a window of bytes. -/
theorem Un.eval_ofBytes_window {k w : Nat} {bs : List (BitVec 8)} {off : Nat} (hw : 8 * k = w)
    (hb : off + k ≤ bs.length) :
    (Un.ofBytes false k).eval (.words 8 (window bs off k)) = .ok (.word w (leWord w bs off)) := by
  rw [Un.eval_ofBytes_words hw (window_length hb)]
  subst hw
  simp [leWord]

/-- A slice's narrower slice. -/
theorem Tern.eval_refSlice_window {w1 w2 : Nat} {obj : Nat} {path : List Nat} {o l : Nat}
    {wr : Bool} {off : BitVec w1} {len : BitVec w2} {o' l' : Nat} (hl : len.toNat = l')
    (h : off.toNat + l' ≤ l) (ho : o + off.toNat = o') :
    Tern.refSlice.eval (.ref ⟨obj, path, some (o, l), wr⟩) (.word w1 off) (.word w2 len)
      = .ok (.ref ⟨obj, path, some (o', l'), wr⟩) := by
  subst hl ho
  simp [Tern.eval, h]

/-- A slice of what a reference to an array is to. -/
theorem Tern.eval_refSlice_whole {w1 w2 : Nat} {obj : Nat} {path : List Nat} {wr : Bool}
    {off : BitVec w1} {len : BitVec w2} {o' l' : Nat} (ho : off.toNat = o')
    (hl : len.toNat = l') :
    Tern.refSlice.eval (.ref ⟨obj, path, none, wr⟩) (.word w1 off) (.word w2 len)
      = .ok (.ref ⟨obj, path, some (o', l'), wr⟩) := by
  subst hl ho
  rfl

/-- An element's reference, from a slice's. -/
theorem Bin.eval_refIndex_window {w1 : Nat} {obj : Nat} {path path' : List Nat} {o l : Nat}
    {wr : Bool} {i : BitVec w1} {k : Nat} (h : i.toNat < l) (hk : o + i.toNat = k)
    (hp : path ++ [k] = path') :
    Bin.refIndex.eval (.ref ⟨obj, path, some (o, l), wr⟩) (.word w1 i)
      = .ok (.ref ⟨obj, path', none, wr⟩) := by
  subst hk hp
  simp [Bin.eval, h]

/-- An element's reference, from an array's. -/
theorem Bin.eval_refIndex_whole {w1 : Nat} {obj : Nat} {path path' : List Nat} {wr : Bool}
    {i : BitVec w1} {k : Nat} (hk : i.toNat = k) (hp : path ++ [k] = path') :
    Bin.refIndex.eval (.ref ⟨obj, path, none, wr⟩) (.word w1 i)
      = .ok (.ref ⟨obj, path', none, wr⟩) := by
  subst hk hp
  rfl

/-! ### Memory, of a literal list of objects -/

/-- A read of a whole place, from the object's value and the value at the path. -/
theorem Mem.read_obj {objs : List (Option Val)} {o : Nat} {path : List Nat} {wr : Bool}
    {root v : Val} (ho : objs[o]? = some (some root)) (hp : root.getPath path = .ok v) :
    Mem.read ⟨objs⟩ ⟨o, path, none, wr⟩ = .ok v := by
  simp [Mem.read, Mem.obj?, ho, hp, Mem.windowGet]

/-- A read of a slice of an object that is an array of words. -/
theorem Mem.read_words_window {objs : List (Option Val)} {o w : Nat} {xs : List (BitVec w)}
    {off len : Nat} {wr : Bool} (ho : objs[o]? = some (some (.words w xs)))
    (h : off + len ≤ xs.length) :
    Mem.read ⟨objs⟩ ⟨o, [], some (off, len), wr⟩ = .ok (.words w (window xs off len)) := by
  simp [Mem.read, Mem.obj?, ho, Mem.windowGet, Val.words, h, window, List.map_take, List.map_drop]

/-- A read of an element of an object that is an array of words. -/
theorem Mem.read_words_elem {objs : List (Option Val)} {o w : Nat} {xs : List (BitVec w)}
    {k : Nat} {wr : Bool} (ho : objs[o]? = some (some (.words w xs))) (h : k < xs.length) :
    Mem.read ⟨objs⟩ ⟨o, [k], none, wr⟩ = .ok (.word w (xs.getD k 0)) := by
  simp [Mem.read, Mem.obj?, ho, Mem.windowGet, Val.words, Val.getPath, h, List.getD]

/-- A store to a whole place: the object with the value at the path replaced. -/
theorem Mem.write_obj {objs objs' : List (Option Val)} {o : Nat} {path : List Nat}
    {root root' v : Val} (ho : objs[o]? = some (some root))
    (hp : root.modifyPath (Mem.windowSet v · none) path = .ok root')
    (hs : objs.set o (some root') = objs') :
    Mem.write ⟨objs⟩ ⟨o, path, none, true⟩ v = .ok ⟨objs'⟩ := by
  subst hs
  simp [Mem.write, Mem.obj?, ho, hp]

/-- A store to an element of an object that is an array of words, at any index in bounds. -/
theorem Mem.write_words_elem {objs objs' : List (Option Val)} {o w : Nat} {xs : List (BitVec w)}
    {k : Nat} {x : BitVec w} (ho : objs[o]? = some (some (.words w xs))) (h : k < xs.length)
    (hs : objs.set o (some (.words w (xs.set k x))) = objs') :
    Mem.write ⟨objs⟩ ⟨o, [k], none, true⟩ (.word w x) = .ok ⟨objs'⟩ := by
  subst hs
  simp [Mem.write, Mem.obj?, ho, Val.words, Val.modifyPath, h, Mem.windowSet, Val.sameShape,
    List.map_set]

/-- A store through a reference with a window (a slice): the object with the window's elements
at the path replaced (`hp`, by evaluation where the place and the value are literal). -/
theorem Mem.write_obj_window {objs objs' : List (Option Val)} {o : Nat} {path : List Nat}
    {win : Option (Nat × Nat)} {root root' v : Val} (ho : objs[o]? = some (some root))
    (hp : root.modifyPath (Mem.windowSet v · win) path = .ok root')
    (hs : objs.set o (some root') = objs') :
    Mem.write ⟨objs⟩ ⟨o, path, win, true⟩ v = .ok ⟨objs'⟩ := by
  subst hs
  simp [Mem.write, Mem.obj?, ho, hp]

/-- A read through a slice of all of an object that is an array of words: the whole array. -/
theorem Mem.read_words_window_all {objs : List (Option Val)} {o w : Nat} {xs : List (BitVec w)}
    {len : Nat} {wr : Bool} (ho : objs[o]? = some (some (.words w xs))) (h : len = xs.length) :
    Mem.read ⟨objs⟩ ⟨o, [], some (0, len), wr⟩ = .ok (.words w xs) := by
  subst h
  have ht : (xs.map (Val.word w)).take xs.length = xs.map (Val.word w) :=
    List.take_of_length_le (by simp)
  simp [Mem.read, Mem.obj?, ho, Mem.windowGet, Val.words, ht]

/-- A store of an array of words to the whole of an object that is an array of words of the same
length, whatever its length: the object is the stored array (a copy, a fill). -/
theorem Mem.write_words_all {objs objs' : List (Option Val)} {o w : Nat} {xs ys : List (BitVec w)}
    (ho : objs[o]? = some (some (.words w xs))) (h : ys.length = xs.length)
    (hs : objs.set o (some (.words w ys)) = objs') :
    Mem.write ⟨objs⟩ ⟨o, [], none, true⟩ (.words w ys) = .ok ⟨objs'⟩ := by
  subst hs
  have hsh : Val.sameShapes (xs.map (.word w)) (ys.map (.word w)) = true :=
    sameShapes_words _ _ h.symm
  simp [Mem.write, Mem.obj?, ho, Mem.windowSet, Val.words, Val.sameShape, hsh]

/-- `Mem.write_words_all` through a slice of all of the object. -/
theorem Mem.write_words_window_all {objs objs' : List (Option Val)} {o w : Nat}
    {xs ys : List (BitVec w)} {len : Nat} (ho : objs[o]? = some (some (.words w xs)))
    (hlen : len = xs.length) (h : ys.length = xs.length)
    (hs : objs.set o (some (.words w ys)) = objs') :
    Mem.write ⟨objs⟩ ⟨o, [], some (0, len), true⟩ (.words w ys) = .ok ⟨objs'⟩ := by
  subst hs hlen
  have hsh : Val.sameShapes (xs.map (.word w)) (ys.map (.word w)) = true :=
    sameShapes_words _ _ h.symm
  have ht : (xs.map (Val.word w)).take xs.length = xs.map (Val.word w) :=
    List.take_of_length_le (by simp)
  have hd : (xs.map (Val.word w)).drop xs.length = [] := List.drop_of_length_le (by simp)
  simp [Mem.write, Mem.obj?, ho, Mem.windowSet, Val.words, ht, hd, hsh]

/-! ### Specifications -/

/-- An operation that calls a function by its specification: what the specification does. -/
theorem Op.exec_spec' {k : Nat} {f : Spec k} {args : Values Val k} {m : Mem}
    {r : Res (Val × Mem)} (h : f.run args m = r) : (Op.spec f).exec args m = r := h

/-- A bind whose first part has a value `a`: the rest, from `a`. -/
theorem Res.bind_ok_eq {α β : Type} {x : Res α} {f : α → Res β} {a : α} {r : Res β}
    (hx : x = .ok a) (hf : f a = r) : x.bind f = r := by
  subst hx
  exact hf

/-- A check whose condition holds: its first branch. -/
theorem Res.ite_pos {α : Type} {c : Prop} [inst : Decidable c] {x y r : Res α} (hc : c) (h : x = r) :
    (if c then x else y) = r := by
  simp [hc, h]

/-- A check whose condition does not hold: its second branch. -/
theorem Res.ite_neg {α : Type} {c : Prop} [inst : Decidable c] {x y r : Res α} (hc : ¬c) (h : y = r) :
    (if c then x else y) = r := by
  simp [hc, h]

/-! ### Blocks -/

section Block

variable {Label : Type} {signature : Label → Nat} {results : Nat}

/-- An operation with a value: the block goes on with the value in scope and the memory after. -/
theorem blockExec_letOp {n arity : Nat} {op : Op arity} {operands : Vector (Fin n) arity}
    {next : Block Op Label signature results (n + 1)} {scope : Values Val n} {m m' : Mem}
    {args : Values Val arity} {v : Val} {scope' : Values Val (n + 1)}
    {t : Res (Transfer Val Mem Label signature results)}
    (hsel : scope.select operands = args) (h : op.exec args m = .ok (v, m'))
    (hpush : scope.push v = scope') (hnext : blockExec next scope' m' = t) :
    blockExec (.letOp op operands next) scope m = t := by
  subst hsel hpush hnext
  exact blockExec_step h

theorem blockExec_terminate {n : Nat} {terminator : Terminator Label signature results n}
    {scope : Values Val n} {m : Mem} {t : Transfer Val Mem Label signature results}
    (h : terminator.eval dialect scope m = t) :
    blockExec (.terminate terminator) scope m = .ok t := by
  subst h
  rfl

/-- A conditional jump, from the condition's truth and the two locations. -/
theorem condBr_eval {n : Nat} {condition : Fin n} {onTrue onFalse : Edge Label signature n}
    {scope : Values Val n} {m : Mem} {c : Bool} {x y : Location Val Mem Label signature}
    (hc : dialect.truth scope[condition] = c) (hx : onTrue.eval scope m = x)
    (hy : onFalse.eval scope m = y) :
    (Terminator.condBr (results := results) condition onTrue onFalse).eval dialect scope m
      = if c = true then .jump x else .jump y := by
  subst hc hx hy
  simp only [Terminator.eval]

theorem Op.exec_pure' {n : Nat} {e : Expr} {args : Values Val n} {env : List Val} {v : Val}
    (m : Mem) (henv : args.toList = env) (h : e.eval env = .ok v) :
    (Op.pure e).exec args m = .ok (v, m) := by
  subst henv
  exact Op.exec_pure m h

theorem Op.exec_load' {args : Values Val 1} {r : Ref} {m : Mem} {v : Val}
    (ha : args = #v[.ref r]) (h : m.read r = .ok v) : Op.load.exec args m = .ok (v, m) := by
  subst ha
  exact Op.exec_load h

theorem Op.exec_store' {args : Values Val 2} {r : Ref} {m m' : Mem} {v : Val}
    (ha : args = #v[.ref r, v]) (h : m.write r v = .ok m') :
    Op.store.exec args m = .ok (.unit, m') := by
  subst ha
  exact Op.exec_store h

end Block

end X86Proofs.Uir
