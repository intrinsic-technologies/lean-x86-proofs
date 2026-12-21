import X86Proofs.Lift.Lemma.Lockstep
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Call.Triple
import X86Proofs.VM.Func

/-!
# Code in an image's sections

The facts that put a function's code in the code map of an image's sections (the lifter's
`placed_<F>`, `code_b<k>`): bytes read from a section, at most a chunk of it, at the section's
address plus their offset (`codeRange_sub_section`, decided by the kernel), and bytes longer than a
chunk a piece at a time (`codeRange_sub_take_drop`).

A long function's filled code (`FuncCode.fill`) is compared a piece at a time with the piece's own
relocations (`codeRange_fill_sub_section`, `piecesMatch` decided by the kernel), so that the kernel
never fills the whole code. `fill` writes each relocation's field over all of the code in turn, and
the kernel keeps every copy: for a function of 57,308 bytes with 80 relocations, one filling would
take it about 9 minutes and 125 GB, and comparing `fill`'s pieces (`take` and `drop` of it) fills
it again for each piece. A piece at a time, its comparison takes 27 s and 9 GB.
-/

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.VM

/-- `len` bytes of the section `s` from byte `off` on, at most a chunk's size, `bytes`, placed at
`p`: code of a program whose sections `sections` hold `s` (the lifter decides `h` in the kernel,
at the cost of the bytes' length and of looking up the one or two chunks they span). -/
theorem codeRange_sub_section {sections : Prelude.ImageSections} {s : Prelude.ImageSection}
    (hs : s ∈ sections) (off len : Nat) {bytes : List UInt8} {p : BitVec 64}
    (h : chunkedRead s.bytes off len = bytes) (hc : len ≤ s.bytes.chunkSize)
    (hle : off + len ≤ s.bytes.size) (hp : s.address + BitVec.ofNat 64 off = p) :
    ∀ x ∈ codeRange p bytes, x ∈ sections.toCodeMap := by
  subst h hp
  rw [← chunked_toListFrom_eq_read _ hc hle, ← chunked_toList_slice _ _ _ hle]
  exact fun x hx => List.mem_flatMap.2 ⟨s, hs, codeRange_slice_subset _ _ off len x hx⟩

/-- Bytes at `p` are in a code map if their first `k` and the rest after them are: so that bytes
longer than a section's chunk (a long function's filled code) are compared with the section a piece
at a time, `l.take k` and `l.drop k` each computed by the kernel. -/
theorem codeRange_sub_take_drop {code : CodeMap} {p : BitVec 64} {l : List UInt8} (k : Nat)
    (hk : k ≤ l.length) (htake : ∀ x ∈ codeRange p (l.take k), x ∈ code)
    (hdrop : ∀ x ∈ codeRange (p + BitVec.ofNat 64 k) (l.drop k), x ∈ code) :
    ∀ x ∈ codeRange p l, x ∈ code := by
  intro x hx
  rw [← List.take_append_drop k l, codeRange_append, List.length_take, Nat.min_eq_left hk] at hx
  exact (List.mem_append.1 hx).elim (htake x) (hdrop x)

/-! ## A long function's code a piece at a time -/

/-- `bytes`, a piece of a function's code from its byte `shift` on, with the relocations `rs`
filled in at `π`, each field at its offset less `shift`. From byte 0, the code's own relocations
fill the whole code (`fill_eq_fillFrom`). -/
def fillFrom (π : Placement) (shift : Nat) (rs : List Reloc) (bytes : List UInt8) : List UInt8 :=
  rs.foldl (fun b rl => patchBytes b (rl.offset - shift) (π.field rl)) bytes

/-- A function's filled code is its bytes with its relocations filled in from byte 0. -/
theorem fill_eq_fillFrom (fc : FuncCode) (π : Placement) :
    fc.fill π = fillFrom π 0 fc.relocs fc.bytes := by
  simp only [FuncCode.fill, fillFrom, Nat.sub_zero]

/-- A relocation's field is as long as its kind says. -/
theorem length_field (π : Placement) (rl : Reloc) : (π.field rl).length = rl.kind.size := by
  simp [Placement.field]

/-- A field written within `a` leaves what follows `a` as it is. -/
theorem patchBytes_append_left {a b f : List UInt8} {off : Nat} (h : off + f.length ≤ a.length) :
    patchBytes (a ++ b) off f = patchBytes a off f ++ b := by
  simp only [patchBytes, List.take_append_of_le_length (by omega : off ≤ a.length),
    List.drop_append_of_le_length h, List.append_assoc]

/-- A field written after `a` leaves `a` as it is. -/
theorem patchBytes_append_right {a b f : List UInt8} {off : Nat} (h : a.length ≤ off) :
    patchBytes (a ++ b) off f = a ++ patchBytes b (off - a.length) f := by
  simp only [patchBytes, List.take_append, List.drop_append, List.take_of_length_le h,
    List.drop_of_length_le (by omega : a.length ≤ off + f.length), List.nil_append,
    List.append_assoc, show off + f.length - a.length = off - a.length + f.length by omega]

/-- A field written within the bytes keeps their length. -/
theorem length_patchBytes {a f : List UInt8} {off : Nat} (h : off + f.length ≤ a.length) :
    (patchBytes a off f).length = a.length := by
  simp only [patchBytes, List.length_append, List.length_take, List.length_drop]
  omega

/-- Relocations one after the other. -/
theorem fillFrom_append_relocs (π : Placement) (shift : Nat) (rs₁ rs₂ : List Reloc)
    (bytes : List UInt8) :
    fillFrom π shift (rs₁ ++ rs₂) bytes = fillFrom π shift rs₂ (fillFrom π shift rs₁ bytes) :=
  List.foldl_append

/-- Relocations whose fields are within `a` fill `a` and leave what follows it, and keep its
length. -/
theorem fillFrom_append_left (π : Placement) (shift : Nat) {rs : List Reloc} {a : List UInt8}
    (b : List UInt8) (h : ∀ rl ∈ rs, rl.offset - shift + rl.kind.size ≤ a.length) :
    fillFrom π shift rs (a ++ b) = fillFrom π shift rs a ++ b ∧
      (fillFrom π shift rs a).length = a.length := by
  induction rs generalizing a with
  | nil => simp [fillFrom]
  | cons rl rs ih =>
    have hf : rl.offset - shift + (π.field rl).length ≤ a.length := by
      rw [length_field]; exact h rl List.mem_cons_self
    have hl := length_patchBytes hf
    have := ih (a := patchBytes a (rl.offset - shift) (π.field rl))
      (fun r hr => hl ▸ h r (List.mem_cons_of_mem _ hr))
    simp only [fillFrom, List.foldl_cons] at this ⊢
    rw [patchBytes_append_left hf]
    exact ⟨this.1, this.2.trans hl⟩

/-- Relocations whose fields are after `a` leave `a` and fill what follows it, from `a`'s end. -/
theorem fillFrom_append_right (π : Placement) (shift : Nat) {rs : List Reloc} (a : List UInt8)
    {b : List UInt8} (h : ∀ rl ∈ rs, shift + a.length ≤ rl.offset) :
    fillFrom π shift rs (a ++ b) = a ++ fillFrom π (shift + a.length) rs b := by
  induction rs generalizing b with
  | nil => simp [fillFrom]
  | cons rl rs ih =>
    have h0 := h rl List.mem_cons_self
    have := ih (b := patchBytes b (rl.offset - (shift + a.length)) (π.field rl))
      (fun r hr => h r (List.mem_cons_of_mem _ hr))
    simp only [fillFrom, List.foldl_cons] at this ⊢
    rw [patchBytes_append_right (by omega : a.length ≤ rl.offset - shift),
      show rl.offset - shift - a.length = rl.offset - (shift + a.length) by omega]
    exact this

/-- Whether pieces `cs` of a function's code from its byte `shift` on are the bytes `d` holds from
byte `off + shift` on, with the relocations `rs` (in order of offset) filled in at `π`: each piece
at most a chunk of `d` and within it, its relocations those at the head of `rs` that start before
its end, each one's field within the piece, and no relocation left over. The kernel decides it a
piece at a time, with the piece's own relocations, never filling the whole code. -/
def piecesMatch (d : Prelude.Bytes.Chunked) (π : Placement) (off : Nat) :
    Nat → List Reloc → List (List UInt8) → Bool
  | _, rs, [] => rs.isEmpty
  | shift, rs, c :: cs =>
    decide (c.length ≤ d.chunkSize) && decide (off + shift + c.length ≤ d.size) &&
      (rs.takeWhile fun rl => decide (rl.offset < shift + c.length)).all (fun rl =>
        decide (shift ≤ rl.offset) && decide (rl.offset + rl.kind.size ≤ shift + c.length)) &&
      decide (chunkedRead d (off + shift) c.length =
        fillFrom π shift (rs.takeWhile fun rl => decide (rl.offset < shift + c.length)) c) &&
      piecesMatch d π off (shift + c.length)
        (rs.dropWhile fun rl => decide (rl.offset < shift + c.length)) cs

/-- One piece of `piecesMatch`: at most a chunk of `d` and within it, its relocations (those of `rs`
that start before its end) within it, and its bytes with them filled in `d`'s. -/
def pieceMatch (d : Prelude.Bytes.Chunked) (π : Placement) (off shift : Nat) (rs : List Reloc)
    (c : List UInt8) : Bool :=
  decide (c.length ≤ d.chunkSize) && decide (off + shift + c.length ≤ d.size) &&
    (rs.takeWhile fun rl => decide (rl.offset < shift + c.length)).all (fun rl =>
      decide (shift ≤ rl.offset) && decide (rl.offset + rl.kind.size ≤ shift + c.length)) &&
    decide (chunkedRead d (off + shift) c.length =
      fillFrom π shift (rs.takeWhile fun rl => decide (rl.offset < shift + c.length)) c)

/-- What `dropWhile` leaves is what `takeWhile` takes dropped. -/
theorem dropWhile_eq_drop {α : Type} (p : α → Bool) :
    ∀ r : List α, r.dropWhile p = r.drop (r.takeWhile p).length
  | [] => rfl
  | a :: r => by
    cases hp : p a
    · simp only [List.dropWhile, List.takeWhile, hp, List.length_nil, List.drop_zero]
    · simp only [List.dropWhile, List.takeWhile, hp, List.length_cons, List.drop_succ_cons]
      exact dropWhile_eq_drop p r

/-- `piecesMatch` a piece at a time, the relocations `l` from the `m`-th on: the piece matches, its
relocations are the next `n`, and the rest of the pieces match from the piece's end with the
relocations from the `m + n`-th on (the lifter's `placed_<F>_<k>`, one theorem a piece, each
deciding one piece, so that none's work grows with the function). -/
theorem piecesMatch_cons {d : Prelude.Bytes.Chunked} {π : Placement} {off shift shift' : Nat}
    {l : List Reloc} {m n m' : Nat} {c : List UInt8} {cs : List (List UInt8)}
    (h : pieceMatch d π off shift (l.drop m) c = true)
    (hn : ((l.drop m).takeWhile fun rl => decide (rl.offset < shift + c.length)).length = n)
    (hm : m + n = m') (hshift : shift + c.length = shift')
    (hrest : piecesMatch d π off shift' (l.drop m') cs = true) :
    piecesMatch d π off shift (l.drop m) (c :: cs) = true := by
  have hdrop : (l.drop m).dropWhile (fun rl => decide (rl.offset < shift + c.length)) =
      l.drop m' := by
    rw [dropWhile_eq_drop, hn, ← hm, List.drop_drop]
  show (pieceMatch d π off shift (l.drop m) c &&
    piecesMatch d π off (shift + c.length) _ cs) = true
  rw [h, hdrop, hshift, hrest]
  rfl

/-- `piecesMatchPrefix d π off l shift shift' m m' cs`: pieces `cs` match the section from byte
`off + shift` with relocations `l.drop m`, ending at `shift'` with relocations `l.drop m'`
(continuation-passing form for O(n) chunked balanced proofs on very large functions). -/
def piecesMatchPrefix (d : Prelude.Bytes.Chunked) (π : Placement) (off : Nat) (l : List Reloc)
    (shift shift' m m' : Nat) (cs : List (List UInt8)) : Prop :=
  ∀ tail, piecesMatch d π off shift' (l.drop m') tail = true →
    piecesMatch d π off shift (l.drop m) (cs ++ tail) = true

theorem piecesMatchPrefix_nil {d : Prelude.Bytes.Chunked} {π : Placement} {off : Nat}
    {l : List Reloc} {shift m : Nat} :
    piecesMatchPrefix d π off l shift shift m m [] :=
  fun _ h => h

theorem piecesMatchPrefix_single {d : Prelude.Bytes.Chunked} {π : Placement}
    {off shift shift' : Nat} {l : List Reloc} {m n m' : Nat} {c : List UInt8}
    (h : pieceMatch d π off shift (l.drop m) c = true)
    (hn : ((l.drop m).takeWhile fun rl => decide (rl.offset < shift + c.length)).length = n)
    (hm : m + n = m') (hshift : shift + c.length = shift') :
    piecesMatchPrefix d π off l shift shift' m m' [c] :=
  fun _ ht => piecesMatch_cons h hn hm hshift ht

theorem piecesMatchPrefix_cons {d : Prelude.Bytes.Chunked} {π : Placement}
    {off s0 s1 s2 : Nat} {l : List Reloc} {m0 m1 m2 : Nat} {c : List UInt8}
    {cs : List (List UInt8)}
    (h₁ : piecesMatchPrefix d π off l s0 s1 m0 m1 [c])
    (h₂ : piecesMatchPrefix d π off l s1 s2 m1 m2 cs) :
    piecesMatchPrefix d π off l s0 s2 m0 m2 (c :: cs) :=
  fun tail ht => h₁ (cs ++ tail) (h₂ tail ht)

theorem piecesMatchPrefix_append {d : Prelude.Bytes.Chunked} {π : Placement}
    {off s0 s1 s2 : Nat} {l : List Reloc} {m0 m1 m2 : Nat}
    {cs₁ cs₂ : List (List UInt8)}
    (h₁ : piecesMatchPrefix d π off l s0 s1 m0 m1 cs₁)
    (h₂ : piecesMatchPrefix d π off l s1 s2 m1 m2 cs₂) :
    piecesMatchPrefix d π off l s0 s2 m0 m2 (cs₁ ++ cs₂) :=
  fun tail ht => by rw [List.append_assoc]; exact h₁ (cs₂ ++ tail) (h₂ tail ht)

theorem piecesMatchPrefix_done {d : Prelude.Bytes.Chunked} {π : Placement}
    {off shift' : Nat} {l : List Reloc} {m' : Nat} {cs : List (List UInt8)}
    (h : piecesMatchPrefix d π off l 0 shift' 0 m' cs)
    (hend : (l.drop m').isEmpty = true) :
    piecesMatch d π off 0 l cs = true := by
  have ht := h [] hend
  rw [List.append_nil, List.drop_zero] at ht
  exact ht

/-- Pieces that match the section's bytes: their relocations are from `shift` on, and the pieces
with them filled in are code of the program, at the placement's base plus `shift`. -/
theorem piecesMatch_codeRange {sections : Prelude.ImageSections} {s : Prelude.ImageSection}
    (hs : s ∈ sections) {π : Placement} {off : Nat}
    (hp : s.address + BitVec.ofNat 64 off = π.base) :
    ∀ (cs : List (List UInt8)) (shift : Nat) (rs : List Reloc),
      piecesMatch s.bytes π off shift rs cs = true →
      (∀ rl ∈ rs, shift ≤ rl.offset) ∧
        ∀ x ∈ codeRange (π.base + BitVec.ofNat 64 shift) (fillFrom π shift rs cs.flatten),
          x ∈ sections.toCodeMap
  | [], shift, rs, h => by
    simp only [piecesMatch, List.isEmpty_iff] at h
    subst h
    simp [fillFrom, codeRange_nil]
  | c :: cs, shift, rs, h => by
    simp only [piecesMatch, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨hc, hle⟩, hloc⟩, heq⟩, hrest⟩ := h
    generalize hpre : (rs.takeWhile fun rl => decide (rl.offset < shift + c.length)) = pre
      at hloc heq
    generalize hpost : (rs.dropWhile fun rl => decide (rl.offset < shift + c.length)) = post
      at hrest
    have hrs : rs = pre ++ post := by rw [← hpre, ← hpost, List.takeWhile_append_dropWhile]
    subst hrs
    obtain ⟨hafter, hcode⟩ := piecesMatch_codeRange hs hp cs (shift + c.length) post hrest
    have hin : ∀ rl ∈ pre, rl.offset - shift + rl.kind.size ≤ c.length := fun rl hr => by
      have := hloc rl hr
      omega
    obtain ⟨hl1, hl2⟩ := fillFrom_append_left π shift cs.flatten hin
    have hsplit : fillFrom π shift (pre ++ post) (c :: cs).flatten =
        fillFrom π shift pre c ++ fillFrom π (shift + c.length) post cs.flatten := by
      rw [List.flatten_cons, fillFrom_append_relocs, hl1,
        fillFrom_append_right π shift _ (fun rl hr => hl2 ▸ hafter rl hr), hl2]
    refine ⟨fun rl hr => ?_, ?_⟩
    · rcases List.mem_append.1 hr with hr | hr
      · exact (hloc rl hr).1
      · have := hafter rl hr
        omega
    · rw [hsplit, codeRange_append, hl2]
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · refine codeRange_sub_section hs (off + shift) c.length heq hc hle ?_ x hx
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, hp]
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
        exact hcode x hx

/-- A long function's filled code is code of the program at its placement, compared with the
section's bytes a piece at a time (`piecesMatch`, decided by the kernel): the pieces are the
function's bytes in order (`hb`, `rfl` for the lifter's `[bytes0, bytes1, ⋯].flatten`), the code
`off` bytes into the section. -/
theorem codeRange_fill_sub_section {sections : Prelude.ImageSections} {s : Prelude.ImageSection}
    (hs : s ∈ sections) (off : Nat) {fc : FuncCode} {π : Placement}
    (cs : List (List UInt8)) (hb : fc.bytes = cs.flatten)
    (h : piecesMatch s.bytes π off 0 fc.relocs cs = true)
    (hp : s.address + BitVec.ofNat 64 off = π.base) :
    ∀ x ∈ codeRange π.base (fc.fill π), x ∈ sections.toCodeMap := by
  have := (piecesMatch_codeRange hs hp cs 0 fc.relocs h).2
  rw [fill_eq_fillFrom, hb]
  simpa using this

end X86Proofs.Lift
