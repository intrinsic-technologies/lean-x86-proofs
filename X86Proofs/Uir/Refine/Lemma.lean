import X86Proofs.Uir.Lemma.Eval
import X86Proofs.Refine.Atom
import X86Proofs.Program.ReadWrite.LE
import X86Proofs.Program.ReadWrite.Bytes
import X86Proofs.Program.Compose

/-!
# UIR values and machine memory

What connects UIR's arrays and words of bytes to the lifted machine's loads.

* **Byte order.** `Un.ofBytes`'s word (`wordOfBytes`, a number of the bytes) is, by its bytes
  (`storedByte_wordOfBytes`): the little-endian word a load of the bytes reads (`leWord`), and
  big-endian, that word byte-swapped as `bswap` does (`X86Proofs.bswapSpec`):
  `wordOfBytes_be`, `Un.eval_ofBytes_window_be`. So `mov rax, [rsi + off]; bswap rax` and
  `ofBytes true 8 (slice block off 8)` have one value, `bswapSpec (leWord 64 bs off)`; and
  `Un.bswap` is `bswapSpec` (`Un.eval_bswap`).
* **Arrays in memory.** `ListAt m a w xs`: the words `xs` (a list, of any length) of `w` bits are
  at `a`. `listField a w xs` is the field of it (`Refine/Field.lean`), so a layout states it as an
  atom (`Uir/Refine/Layout.lean`) and `x86_refine` carries it through the block's stores.
  `ListAt.memStore_set`: a store of an element's width at element `k`'s address, the list with
  element `k` replaced (what a UIR store at a run-time index makes of the object, `xs.set k v`).
  `ListAt.load`: element `i`, by a `w`-bit load. `ListAt.load_bytes`: of bytes, a load of any
  width at any offset inside them is `leWord`.
-/

namespace X86Proofs.Uir

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Refine Prelude

/-! ### The word of some bytes -/

/-- The number of some bytes, as the library's `leNat` of a function of the index. -/
theorem ofLeBytes_eq_leNat (bs : List (BitVec 8)) :
    ofLeBytes bs = leNat bs.length (fun i => UInt8.ofBitVec (bs.getD i 0)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [ofLeBytes, ih, List.length_cons, leNat_succ]
    simp [List.getD]

theorem ofLeBytes_lt (bs : List (BitVec 8)) : ofLeBytes bs < 2 ^ (8 * bs.length) := by
  rw [ofLeBytes_eq_leNat]
  exact leNat_lt _ _

/-- Byte `i` of the word of `k` bytes is the byte. -/
theorem storedByte_ofLeBytes {k : Nat} {bs : List (BitVec 8)} (h : bs.length = k) {i : Nat}
    (hi : i < k) :
    storedByte (BitVec.ofNat (8 * k) (ofLeBytes bs)) i = UInt8.ofBitVec (bs.getD i 0) := by
  subst h
  apply UInt8.toNat_inj.mp
  rw [storedByte, UInt8.toNat_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ofLeBytes_lt bs),
    Nat.shiftRight_eq_div_pow, Nat.pow_mul, ofLeBytes_eq_leNat]
  exact leNat_byte _ _ hi

/-- **Big-endian is little-endian byte-swapped**: the word of `k` bytes, the most significant
first, is `bswap` of the word of the same bytes, the least significant first. -/
theorem wordOfBytes_be {k : Nat} {bs : List (BitVec 8)} (h : bs.length = k) :
    wordOfBytes true (8 * k) bs = bswapSpec (wordOfBytes false (8 * k) bs) := by
  apply storedByte_injective (by omega)
  intro i hi
  have hk : 8 * k / 8 = k := by omega
  rw [hk] at hi
  rw [storedByte_bswapSpec _ (by omega), hk]
  simp only [wordOfBytes, ite_true, Bool.false_eq_true, ite_false]
  rw [storedByte_ofLeBytes (by simpa using h) hi, storedByte_ofLeBytes h (by omega)]
  congr 1
  subst h
  simp only [List.getD, List.getElem?_reverse hi]

/-- The big-endian word of a window of bytes: the little-endian word, byte-swapped. -/
theorem Un.eval_ofBytes_window_be {k w : Nat} {bs : List (BitVec 8)} {off : Nat}
    (hw : 8 * k = w) (hb : off + k ≤ bs.length) :
    (Un.ofBytes true k).eval (.words 8 (window bs off k))
      = .ok (.word w (bswapSpec (leWord w bs off))) := by
  rw [Un.eval_ofBytes_words hw (window_length hb)]
  subst hw
  rw [wordOfBytes_be (window_length hb), leWord, show 8 * k / 8 = k by omega]

/-- `Un.bswap` is the machine's `bswap` (`bswapSpec`): byte `i` of the value is byte `w / 8 - 1 - i`
of the word. -/
theorem Un.eval_bswap {w : Nat} (a : BitVec w) (hw : w % 8 = 0) :
    Un.bswap.eval (.word w a) = .ok (.word w (bswapSpec a)) := by
  obtain ⟨k, rfl⟩ : ∃ k, w = 8 * k := ⟨w / 8, by omega⟩
  have hk : 8 * k / 8 = k := by omega
  simp only [Un.eval, hw, ite_true, hk]
  congr 2
  apply storedByte_injective hw
  intro i hi
  rw [hk] at hi
  rw [storedByte_bswapSpec _ (by omega), hk,
    storedByte_ofLeBytes (by simp [leBytes_eq_map]) hi]
  rw [List.getD, List.getElem?_reverse (by simp [leBytes_eq_map]; omega)]
  simp only [leBytes_eq_map, List.length_map, List.length_range, List.getElem?_map,
    List.getElem?_range (show k - 1 - i < k by omega), Option.map_some, Option.getD_some]
  apply UInt8.toNat_inj.mp
  simp [storedByte, Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  exact UInt8.toNat_ofNat'

/-! ### Arrays in memory -/

/-- The words `xs`, of `w` bits each, are in memory at `a`: word `i` at `a + w / 8 * i`. A list,
of any length: an array whose length is a value of the program. -/
def ListAt (m : Ram) (a : BitVec 64) (w : Nat) (xs : List (BitVec w)) : Prop :=
  ∀ i < xs.length, memLoad m (a + BitVec.ofNat 64 (w / 8 * i)) w = xs.getD i 0

/-- `ListAt`, as a field: it reads the `w / 8 * xs.length` bytes at `a`. -/
def listField (a : BitVec 64) (w : Nat) (xs : List (BitVec w)) : Field where
  holds m := ListAt m a w xs
  reads := [⟨a.toNat, w / 8 * xs.length⟩]
  stable m m' h hl i hi := by
    rw [← hl i hi]
    refine (h.memLoad_at (b := a) (k := w / 8 * xs.length) List.mem_cons_self (w / 8 * i)
      (n := w) ?_).symm
    calc w / 8 * i + w / 8 = w / 8 * (i + 1) := by rw [Nat.mul_succ]
      _ ≤ w / 8 * xs.length := Nat.mul_le_mul_left _ hi

theorem listField_holds {a : BitVec 64} {w : Nat} {xs : List (BitVec w)} {m : Ram} :
    (listField a w xs).holds m = ListAt m a w xs := rfl

/-- Element `i`, by a load of its width. -/
theorem ListAt.load {m : Ram} {a b : BitVec 64} {w : Nat} {xs : List (BitVec w)} {i : Nat}
    (h : ListAt m a w xs) (hi : i < xs.length) (hb : b = a + BitVec.ofNat 64 (w / 8 * i)) :
    memLoad m b w = xs.getD i 0 := by
  subst hb
  exact h i hi

private theorem elem_apart {a : BitVec 64} {c k i i' j' : Nat} (hc : 0 < c)
    (hk : c * k + c ≤ 2 ^ 64) (hi : c * i + c ≤ 2 ^ 64) (hik : i ≠ k) (hi' : i' < c) (hj' : j' < c) :
    a + BitVec.ofNat 64 (c * k) + BitVec.ofNat 64 i' ≠
      a + BitVec.ofNat 64 (c * i) + BitVec.ofNat 64 j' := by
  intro he
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_right_inj, ← BitVec.ofNat_add,
    ← BitVec.ofNat_add] at he
  have := congrArg BitVec.toNat he
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at this
  have h1 : (c * k + i') / c = k := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hc, Nat.div_eq_of_lt hi', Nat.zero_add]
  have h2 : (c * i + j') / c = i := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hc, Nat.div_eq_of_lt hj', Nat.zero_add]
  rw [this, h2] at h1
  exact hik h1

/-- **A store into a list of words**, at element `k`'s address and of its width: the words after
are the list with element `k` the stored word (`hv`: equal to `v`). The list's bytes are within
`2 ^ 64` (`hlen`), so that its elements are apart. -/
theorem ListAt.memStore_set {m : Ram} {a b : BitVec 64} {w : Nat} {xs : List (BitVec w)} {k : Nat}
    {v v' : BitVec w} (h : ListAt m a w xs) (hw : (w % 8 == 0 && decide (w ≤ 128)) = true)
    (hk : k < xs.length) (hb : b = a + BitVec.ofNat 64 (w / 8 * k))
    (hlen : w / 8 * xs.length ≤ 2 ^ 64) (hv : v' = v) :
    ListAt (memStore m b v') a w (xs.set k v) := by
  subst hv hb
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
  intro i hi
  rw [List.length_set] at hi
  by_cases hik : i = k
  · subst hik
    rw [memLoad_memStore_same _ _ _ hw.1 hw.2]
    simp [List.getD, hk]
  · rw [memLoad_memStore_of_rangeApart _ _ _ _ _ ?_]
    · rw [h i hi]
      simp [List.getD, List.getElem?_set_ne (Ne.symm hik)]
    · intro i' hi' j' hj'
      have hc : 0 < w / 8 := by omega
      have hk' : w / 8 * k + w / 8 ≤ 2 ^ 64 := by
        have := Nat.mul_le_mul_left (w / 8) (show k + 1 ≤ xs.length by omega)
        rw [Nat.mul_succ] at this; omega
      have hi'' : w / 8 * i + w / 8 ≤ 2 ^ 64 := by
        have := Nat.mul_le_mul_left (w / 8) (show i + 1 ≤ xs.length by omega)
        rw [Nat.mul_succ] at this; omega
      exact elem_apart hc hk' hi'' hik hi' hj'

/-- A byte of memory, from the 8-bit load there. -/
private theorem memByte_of_memLoad {m : Ram} {x : BitVec 64} {v : BitVec 8}
    (h : memLoad m x 8 = v) : memByte m x = UInt8.ofBitVec v := by
  have := storedByte_memLoad m x (n := 8) 0 (by decide)
  rw [h] at this
  rw [BitVec.add_zero] at this
  rw [← this]
  apply UInt8.toNat_inj.mp
  simp [storedByte]

/-- **A load from bytes**: the `8 * k` bits at byte `off` of the bytes `bs` at `a`, inside them,
are their little-endian word. -/
theorem ListAt.load_bytes {m : Ram} {a b : BitVec 64} {bs : List (BitVec 8)} {off k w : Nat}
    (h : ListAt m a 8 bs) (hw : 8 * k = w) (hin : off + k ≤ bs.length)
    (hb : b = a + BitVec.ofNat 64 off) : memLoad m b w = leWord w bs off := by
  subst hb hw
  rw [memLoad_eq_leNat, leWord, wordOfBytes, show 8 * k / 8 = k by omega]
  simp only [Bool.false_eq_true, ite_false]
  congr 1
  rw [ofLeBytes_eq_leNat, window_length hin]
  apply leNat_congr
  intro i hi
  have hlt : off + i < bs.length := by omega
  have := h (off + i) hlt
  rw [show 8 / 8 * (off + i) = off + i by omega, BitVec.ofNat_add, ← BitVec.add_assoc] at this
  rw [memByte_of_memLoad this]
  congr 1
  simp only [List.getD, window_getElem? _ hi]

end X86Proofs.Uir

/-! ### A load from a list, its address and its bound a step at a time

What the native list load (`list_load`) applies: every
argument explicit, every side condition a `Bool` equation the kernel evaluates. -/

namespace X86Proofs.Uir.ListLoad

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Refine Prelude

/-! Bytes: `t = a + BitVec.ofNat 64 I`, a term of the address's sum at a time. -/

theorem base (a : BitVec 64) : a = a + BitVec.ofNat 64 0 := by simp

theorem first_sym (a e : BitVec 64) : a + e = a + BitVec.ofNat 64 e.toNat := by simp

theorem first_sym_comm (a e : BitVec 64) : e + a = a + BitVec.ofNat 64 e.toNat := by
  rw [BitVec.add_comm]; simp

theorem first_lit (a c : BitVec 64) (n : Nat) (hc : (c.toNat == n) = true) :
    a + c = a + BitVec.ofNat 64 n := by
  have hn : c.toNat = n := by simpa using hc
  rw [← hn]
  simp

theorem step_sym (a t e : BitVec 64) (I : Nat) (h : t = a + BitVec.ofNat 64 I) :
    t + e = a + BitVec.ofNat 64 (I + e.toNat) := by
  rw [h, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]

theorem step_lit (a t c : BitVec 64) (I n : Nat) (h : t = a + BitVec.ofNat 64 I)
    (hc : (c.toNat == n) = true) : t + c = a + BitVec.ofNat 64 (I + n) := by
  have hn : c.toNat = n := by simpa using hc
  rw [h, ← hn, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]

/-- A load's bytes inside the list, from the bound of the block they are in. -/
theorem le_of_block (I c k B L : Nat) (h : I + B ≤ L) (hc : Nat.ble (c + k) B = true) :
    I + c + k ≤ L := by
  have := Nat.le_of_ble_eq_true hc
  omega

theorem le_of_block0 (I k B L : Nat) (h : I + B ≤ L) (hc : Nat.ble k B = true) : I + k ≤ L := by
  have := Nat.le_of_ble_eq_true hc
  omega

theorem load_bytes (m : Ram) (a b : BitVec 64) (bs : List (BitVec 8)) (off k w : Nat)
    (h : ListAt m a 8 bs) (hw : (8 * k == w) = true) (hin : off + k ≤ bs.length)
    (hb : b = a + BitVec.ofNat 64 off) : memLoad m b w = leWord w bs off :=
  ListAt.load_bytes h (by simpa using hw) hin hb

/-! Elements: `t = a + BitVec.ofNat 64 (w / 8 * I)`; a term of the sum is `w / 8` times an index. -/

theorem scaled_one (w : Nat) (x : BitVec 64) (h : (w / 8 == 1) = true) :
    x = BitVec.ofNat 64 (w / 8 * x.toNat) := by
  have : w / 8 = 1 := by simpa using h
  simp [this]

theorem scaled_mul_right (w : Nat) (x c : BitVec 64) (h : (c.toNat == w / 8) = true) :
    x * c = BitVec.ofNat 64 (w / 8 * x.toNat) := by
  have hc : c.toNat = w / 8 := by simpa using h
  rw [← hc, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    BitVec.setWidth_eq, BitVec.mul_comm]

theorem scaled_mul_left (w : Nat) (x c : BitVec 64) (h : (c.toNat == w / 8) = true) :
    c * x = BitVec.ofNat 64 (w / 8 * x.toNat) := by
  rw [BitVec.mul_comm]
  exact scaled_mul_right w x c h

theorem scaled_shl (w : Nat) (x : BitVec 64) (s : Nat) (h : (2 ^ s == w / 8 && decide (s < 64)) = true) :
    x <<< s = BitVec.ofNat 64 (w / 8 * x.toNat) := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rw [← h.1]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]

theorem scaled_lit (w : Nat) (c : BitVec 64) (n : Nat) (h : (c.toNat == w / 8 * n) = true) :
    c = BitVec.ofNat 64 (w / 8 * n) := by
  have hc : c.toNat = w / 8 * n := by simpa using h
  rw [← hc]
  simp

theorem base_scaled (w : Nat) (a : BitVec 64) : a = a + BitVec.ofNat 64 (w / 8 * 0) := by simp

/-- The address `e + a`, the list's base after the index (a table at a constant address). -/
theorem first_scaled_comm (w : Nat) (a e : BitVec 64) (i : Nat)
    (hs : e = BitVec.ofNat 64 (w / 8 * i)) : e + a = a + BitVec.ofNat 64 (w / 8 * i) := by
  rw [hs, BitVec.add_comm]

theorem first_scaled (w : Nat) (a e : BitVec 64) (i : Nat) (hs : e = BitVec.ofNat 64 (w / 8 * i)) :
    a + e = a + BitVec.ofNat 64 (w / 8 * i) := by rw [hs]

theorem step_scaled (w : Nat) (a t e : BitVec 64) (I i : Nat)
    (h : t = a + BitVec.ofNat 64 (w / 8 * I)) (hs : e = BitVec.ofNat 64 (w / 8 * i)) :
    t + e = a + BitVec.ofNat 64 (w / 8 * (I + i)) := by
  rw [h, hs, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

theorem load (m : Ram) (a b : BitVec 64) (w : Nat) (xs : List (BitVec w)) (i : Nat)
    (h : ListAt m a w xs) (hi : i < xs.length) (hb : b = a + BitVec.ofNat 64 (w / 8 * i)) :
    memLoad m b w = xs.getD i 0 :=
  ListAt.load h hi hb

end X86Proofs.Uir.ListLoad
