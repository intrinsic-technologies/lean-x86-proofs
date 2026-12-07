/-!
# Separation facts by reflection: the checker

A memory model's separation facts are of three kinds: the `n` bytes at `a` can be read (`rd`), can
be written (`wr`), and are apart from the `k` bytes at `b` (`ap`). A `Model` names them, with the
few lemmas the checker needs; the bare machine's (`Refine/Sep/Ram.lean`: `Refine.Readable`,
`Refine.Writable`, `RangeApart`) and a LinuxUser process's (`LinuxUserProofs/Lift/Sep.lean`) are
two.

A range is `(address, literal length)` and an address an atom (an opaque 64-bit term, by its
index in an environment), a literal, or a sum or difference of an address and a literal (`Addr`).
`check M facts goal` decides a goal from facts by computing on offsets modulo `2 ^ 64`:

- **inside** a range of a fact (`within`): the same atom, the offset plus the length at most the
  fact's: a readable or writable part (`Model.rd_sub`, `Model.wr_sub`), an address below the
  model's limit;
- **apart**: an empty range; two parts of the ranges of an apart fact, either way round
  (`Model.ap_shift`); two offsets of one atom at least the other's length apart either way, modulo
  `2 ^ 64`, where the model has it (`diff`, the bare machine: bytes are addresses); two ranges
  inside one readable or writable range, apart as numbers, where the model's memory is injective
  (`inj`), or inside one range on which it is (`injOn`: a region a function owns);
- **equal** addresses: the same atom and offset.

`check_sound` turns `check M facts goal = true`, proved by `Eq.refl true` (the kernel evaluates
`check` on literals), into the goal, given the facts. `Refine/Sep/Reflect.lean` reads a goal and
the context's facts as these terms.
-/

namespace X86Proofs.Refine.Sep

/-- What the checker needs of a memory model's separation facts. -/
structure Model where
  Mem : Type
  Code : Type
  /-- The `n` bytes at `a` of `m` can be read. -/
  rd : Mem → BitVec 64 → Nat → Prop
  /-- The `n` bytes at `a` of `m` can be written by an instruction of `code`. -/
  wr : Code → Mem → BitVec 64 → Nat → Prop
  /-- The `n` bytes at `a` and the `k` at `b` are apart in `m`. -/
  ap : Mem → BitVec 64 → Nat → BitVec 64 → Nat → Prop
  /-- Ranges apart modulo `2 ^ 64` are apart in `m` (the bare machine's addresses are its bytes). -/
  diff : Mem → Prop
  /-- Ranges below `apLimit` apart as numbers are apart in `m`. -/
  inj : Mem → Prop
  /-- The `n` bytes at `o` lie below `limit`, and parts of them apart as numbers are apart in
  `m`. -/
  injOn : Mem → BitVec 64 → Nat → Prop
  /-- What readable and writable bytes lie below. -/
  limit : Nat
  /-- What ranges apart as numbers lie below. -/
  apLimit : Nat
  /-- Writable bytes are readable. -/
  wrReadable : Bool
  limit_lt : limit < 18446744073709551616
  limit_le : limit ≤ apLimit
  apLimit_le : apLimit ≤ 18446744073709551616
  rd_low {m a n} : rd m a n → a.toNat + n ≤ limit
  wr_low {c m a n} : wr c m a n → a.toNat + n ≤ limit
  wr_rd {c m a n} : wrReadable = true → wr c m a n → rd m a n
  rd_sub {m a n b k} : rd m a n → a.toNat ≤ b.toNat → b.toNat + k ≤ a.toNat + n → rd m b k
  wr_sub {c m a n b k} : wr c m a n → a.toNat ≤ b.toNat → b.toNat + k ≤ a.toNat + n → wr c m b k
  ap_shift {m a n b k d e n' k'} : ap m a n b k → d + n' ≤ n → e + k' ≤ k →
    ap m (a + BitVec.ofNat 64 d) n' (b + BitVec.ofNat 64 e) k'
  ap_symm {m a n b k} : ap m a n b k → ap m b k a n
  ap_zero {m a b k} : ap m a 0 b k
  ap_of_diff {m a n b k} : diff m → n ≤ (b - a).toNat → k ≤ (a - b).toNat → ap m a n b k
  ap_of_lt {m a n b k} : inj m → a.toNat + n ≤ apLimit → b.toNat + k ≤ apLimit →
    a.toNat + n ≤ b.toNat ∨ b.toNat + k ≤ a.toNat → ap m a n b k
  injOn_low {m o len} : injOn m o len → o.toNat + len ≤ limit
  ap_of_injOn {m o len a n b k} : injOn m o len → o.toNat ≤ a.toNat → a.toNat + n ≤ o.toNat + len →
    o.toNat ≤ b.toNat → b.toNat + k ≤ o.toNat + len →
    a.toNat + n ≤ b.toNat ∨ b.toNat + k ≤ a.toNat → ap m a n b k

/-! ## Terms and their meaning -/

/-- An address: an atom (by its index), a literal, or an address plus or minus a literal. -/
inductive Addr where
  | var (i : Nat)
  | add (a : Addr) (c : Nat)
  | sub (a : Addr) (c : Nat)
  | lit (c : Nat)
  deriving Inhabited, Repr

/-- The `n` bytes at an address. -/
structure Rng where
  a : Addr
  n : Nat
  deriving Inhabited, Repr

/-- A fact: readable, writable, apart, the model's `diff` and `inj` of the memory, and `injOn` of
a range. -/
inductive Fact where
  | rd (r : Rng)
  | wr (r : Rng)
  | ap (r s : Rng)
  | diff
  | inj
  | injOn (r : Rng)
  deriving Inhabited, Repr

/-- A goal: readable, writable, apart, below the model's limit, two addresses equal. -/
inductive Goal where
  | rd (r : Rng)
  | wr (r : Rng)
  | ap (r s : Rng)
  | bnd (r : Rng)
  | eq (a b : Addr)
  deriving Inhabited, Repr

def Addr.denote (env : List (BitVec 64)) : Addr → BitVec 64
  | .var i => env.getD i 0
  | .add a c => a.denote env + BitVec.ofNat 64 c
  | .sub a c => a.denote env - BitVec.ofNat 64 c
  | .lit c => BitVec.ofNat 64 c

variable (M : Model)

def Fact.denote (code : M.Code) (m : M.Mem) (env : List (BitVec 64)) : Fact → Prop
  | .rd r => M.rd m (r.a.denote env) r.n
  | .wr r => M.wr code m (r.a.denote env) r.n
  | .ap r s => M.ap m (r.a.denote env) r.n (s.a.denote env) s.n
  | .diff => M.diff m
  | .inj => M.inj m
  | .injOn r => M.injOn m (r.a.denote env) r.n

/-- Every fact of a list holds. -/
def Fact.All (code : M.Code) (m : M.Mem) (env : List (BitVec 64)) : List Fact → Prop
  | [] => True
  | f :: fs => f.denote M code m env ∧ Fact.All code m env fs

def Goal.denote (code : M.Code) (m : M.Mem) (env : List (BitVec 64)) : Goal → Prop
  | .rd r => M.rd m (r.a.denote env) r.n
  | .wr r => M.wr code m (r.a.denote env) r.n
  | .ap r s => M.ap m (r.a.denote env) r.n (s.a.denote env) s.n
  | .bnd r => (r.a.denote env).toNat + r.n ≤ M.limit
  | .eq a b => a.denote env = b.denote env

/-! ## The checker -/

/-- The root: `0` for an absolute address, atom `i` as `i + 1`. -/
def Addr.base : Addr → Nat
  | .var i => i + 1
  | .add a _ => a.base
  | .sub a _ => a.base
  | .lit _ => 0

/-- The offset from the root, modulo `2 ^ 64`. -/
def Addr.off : Addr → Nat
  | .var _ => 0
  | .lit c => c % 18446744073709551616
  | .add a c => (a.off + c) % 18446744073709551616
  | .sub a c => (a.off + (18446744073709551616 - c % 18446744073709551616)) % 18446744073709551616

/-- The distance from `o` to `r`, modulo `2 ^ 64`. -/
def dist (r o : Addr) : Nat := (r.off + (18446744073709551616 - o.off)) % 18446744073709551616

/-- `r` lies inside `o`: one root, and the distance plus `r`'s length at most `o`'s. -/
def within (r o : Rng) : Bool :=
  Nat.beq r.a.base o.a.base && Nat.ble (dist r.a o.a + r.n) o.n

/-- One root, each at least the other's length past it modulo `2 ^ 64`. -/
def sameApart (r s : Rng) : Bool :=
  Nat.beq r.a.base s.a.base && Nat.ble r.n (dist s.a r.a) && Nat.ble s.n (dist r.a s.a)

/-- Two ranges inside `o`, apart as offsets in it. -/
def inside2 (r s o : Rng) : Bool :=
  within r o && within s o &&
    (Nat.ble (dist r.a o.a + r.n) (dist s.a o.a) || Nat.ble (dist s.a o.a + s.n) (dist r.a o.a))

/-- A readable or writable fact's range. -/
def Fact.cov? : Fact → Option Rng
  | .rd o | .wr o => some o
  | _ => none

def Fact.isDiff : Fact → Bool
  | .diff => true
  | _ => false

def Fact.isInj : Fact → Bool
  | .inj => true
  | _ => false

/-- `r` and `s` parts of the ranges of an apart fact, either way round. -/
def Fact.apOf (r s : Rng) : Fact → Bool
  | .ap r' s' => (within r r' && within s s') || (within r s' && within s r')
  | _ => false

/-- `r` and `s` apart inside a readable or writable fact's range. -/
def Fact.covBoth (r s : Rng) (f : Fact) : Bool :=
  match f.cov? with
  | some o => inside2 r s o
  | none => false

/-- `r` and `s` apart inside the range of an `injOn` fact. -/
def Fact.injOnBoth (r s : Rng) : Fact → Bool
  | .injOn o => inside2 r s o
  | _ => false

/-- Whether `facts` decide `goal` (`wrReadable`: the model's, writable bytes readable). -/
def check (wrReadable : Bool) (facts : List Fact) : Goal → Bool
  | .rd r => facts.any fun
    | .rd o => within r o
    | .wr o => wrReadable && within r o
    | _ => false
  | .wr r => facts.any fun
    | .wr o => within r o
    | _ => false
  | .bnd r => facts.any fun f => match f.cov? with
    | some o => within r o
    | none => false
  | .ap r s => Nat.beq r.n 0 || Nat.beq s.n 0 || (facts.any Fact.isDiff && sameApart r s) ||
      facts.any (Fact.apOf r s) || (facts.any Fact.isInj && facts.any (Fact.covBoth r s)) ||
      facts.any (Fact.injOnBoth r s)
  | .eq a b => Nat.beq a.base b.base && Nat.beq a.off b.off

/-! ## Soundness -/

def baseVal (env : List (BitVec 64)) : Nat → BitVec 64
  | 0 => 0
  | i + 1 => env.getD i 0

theorem Addr.off_lt (a : Addr) : a.off < 18446744073709551616 := by
  cases a <;> simp only [Addr.off] <;> omega

theorem Addr.denote_eq (env : List (BitVec 64)) (a : Addr) :
    a.denote env = baseVal env a.base + BitVec.ofNat 64 a.off := by
  induction a with
  | var i => simp [Addr.denote, Addr.base, Addr.off, baseVal]
  | lit c =>
    show BitVec.ofNat 64 c = 0 + BitVec.ofNat 64 (c % 18446744073709551616)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat]
    omega
  | add a c ih =>
    simp only [Addr.denote, Addr.base, Addr.off, ih]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  | sub a c ih =>
    simp only [Addr.denote, Addr.base, Addr.off, ih]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

theorem dist_eq (env : List (BitVec 64)) (r o : Addr) (hb : r.base = o.base) :
    r.denote env = o.denote env + BitVec.ofNat 64 (dist r o) := by
  rw [Addr.denote_eq, Addr.denote_eq, hb, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have := o.off_lt
  have := r.off_lt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, dist]
  omega

theorem sub_toNat (env : List (BitVec 64)) (r o : Addr) (hb : r.base = o.base) :
    (r.denote env - o.denote env).toNat = dist r o := by
  rw [dist_eq env r o hb]
  have : dist r o < 18446744073709551616 := Nat.mod_lt _ (by decide)
  have e : o.denote env + BitVec.ofNat 64 (dist r o) - o.denote env =
      BitVec.ofNat 64 (dist r o) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := (o.denote env).isLt
    omega
  rw [e, BitVec.toNat_ofNat]
  omega

theorem within_sound {env : List (BitVec 64)} {r o : Rng} (h : within r o = true) :
    r.a.denote env = o.a.denote env + BitVec.ofNat 64 (dist r.a o.a) ∧
      dist r.a o.a + r.n ≤ o.n := by
  simp only [within, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  exact ⟨dist_eq env _ _ h.1, h.2⟩

/-- `r` inside `o`, which lies below `L < 2 ^ 64`: `r`'s address as a number. -/
theorem within_toNat {L : Nat} (hL : L < 18446744073709551616) {env : List (BitVec 64)} {r o : Rng}
    (hb : (o.a.denote env).toNat + o.n ≤ L) (h : within r o = true) :
    (r.a.denote env).toNat = (o.a.denote env).toNat + dist r.a o.a ∧
      dist r.a o.a + r.n ≤ o.n := by
  obtain ⟨e, hd⟩ := within_sound (env := env) h
  refine ⟨?_, hd⟩
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := dist r.a o.a) (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem Fact.All.mem {M : Model} {code m env} :
    ∀ {fs : List Fact} {f : Fact}, Fact.All M code m env fs →
      f ∈ fs → f.denote M code m env
  | _ :: _, _, ⟨h, _⟩, .head _ => h
  | _ :: _, _, ⟨_, hs⟩, .tail _ hm => Fact.All.mem hs hm

/-- A readable or writable fact's range lies below the limit. -/
theorem Fact.cov_low {code m env} {f : Fact} {o : Rng} (hf : f.denote M code m env)
    (ho : f.cov? = some o) : (o.a.denote env).toNat + o.n ≤ M.limit := by
  cases f <;> simp only [Fact.cov?, Option.some.injEq, reduceCtorEq] at ho <;> subst ho
  · exact M.rd_low hf
  · exact M.wr_low hf

theorem check_sound (code : M.Code) (m : M.Mem) (env : List (BitVec 64)) (fs : List Fact)
    (g : Goal) (hf : Fact.All M code m env fs) (hc : check M.wrReadable fs g = true) :
    g.denote M code m env := by
  cases g with
  | rd r =>
    obtain ⟨f, hm, hw⟩ := List.any_eq_true.1 hc
    have hfd := hf.mem hm
    cases f <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at hw
    case rd o =>
      obtain ⟨e1, e2⟩ := within_toNat M.limit_lt (M.rd_low hfd) hw
      exact M.rd_sub hfd (by omega) (by omega)
    case wr o =>
      obtain ⟨e1, e2⟩ := within_toNat M.limit_lt (M.wr_low hfd) hw.2
      exact M.rd_sub (M.wr_rd hw.1 hfd) (by omega) (by omega)
  | wr r =>
    obtain ⟨f, hm, hw⟩ := List.any_eq_true.1 hc
    have hfd := hf.mem hm
    cases f <;> simp only [Bool.false_eq_true] at hw
    case wr o =>
      obtain ⟨e1, e2⟩ := within_toNat M.limit_lt (M.wr_low hfd) hw
      exact M.wr_sub hfd (by omega) (by omega)
  | bnd r =>
    obtain ⟨f, hm, hw⟩ := List.any_eq_true.1 hc
    have hfd := hf.mem hm
    revert hw
    cases ho : f.cov? with
    | none => simp
    | some o =>
      intro hw
      have hb := Fact.cov_low M hfd ho
      obtain ⟨e1, e2⟩ := within_toNat M.limit_lt hb hw
      show (r.a.denote env).toNat + r.n ≤ M.limit
      omega
  | ap r s =>
    show M.ap m (r.a.denote env) r.n (s.a.denote env) s.n
    simp only [check, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hc
    rcases hc with ((((h0 | h0) | ⟨hd, hs⟩) | hany) | ⟨hi, hc⟩) | hon
    · rw [h0]; exact M.ap_zero
    · rw [h0]; exact M.ap_symm M.ap_zero
    · obtain ⟨f, hm, hw⟩ := List.any_eq_true.1 hd
      cases f <;> simp only [Fact.isDiff, Bool.false_eq_true] at hw
      have hfd : M.diff m := hf.mem hm
      simp only [sameApart, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hs
      obtain ⟨⟨hb, h1⟩, h2⟩ := hs
      apply M.ap_of_diff hfd
      · rw [sub_toNat env _ _ hb.symm]; exact h1
      · rw [sub_toNat env _ _ hb]; exact h2
    · obtain ⟨f, hm, hw⟩ := List.any_eq_true.1 hany
      have hfd := hf.mem hm
      cases f <;> simp only [Fact.apOf, Bool.or_eq_true, Bool.and_eq_true, Bool.false_eq_true] at hw
      case ap r' s' =>
        rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨e1, d1⟩ := within_sound (env := env) h1
          obtain ⟨e2, d2⟩ := within_sound (env := env) h2
          rw [e1, e2]
          exact M.ap_shift hfd d1 d2
        · obtain ⟨e1, d1⟩ := within_sound (env := env) h1
          obtain ⟨e2, d2⟩ := within_sound (env := env) h2
          rw [e1, e2]
          exact M.ap_shift (M.ap_symm hfd) d1 d2
    · obtain ⟨fi, hmi, hwi⟩ := List.any_eq_true.1 hi
      obtain ⟨f, hm, hw⟩ := List.any_eq_true.1 hc
      cases fi <;> simp only [Fact.isInj, Bool.false_eq_true] at hwi
      have hinj : M.inj m := hf.mem hmi
      have hfd := hf.mem hm
      revert hw
      unfold Fact.covBoth
      cases ho : f.cov? with
      | none => simp
      | some o =>
        intro hw
        have hb := Fact.cov_low M hfd ho
        simp only [inside2, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hw
        obtain ⟨⟨h1, h2⟩, h3⟩ := hw
        obtain ⟨a1, b1⟩ := within_toNat M.limit_lt hb h1
        obtain ⟨a2, b2⟩ := within_toNat M.limit_lt hb h2
        have := M.limit_le
        exact M.ap_of_lt hinj (by omega) (by omega) (by omega)
    · obtain ⟨f, hm, hw⟩ := List.any_eq_true.1 hon
      have hfd := hf.mem hm
      cases f <;> simp only [Fact.injOnBoth, Bool.false_eq_true] at hw
      case injOn o =>
        have hb : (o.a.denote env).toNat + o.n ≤ M.limit := M.injOn_low hfd
        simp only [inside2, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hw
        obtain ⟨⟨h1, h2⟩, h3⟩ := hw
        obtain ⟨a1, b1⟩ := within_toNat M.limit_lt hb h1
        obtain ⟨a2, b2⟩ := within_toNat M.limit_lt hb h2
        exact M.ap_of_injOn hfd (by omega) (by omega) (by omega) (by omega) (by omega)
  | eq a b =>
    simp only [check, Bool.and_eq_true, Nat.beq_eq] at hc
    show a.denote env = b.denote env
    rw [Addr.denote_eq, Addr.denote_eq, hc.1, hc.2]

/-! ## Parts of ranges as numbers

What the tactic's arithmetic fallback (`Refine/Sep/Tactic.lean`) uses when a length is not a
literal: a part of a fact's range by its addresses as numbers. -/

/-- A part of the ranges of an apart fact, by their addresses as numbers. -/
theorem Model.ap_sub {m : M.Mem} {x y a b : BitVec 64} {p q n k : Nat} (h : M.ap m x p y q)
    (ha₁ : x.toNat ≤ a.toNat) (ha₂ : a.toNat + n ≤ x.toNat + p)
    (hb₁ : y.toNat ≤ b.toNat) (hb₂ : b.toNat + k ≤ y.toNat + q) : M.ap m a n b k := by
  have ea : a = x + BitVec.ofNat 64 (a.toNat - x.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := a.toNat - x.toNat) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have eb : b = y + BitVec.ofNat 64 (b.toNat - y.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := b.toNat - y.toNat) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  rw [ea, eb]
  exact M.ap_shift h (by omega) (by omega)

end X86Proofs.Refine.Sep
