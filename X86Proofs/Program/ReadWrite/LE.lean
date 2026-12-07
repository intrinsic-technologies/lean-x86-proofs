import X86Proofs.Program.ReadWrite.Bytes

/-!
# Little-endian numbers and loads

A load (`memLoad`) of `8 * k` bits reads `k` bytes as a little-endian number; a specification
states such a number from bytes (a key, a nonce, a length field). `leNat k f`: the number the `k`
bytes `f 0, …, f (k - 1)` make, byte `i` weighing `256 ^ i`.

- **Loads as numbers.** `memLoad_toNat`: the `8 * k` bits at `a` are the number of the `k` bytes
  there (a byte not in memory read as 0, as `memByte` reads it), for every `k`, with no bound on
  the width (`Bytes.memLoad` asks `n ≤ 128`); `memLoad_eq_leNat`, the same as a bit vector;
  `Bytes.memLoad_leNat`, a byte window's load.
- **Numbers as bytes.** `leNat_byte`: byte `i` of the number is `f i`; `leNat_storedByte`: the
  number of a value's bytes (`storedByte`, what a store writes) is the value.
- `leNat_lt`, `leNat_congr`: the number is below `2 ^ (8 * k)` and reads only the `k` bytes;
  `leNat_add`: a number of `n + k` bytes from the first `n` and the `k` after them, so that the
  words of a multi-word number read one load at a time make up its whole value.

Big-endian numbers and byte-swapped loads are in `Program/ReadWrite/BE.lean`.
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess

/-- The number the `k` bytes `f 0, …, f (k - 1)` make, little-endian: byte `i` weighs
`256 ^ i`. -/
def leNat : Nat → (Nat → UInt8) → Nat
  | 0, _ => 0
  | k + 1, f => (f 0).toNat + 256 * leNat k (fun i => f (i + 1))

/-- No bytes make 0. -/
@[simp] theorem leNat_zero (f : Nat → UInt8) : leNat 0 f = 0 := rfl

/-- `k + 1` bytes: the first, plus 256 times the number of the rest. -/
theorem leNat_succ (k : Nat) (f : Nat → UInt8) :
    leNat (k + 1) f = (f 0).toNat + 256 * leNat k (fun i => f (i + 1)) := rfl

/-- The number of `k` bytes is below `2 ^ (8 * k)`. -/
theorem leNat_lt (k : Nat) (f : Nat → UInt8) : leNat k f < 2 ^ (8 * k) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have h0 : (f 0).toNat < 256 := (f 0).toNat_lt
    have h1 := ih (fun i => f (i + 1))
    have h2 : 256 * (leNat k (fun i => f (i + 1)) + 1) ≤ 256 * 2 ^ (8 * k) :=
      Nat.mul_le_mul_left _ h1
    rw [leNat_succ, show 8 * (k + 1) = 8 * k + 8 by omega, Nat.pow_add]
    have : (2 : Nat) ^ 8 = 256 := rfl
    rw [this]
    omega

/-- The number reads only its `k` bytes. -/
theorem leNat_congr {k : Nat} {f g : Nat → UInt8} (h : ∀ i < k, f i = g i) :
    leNat k f = leNat k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    rw [leNat_succ, leNat_succ, h 0 (by omega), ih fun i hi => h (i + 1) (by omega)]

/-- `n + k` bytes: the number of the first `n`, plus `256 ^ n` times the number of the `k` after
them. -/
theorem leNat_add (n k : Nat) (f : Nat → UInt8) :
    leNat (n + k) f = leNat n f + 256 ^ n * leNat k (fun i => f (n + i)) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have hf : (fun i => f (n + i + 1)) = fun i => f (n + 1 + i) :=
      funext fun i => by rw [Nat.add_right_comm]
    rw [Nat.add_right_comm, leNat_succ, leNat_succ, ih, hf, Nat.pow_succ', Nat.mul_add,
      Nat.mul_assoc, Nat.add_assoc]

/-- Byte `i` of the number of `k` bytes, `i < k`: the byte `f i`. -/
theorem leNat_byte (k : Nat) (f : Nat → UInt8) {i : Nat} (hi : i < k) :
    leNat k f / 256 ^ i % 256 = (f i).toNat := by
  induction k generalizing f i with
  | zero => omega
  | succ k ih =>
    have h0 : (f 0).toNat < 256 := (f 0).toNat_lt
    rw [leNat_succ]
    cases i with
    | zero =>
      rw [Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [Nat.pow_succ, Nat.mul_comm (256 ^ i) 256, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt h0, Nat.zero_add]
      exact ih (fun j => f (j + 1)) (by omega)

/-- The `k` bytes of a number below `2 ^ (8 * k)` (byte `i` its digit `i` in base 256) make the
number. -/
theorem leNat_digits (k N : Nat) (hN : N < 2 ^ (8 * k)) :
    leNat k (fun i => UInt8.ofNat (N / 256 ^ i)) = N := by
  induction k generalizing N with
  | zero => simp at hN; simp [hN]
  | succ k ih =>
    have hN' : N / 256 < 2 ^ (8 * k) := by
      rw [show 8 * (k + 1) = 8 * k + 8 by omega, Nat.pow_add] at hN
      have : (2 : Nat) ^ 8 = 256 := rfl
      rw [this] at hN
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hN)
    have hshift : (fun i => UInt8.ofNat (N / 256 ^ (i + 1))) =
        fun i => UInt8.ofNat (N / 256 / 256 ^ i) := by
      funext i
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    rw [leNat_succ, hshift, ih _ hN']
    simp only [Nat.pow_zero, Nat.div_one, UInt8.toNat_ofNat']
    have : (2 : Nat) ^ 8 = 256 := rfl
    rw [this]
    omega

/-- The bytes of a value (`storedByte`, what a store writes of it), `k` of them at least as many
as its width covers, make the value. -/
theorem leNat_storedByte {n : Nat} (v : BitVec n) (k : Nat) (h : n ≤ 8 * k) :
    leNat k (storedByte v) = v.toNat := by
  have hv : v.toNat < 2 ^ (8 * k) :=
    Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) h)
  have hb : storedByte v = fun i => UInt8.ofNat (v.toNat / 256 ^ i) := by
    funext i
    rw [storedByte, Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  rw [hb, leNat_digits k _ hv]

/-- A value of `8 * k` bits whose byte `i` is the number's, for every `i < k`, is the number. -/
private theorem eq_ofNat_of_storedByte {k : Nat} {x : BitVec (8 * k)} {N : Nat}
    (hN : N < 2 ^ (8 * k)) (h : ∀ i < k, (storedByte x i).toNat = N / 256 ^ i % 256) :
    x = BitVec.ofNat (8 * k) N := by
  apply storedByte_injective (by omega)
  intro i hi
  rw [show 8 * k / 8 = k by omega] at hi
  apply UInt8.toNat_inj.mp
  rw [h i hi, storedByte, UInt8.toNat_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN,
    Nat.shiftRight_eq_div_pow, Nat.pow_mul]

/-- **A load as a little-endian number**: the `8 * k` bits at `a` are the number of the `k` bytes
there, as `memByte` reads them (0 where there is none). -/
theorem memLoad_eq_leNat (m : Ram) (a : BitVec 64) (k : Nat) :
    memLoad m a (8 * k) =
      BitVec.ofNat (8 * k) (leNat k fun i => memByte m (a + BitVec.ofNat 64 i)) := by
  apply eq_ofNat_of_storedByte (leNat_lt _ _)
  intro i hi
  rw [storedByte_memLoad m a i (by omega), leNat_byte _ _ hi]

/-- **A load's number** (`memLoad_eq_leNat`): the little-endian number of the bytes it reads. -/
theorem memLoad_toNat (m : Ram) (a : BitVec 64) (k : Nat) :
    (memLoad m a (8 * k)).toNat = leNat k fun i => memByte m (a + BitVec.ofNat 64 i) := by
  rw [memLoad_eq_leNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (leNat_lt _ _)]

/-- A load of a byte window: the little-endian number of the window's bytes. -/
theorem Bytes.memLoad_leNat {m : Ram} {a : BitVec 64} {k : Nat} {f : Nat → UInt8}
    (h : Bytes m a k f) : X86Proofs.memLoad m a (8 * k) = BitVec.ofNat (8 * k) (leNat k f) := by
  rw [memLoad_eq_leNat]
  congr 1
  apply leNat_congr
  intro i hi
  change (m[a + BitVec.ofNat 64 i]?).getD 0 = f i
  rw [h i hi]
  rfl

end X86Proofs
