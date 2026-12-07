import X86Proofs.Program.ReadWrite.LE

/-!
# Big-endian numbers and byte-swapped loads

A load reads its bytes least significant first (`leNat`, `Program/ReadWrite/LE.lean`); with its
bytes reversed (`bswapSpec`, `Instructions/Bswap/Operation.lean`) it reads them most significant
first, as a big-endian field of a file or a packet, or a number a standard writes as octets, is
laid out. `beNat k f`: the number the `k` bytes `f 0, …, f (k - 1)` make, big-endian, byte `i`
weighing `256 ^ (k - 1 - i)`.

`bswapSpec` reverses the bytes of a value of any whole number of bytes, and the theorems here hold
at every such width. The instruction `BSWAP` computes it at 32 and 64 bits alone
(`bswap_operation`). At `k = 4` and `k = 8`, a `mov` followed by a `bswap` gives the big-endian
number when the load's guard holds. On the bare machine, `MemReadable` requires present bytes
below 4 GiB. On a process, `LinuxUserProofs.Readable` requires each byte to lie below the user
limit in a mapping that permits reads. The equality for `memLoad` uses 0 when a byte read gives
`none`.
At another width they are about `bswapSpec` and no instruction: a 16-bit `BSWAP` is undefined, and
lean-x86 writes zero, so its result is not `bswapSpec`'s at `k = 2`.

- **Byte-swapped loads as numbers.** `bswapSpec_memLoad_toNat`: the `8 * k` bits at `a`, their
  bytes reversed, are the big-endian number of the `k` bytes there (a byte not in memory read as 0,
  as `memByte` reads it), in any memory (`PhysicalMemory`: the bare machine's `Ram`, a process's);
  `Bytes.bswapSpec_memLoad_toNat`, a byte window's (at an offset, the window's part `Bytes.sub`);
  `toNat_bswapSpec`, any value's, from its bytes (`storedByte`).
- **Two byte reversals cancel.** `bswapSpec_bswapSpec`: a big-endian doubleword or quadword read
  with `bswap` and written back with `bswap`, or compared with the word it came from.
- **Numbers in parts.** `beNat_add` (and `leNat_add`, `LE.lean`): a number of `n + k` bytes from
  the first `n` and the `k` after them, so that the words of a multi-word number read one load at
  a time make up its whole value (`beNat 16 f = beNat 8 f * 256 ^ 8 + beNat 8 fun i => f (8 + i)`).
- `beNat_eq_leNat_reverse` identifies the big-endian number with the reversed bytes read least
  significant first. `foldl_eq_beNat_acc` rewrites a decoder's fold over the bytes to
  `acc * 256 ^ k + beNat k f`. By `beNat_lt` and `beNat_congr`, the number is below
  `2 ^ (8 * k)` and reads only the `k` bytes.
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess

/-- The number the `k` bytes `f 0, …, f (k - 1)` make, big-endian: byte `i` weighs
`256 ^ (k - 1 - i)`. -/
def beNat : Nat → (Nat → UInt8) → Nat
  | 0, _ => 0
  | k + 1, f => (f 0).toNat * 256 ^ k + beNat k (fun i => f (i + 1))

@[simp, inherit_doc leNat_zero] theorem beNat_zero (f : Nat → UInt8) : beNat 0 f = 0 := rfl

/-- `k + 1` bytes: the first, weighing `256 ^ k`, plus the number of the rest. -/
theorem beNat_succ (k : Nat) (f : Nat → UInt8) :
    beNat (k + 1) f = (f 0).toNat * 256 ^ k + beNat k (fun i => f (i + 1)) := rfl

@[inherit_doc leNat_lt]
theorem beNat_lt (k : Nat) (f : Nat → UInt8) : beNat k f < 2 ^ (8 * k) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have h0 : (f 0).toNat < 256 := (f 0).toNat_lt
    have h1 := ih (fun i => f (i + 1))
    have hp : (256 : Nat) ^ k = 2 ^ (8 * k) := by
      rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
    have h2 : (f 0).toNat * 2 ^ (8 * k) ≤ 255 * 2 ^ (8 * k) := Nat.mul_le_mul_right _ (by omega)
    rw [beNat_succ, hp, show 8 * (k + 1) = 8 * k + 8 by omega, Nat.pow_add]
    have : (2 : Nat) ^ 8 = 256 := rfl
    rw [this]
    omega

@[inherit_doc leNat_congr]
theorem beNat_congr {k : Nat} {f g : Nat → UInt8} (h : ∀ i < k, f i = g i) :
    beNat k f = beNat k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    rw [beNat_succ, beNat_succ, h 0 (by omega), ih fun i hi => h (i + 1) (by omega)]

/-- `n + k` bytes: the number of the first `n`, weighing `256 ^ k`, plus the number of the `k`
after them. -/
theorem beNat_add (n k : Nat) (f : Nat → UInt8) :
    beNat (n + k) f = beNat n f * 256 ^ k + beNat k (fun i => f (n + i)) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_right_comm, beNat_succ, beNat_succ, ih, Nat.pow_add, Nat.add_mul, Nat.mul_assoc,
      Nat.add_assoc]
    congr 2
    exact beNat_congr fun i _ => by rw [Nat.add_right_comm]

/-- The bytes most significant first are the reversed bytes least significant first. -/
theorem beNat_eq_leNat_reverse (k : Nat) (f : Nat → UInt8) :
    beNat k f = leNat k (fun i => f (k - 1 - i)) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [beNat_succ, ih, leNat_add k 1, leNat_succ, leNat_zero, Nat.mul_zero, Nat.add_zero,
      show k + 1 - 1 - (k + 0) = 0 by omega, Nat.mul_comm, Nat.add_comm]
    congr 1
    exact leNat_congr fun i hi => by rw [show k + 1 - 1 - i = k - 1 - i + 1 by omega]

/-- **A byte-swapped value's number**: a value's `toNat` with its bytes reversed (`bswapSpec`, at
any whole number of bytes) is its bytes (`storedByte`, what a store writes of it), most significant
first. -/
theorem toNat_bswapSpec {n : Nat} (v : BitVec n) (hn : n % 8 = 0) :
    (bswapSpec v).toNat = beNat (n / 8) (storedByte v) := by
  rw [← leNat_storedByte (bswapSpec v) (n / 8) (by omega), beNat_eq_leNat_reverse]
  exact leNat_congr fun i hi => storedByte_bswapSpec v hi

/-- **Two byte reversals cancel**: reversing the bytes twice gives the value back. -/
theorem bswapSpec_bswapSpec {n : Nat} (x : BitVec n) (hn : n % 8 = 0) :
    bswapSpec (bswapSpec x) = x := by
  apply storedByte_injective hn
  intro i hi
  rw [storedByte_bswapSpec _ hi, storedByte_bswapSpec _ (by omega)]
  congr 1
  omega

/-- **A byte-swapped load's number**: the `8 * k` bits loaded at `a` from any memory, their bytes
reversed (`bswapSpec`), are the big-endian number of the `k` bytes the load reads, as `memByte`
reads them (0 where there is none). At `k = 4` and `k = 8`, where the load's guard holds (the
platform's, which the equality does not ask), that is what a `mov` followed by a `bswap` leaves
(`bswap_operation`). At another `k` it is about `bswapSpec` alone: a 16-bit `BSWAP` is undefined,
and lean-x86 writes zero. -/
theorem bswapSpec_memLoad_toNat {σ : Type} [PhysicalMemory σ] (m : σ) (a : BitVec 64) (k : Nat) :
    (bswapSpec (memLoad m a (8 * k))).toNat =
      beNat k fun i => memByte m (a + BitVec.ofNat 64 i) := by
  rw [toNat_bswapSpec _ (by omega), show 8 * k / 8 = k by omega]
  exact beNat_congr fun i hi => storedByte_memLoad m a i (by omega)

/-- A byte-swapped load of a byte window: the big-endian number of the window's bytes. -/
theorem Bytes.bswapSpec_memLoad_toNat {m : Ram} {a : BitVec 64} {k : Nat} {f : Nat → UInt8}
    (h : Bytes m a k f) : (bswapSpec (X86Proofs.memLoad m a (8 * k))).toNat = beNat k f := by
  rw [X86Proofs.bswapSpec_memLoad_toNat]
  apply beNat_congr
  intro i hi
  change (m[a + BitVec.ofNat 64 i]?).getD 0 = f i
  rw [h i hi]
  rfl

/-- Folding `k` bytes most significant first multiplies the initial accumulator by `256 ^ k`
and adds the big-endian number formed by the bytes. -/
theorem foldl_eq_beNat_acc (k : Nat) (f : Nat → UInt8) (acc : Nat) :
    ((List.range k).map f).foldl (fun acc b => acc * 256 + b.toNat) acc =
      acc * 256 ^ k + beNat k f := by
  induction k generalizing acc with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, ih, beNat_add k 1]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, beNat_succ,
      beNat_zero, Nat.pow_zero, Nat.mul_one, Nat.add_zero, Nat.pow_succ]
    rw [Nat.add_mul, Nat.mul_assoc]
    omega

end X86Proofs
