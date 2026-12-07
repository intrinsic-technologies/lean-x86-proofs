import X86Proofs.Core.Mode
import X86Proofs.Core.Oracle
import X86Proofs.Core.ReadOnly
import X86Proofs.Step.ReadyToStepCore
import X86Proofs.Step.FixedPart
import X86Proofs.Step.MemoryLayout

/-!
# The memory model: what the library's lemmas for any machine ask of memory

lean-x86 runs one generated instruction semantics over two machines: the bare machine (`Ram`, the
generated page walk over page tables in RAM) and a LinuxUser process (`KernelData`, a lookup in
the process's address space). The generated code is the same; what differs is the translation a
memory access goes through and the memory it reaches.

`MemoryModel σ` is the interface between the two. A lemma stated for any memory `σ` with a
`MemoryModel` holds on both machines; each machine proves the class's laws once
(`Step/Fetch.lean` for `Ram`, `LinuxUserProofs` for `KernelData`). The laws are stated at the last
point where the two machines differ: the stages of one access that go through translation.

So far the class covers instruction fetch:

- `MemoryModel.ModelReady s`: the model's own facts of a state ready to step, from which the
  fetch facts follow at the state `Fetch_And_Execute` starts from (`modelReady_fetchReady`), and
  which a state with the same fixed part and memory shares (`modelReady_of_fixedPart`);
- `MemoryModel.FetchReady s`: what the fetch needs of the state (control registers, the code
  segment, the model's paging facts), opaque to a generic lemma but for `fetchReady_cs` (CS is a
  flat 64-bit code segment), `fetchReady_lma` (long mode is active) and `fetchReady_cr0`
  (protected mode with paging);
- the memory's own layout (`MemoryLayout`, which the class extends): its address limit
  (`memoryLimit σ`), its code bytes (`MemoryLayout.CodeByte`) and its storage cells;
- `memoryLimit σ`: the addresses the model's lemmas cover lie below it (4 GiB on the bare
  machine, whose page tables identity-map that much);
- `MemoryModel.fetchByte`: the stages of one byte's fetch.

From these, for any model: `memFetch_run_imm` (a fetch of 1, 2, 4 or 8 bytes), `memFetch_run`
(one byte) and `memFetch_run_of_bytesAt` (byte `i` of an instruction stored at RIP, `BytesAt`).
The loop that assembles the bytes is proved here once.
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers
open scoped X86.Runtime.Syntax

/-- `s` after `k` byte fetches: each draws 464 oracle bits for its address translation. -/
def afterFetches {σ : Type} (s : X86.State σ) (k : Nat) : X86.State σ :=
  { s with oracle := oracleSkip s.oracle (464 * k) }

theorem SameControls.afterFetches {σ : Type} (s : X86.State σ) (k : Nat) :
    SameControls s (X86Proofs.afterFetches s k) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem afterFetches_zero {σ : Type} (s : X86.State σ) : afterFetches s 0 = s := by
  simp [afterFetches, oracleSkip]

theorem SameControls.beforeFetch {σ : Type} (s : X86.State σ) : SameControls s (beforeFetch s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
What the library's lemmas for any machine ask of memory `σ`, with its `PhysicalMemory` instance,
its translation and its event delivery: the three things a machine chooses. Each law is proved
once per machine.
-/
class MemoryModel (σ : Type) [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    extends MemoryLayout σ where
  /-- The facts of the state lean-x86's instruction fetch needs. -/
  FetchReady : X86.State σ → Prop
  /-- The model's own facts of a state that is ready to step (its paging and memory-type
  configuration), beside the facts every machine shares (`ReadyToStep`). -/
  ModelReady : X86.State σ → Prop
  /-- `ModelReady` reads only what no instruction writes (`fixedPart`) and the memory. -/
  modelReady_of_fixedPart : ∀ {s t : X86.State σ}, ModelReady s → fixedPart t = fixedPart s →
    t.external = s.external → ModelReady t
  /-- A state ready to step can fetch, from the state `Fetch_And_Execute` starts at. -/
  modelReady_fetchReady : ∀ {s : X86.State σ}, ModelReady s → FetchReady (beforeFetch s)
  /-- Fetches draw oracle bits and change nothing readiness reads. -/
  fetchReady_afterFetches : ∀ {s : X86.State σ}, FetchReady s → ∀ k, FetchReady (afterFetches s k)
  /-- CS is a flat 64-bit code segment. -/
  fetchReady_cs : ∀ {s : X86.State σ}, FetchReady s → FlatCode64 s.CS
  /-- Long mode is active. -/
  fetchReady_lma : ∀ {s : X86.State σ}, FetchReady s → s.IA32_EFER.LMA = 1
  /-- Protected mode and paging are on. -/
  fetchReady_cr0 : ∀ {s : X86.State σ}, FetchReady s → Prelude.CR0.ProtectedModePaging s.CR0
  /-- The null data segment lean-x86's `Mem_Fetch` builds from CS exists. -/
  fetchSegment : ∀ {s : X86.State σ}, FetchReady s → ∃ segment, Null_Segment s.CS = .ok segment
  /-- The four stages `Mem_Fetch` goes through for one byte at `ip`, after `k` fetches: create
  the logical address in the null data segment of CS (drawing the oracle bits), translate it to
  linear and physical addresses, and read the byte. -/
  fetchByte : ∀ (s : X86.State σ) (k : Nat) (ip : BitVec 64) (byte : UInt8), FetchReady s →
    ip.toNat < limit → CodeByte s.external ip byte →
    ∀ segment, Null_Segment s.CS = .ok segment →
    ∃ logical linear physical,
      (Create_Logical_Address segment ip 8).run (afterFetches s k) =
        (.ok logical, afterFetches s (k + 1)) ∧
      (Translate_Logical_To_Linear logical .Normal_Alignment s.CS true).run
          (afterFetches s (k + 1)) =
        (.ok linear, afterFetches s (k + 1)) ∧
      (Translate_Linear_To_Physical.interpreted linear .Memory_Execute).run
          (afterFetches s (k + 1)) =
        (.ok physical, afterFetches s (k + 1)) ∧
      (Physical_Mem_Fetch physical).run (afterFetches s (k + 1)) =
        (.ok byte.toBitVec, afterFetches s (k + 1))

/-! ### The fetch loop -/

/-- A `for` loop over `g j`, `g (j + 1)`, …, `g (j + m - 1)` whose body takes accumulator `bs i` and
state `ss i` to `bs (i + 1)` and `ss (i + 1)` at each `i` ends with `bs (j + m)` and
`ss (j + m)`. -/
theorem specM_forIn_range'_run {ε σ α β : Type} (g : Nat → α)
    (f : α → β → X86.Runtime.SpecM ε σ (ForInStep β)) (bs : Nat → β) (ss : Nat → σ) (m j : Nat)
    (h : ∀ i, j ≤ i → i < j + m →
      (f (g i) (bs i)).run (ss i) = (.ok (.yield (bs (i + 1))), ss (i + 1))) :
    (forIn ((List.range' j m).map g) (bs j) f).run (ss j) = (.ok (bs (j + m)), ss (j + m)) := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    simp only [List.range'_succ, List.map_cons, List.forIn_cons]
    rw [specM_bind_run _ _ (h j (Nat.le_refl _) (by omega))]
    have := ih (j + 1) (fun i h1 h2 => h i (by omega) (by omega))
    rw [show j + 1 + m = j + (m + 1) by omega] at this
    exact this

/-- The first `j` bytes `b 0`, …, `b (j - 1)` assembled little-endian into `n` bits, the way
lean-x86's `Mem_Fetch` assembles them (one `setSlice` per byte). -/
def immPartial {n : Nat} (b : Nat → BitVec 8) : Nat → BitVec n
  | 0 => 0
  | j + 1 => X86.Runtime.setSlice (immPartial b j) (8 * j) 8 (b j)

/-- The unwritten-bits mask after `j` bytes. -/
def maskPartial (n : Nat) : Nat → BitVec n
  | 0 => BitVec.allOnes n
  | j + 1 => X86.Runtime.setSlice (maskPartial n j) (8 * j) 8 0

/-- Writing byte `i` into the value assembled from bytes `0`, …, `i - 1` gives the value
assembled from bytes `0`, …, `i`. -/
theorem writeSlice_immPartial {N : Int} (b : Nat → BitVec 8) (i : Nat) :
    X86.Runtime.InitializedBits.writeSlice
        (⟨immPartial b i, maskPartial N.toNat i⟩ : X86.Runtime.InitializedBits N) ((i : Int) * 8) 8
        (b i) = ⟨immPartial b (i + 1), maskPartial N.toNat (i + 1)⟩ := by
  have h3 : ((i : Int) * 8).toNat = 8 * i := by omega
  simp [x86_runtime, h3, immPartial, maskPartial]

/-- lean-x86's `intRange 0 (m - 1)`, the indices of an `m`-byte loop. -/
theorem intRange_zero (m : Nat) (hi : Int) (h : hi = (m : Int) - 1) :
    X86.Runtime.intRange 0 hi = (List.range' 0 m).map (fun i : Nat => (0 : Int) + i) := by
  subst h
  simp only [x86_runtime, ← List.range_eq_range']
  congr
  omega

/-- `ip + i`, as `Mem_Fetch` computes the address of byte `i`. -/
theorem add_int_nat {σ : Type} (ip : BitVec 64) (i : Nat) (st : σ) :
    (liftM (Std.Bits.Add_int (n := 64) ip (i : Int)) :
      X86.Runtime.SpecM X86.Exception σ (BitVec 64)).run st = (.ok (ip + BitVec.ofNat 64 i), st) := by
  simp [x86_runtime, liftM, monadLift, MonadLift.monadLift, ExceptT.run, ExceptT.mk, pure,
    Except.mapError]
  rfl

theorem fetch_offset_limit (ip : BitVec 64) (i : Nat) (hi : i < 15) :
    (BitVec.add (BitVec.sub (ip + BitVec.ofNat 64 i) ip) 1#64).toNat ≤ 15 := by
  have hs : BitVec.sub (ip + BitVec.ofNat 64 i) ip = BitVec.ofNat 64 i := by
    exact (congrArg (fun x : BitVec 64 => BitVec.sub x ip) (BitVec.add_comm ip (BitVec.ofNat 64 i))).trans
      (BitVec.add_sub_cancel _ _)
  rw [hs]
  change ((BitVec.ofNat 64 i + 1#64 : BitVec 64)).toNat ≤ 15
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

section Fetch

variable {σ : Type} [PhysicalMemory σ] [Bindings] [Translate_Linear_To_Physical.Semantics σ]
  [Handle_Vectored_Event.Semantics σ] [MemoryModel σ]

-- The proof of `memFetch_run_imm` for one size: `nb` bytes, `n` bits. `Mem_Fetch`'s checks, the
-- loop (`specM_forIn_range'_run`, one `memFetch_byte_stages` per byte; byte 0 also records the physical
-- address and memory type for the trace), then the trace and the read of the assembled value.
set_option hygiene false in
local macro "fetch_tac " nb:num n:num : tactic => `(tactic| (
    unfold Mem_Fetch
    rw [accelerated_eq_self]
    unfold Mem_Fetch.source
    simp only [Int.cast_ofNat_Int, assert_of_true, Int.reduceLE, decide_true, ↓reduceIte, pure_bind,
      Int.reduceBEq, Bool.or_true, Bool.true_or, Nat.reduceDiv] at hlimit ⊢
    rw [specM_bind_run _ _ (hg _)]
    refine (specM_bind_run _ _ (value := $nb) rfl).trans ?_
    refine (specM_bind_run _ _
      (value := BitVec.add (BitVec.sub ip s.RIP) (BitVec.ofNat 64 $nb)) rfl).trans ?_
    have hlimit' : ¬X86.Runtime.Unsigned (BitVec.add (BitVec.sub ip s.RIP) (BitVec.ofNat 64 $nb)) > 15 := by
      change ¬(↑(BitVec.add (BitVec.sub ip s.RIP) (BitVec.ofNat 64 $nb)).toNat : Int) > 15
      omega
    simp only [hlimit', decide_false, Bool.false_eq_true, ↓reduceIte]
    refine (specM_bind_run _ _ (in64BitMode_of_flatCode64 (s := afterFetches s k)
      (MemoryModel.fetchReady_cs (MemoryModel.fetchReady_afterFetches h k))
      (MemoryModel.fetchReady_lma (MemoryModel.fetchReady_afterFetches h k)))).trans ?_
    simp only [↓reduceIte]
    rw [specM_bind_run _ _ (hg _)]
    rw [specM_bind_run _ _ hnull]
    refine (specM_bind_run _ _ (value := $nb) rfl).trans ?_
    rw [intRange_zero $nb _ (by decide)]
    obtain ⟨lg0, ln0, ph0, hc0, hl0, hp0, hb0⟩ :=
      MemoryModel.fetchByte s k (ip + BitVec.ofNat 64 0) (b 0) h (haddr 0 (by decide))
        (hmem 0 (by decide)) seg hseg
    refine (specM_bind_run _ _ (specM_forIn_range'_run (fun i : Nat => (0 : Int) + i) _
      (fun i => ((⟨immPartial (fun j => (b j).toBitVec) i, maskPartial _ i⟩ : X86.Runtime.InitializedBits _),
        if i = 0 then X86.Runtime.InitializedBits.empty 64
          else X86.Runtime.InitializedBits.ofValue ph0.translation1.physical_address,
        if i = 0 then none else some ph0.translation1.memory_type))
      (fun i => afterFetches s (k + i)) $nb 0 ?_)).trans ?_
    · intro i _ hi
      obtain ⟨lg, ln, ph, hc, hl, hp, hb, hph⟩ : ∃ lg ln ph,
          (Create_Logical_Address seg (ip + BitVec.ofNat 64 i) 8).run
            (afterFetches s (k + i)) = (.ok lg, afterFetches s (k + i + 1)) ∧
          (Translate_Logical_To_Linear lg .Normal_Alignment s.CS true).run
            (afterFetches s (k + i + 1)) = (.ok ln, afterFetches s (k + i + 1)) ∧
          (Translate_Linear_To_Physical.interpreted ln .Memory_Execute).run
              (afterFetches s (k + i + 1)) =
            (.ok ph, afterFetches s (k + i + 1)) ∧
          (Physical_Mem_Fetch ph).run (afterFetches s (k + i + 1)) =
            (.ok (b i).toBitVec, afterFetches s (k + i + 1)) ∧ (i = 0 → ph = ph0) := by
        by_cases hi0 : i = 0
        · subst hi0
          exact ⟨lg0, ln0, ph0, hc0, hl0, hp0, hb0, fun _ => rfl⟩
        · obtain ⟨lg, ln, ph, hc, hl, hp, hb⟩ := MemoryModel.fetchByte s (k + i) (ip + BitVec.ofNat 64 i)
            (b i) h (haddr i (by omega)) (hmem i (by omega)) seg hseg
          exact ⟨lg, ln, ph, hc, hl, hp, hb, fun h => absurd h hi0⟩
      simp only [Int.zero_add]
      refine (specM_bind_run _ _ (add_int_nat ip i _)).trans ?_
      refine (specM_bind_run _ _ hc).trans ?_
      rw [specM_bind_run _ _ (hg _)]
      refine (specM_bind_run _ _ (s := afterFetches s (k + i + 1))
        (by change (Translate_Logical_To_Linear _ _ s.CS true).run _ = _; exact hl)).trans ?_
      refine (specM_bind_run _ _ hp).trans ?_
      simp only [show (i : Int) * 8 ≤ $n - 8 by omega, decide_true, ↓reduceIte, pure_bind]
      refine (specM_bind_run _ _ hb).trans ?_
      rw [writeSlice_immPartial (N := $n) _ i]
      by_cases hi0 : i = 0
      · subst hi0
        rw [hph rfl]
        rfl
      · simp [hi0]
        rfl
    · have hmask : maskPartial $n $nb = 0 := by decide
      simp [x86_runtime, X86.Runtime.readInitialized, X86.__Trace_Physical_Mem,
        liftNoSourceException_eq, hmask, bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind,
        ExceptT.bindCont, pure, ExceptT.pure, StateT.pure, Bind.bind]
      rfl))

/--
Fetch of `n / 8` bytes (`n` = 8, 16, 32 or 64). On a state ready to fetch that has already done
`k` fetches, if the bytes `b 0`, `b 1`, … are code bytes at `ip`, `ip + 1`, …, below the
model's limit, and the fetch ends within lean-x86's 15-byte window from RIP, `Mem_Fetch ip n`
returns them assembled little-endian (`immPartial`) and uses up `n / 8` more fetches' oracle
bits; nothing else changes.
-/
theorem memFetch_run_imm (s : X86.State σ) (k : Nat) (h : MemoryModel.FetchReady s) (n : Nat)
    (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64) (ip : BitVec 64) (b : Nat → UInt8)
    (hlimit : (BitVec.add (BitVec.sub ip s.RIP) (BitVec.ofNat 64 (n / 8))).toNat ≤ 15)
    (haddr : ∀ j < n / 8, (ip + BitVec.ofNat 64 j).toNat < memoryLimit σ)
    (hmem : ∀ j < n / 8, MemoryLayout.CodeByte s.external (ip + BitVec.ofNat 64 j) (b j)) :
    (Mem_Fetch ip n).run (afterFetches s k) =
      (.ok (immPartial (fun j => (b j).toBitVec) (n / 8)), afterFetches s (k + n / 8)) := by
  have hg (state : X86.State σ) :
      (get : X86.Runtime.SpecM X86.Exception (X86.State σ) (X86.State σ)).run state =
        (.ok state, state) := rfl
  obtain ⟨seg, hseg⟩ := MemoryModel.fetchSegment h
  have hnull : (liftM (Null_Segment (afterFetches s k).CS) :
      X86.Runtime.SpecM X86.Exception (X86.State σ) X86.Helpers.Segment).run (afterFetches s k) =
        (.ok seg, afterFetches s k) := by
    change (liftM (Null_Segment s.CS) :
      X86.Runtime.SpecM X86.Exception (X86.State σ) X86.Helpers.Segment).run (afterFetches s k) = _
    rw [hseg]; rfl
  rcases hn with rfl | rfl | rfl | rfl
  · fetch_tac 1 8
  · fetch_tac 2 16
  · fetch_tac 4 32
  · fetch_tac 8 64

/--
Fetch of one byte. On a state ready to fetch that has already done `k` fetches, fetching the
code byte at `ip` (below the model's limit, within lean-x86's 15-byte instruction window from
RIP) returns it and uses up one more fetch's oracle bits; nothing else changes.
-/
theorem memFetch_run (s : X86.State σ) (k : Nat) (ip : BitVec 64) (byte : UInt8)
    (h : MemoryModel.FetchReady s)
    (hlimit : (BitVec.add (BitVec.sub ip s.RIP) 1#64).toNat ≤ 15)
    (haddr : ip.toNat < memoryLimit σ) (hmem : MemoryLayout.CodeByte s.external ip byte) :
    (Mem_Fetch ip 8).run (afterFetches s k) = (.ok byte.toBitVec, afterFetches s (k + 1)) := by
  have := memFetch_run_imm s k h 8 (by decide) ip (fun _ => byte) hlimit
    (fun j hj => by simpa [show j = 0 by omega] using haddr)
    (fun j hj => by simpa [show j = 0 by omega] using hmem)
  simpa [immPartial, X86.Runtime.setSlice] using this

/-- Byte `i` of a byte string at `r` that lies below the model's limit has an address below
it. -/
theorem code_address_limit (r : BitVec 64) {i len : Nat} (hr : r.toNat + len ≤ memoryLimit σ)
    (hi : i < len) : (BitVec.add r (BitVec.ofNat 64 i)).toNat < memoryLimit σ := by
  have hle : memoryLimit σ ≤ 2 ^ 64 := MemoryLayout.limit_le
  have ho : i < 2^64 := by omega
  change (r + BitVec.ofNat 64 i).toNat < memoryLimit σ
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho]
  omega

/-- `bytes` are code bytes of memory at `addr`, `addr + 1`, …. -/
def BytesAt (s : X86.State σ) (addr : BitVec 64) (bytes : List UInt8) : Prop :=
  ∀ i (hi : i < bytes.length),
    MemoryLayout.CodeByte s.external (addr + BitVec.ofNat 64 i) bytes[i]

/-- `BytesAt` depends only on memory. -/
theorem BytesAt.of_external_eq {s t : X86.State σ} (he : s.external = t.external)
    {addr : BitVec 64} {bytes : List UInt8} (h : BytesAt s addr bytes) : BytesAt t addr bytes := by
  unfold BytesAt; rw [← he]; exact h

/-- The first part of a byte string stored at `addr` is stored at `addr`. -/
theorem BytesAt.append_left {s : X86.State σ} {addr : BitVec 64} {l₁ l₂ : List UInt8}
    (h : BytesAt s addr (l₁ ++ l₂)) : BytesAt s addr l₁ := fun i hi => by
  have := h i (by simp; omega)
  rwa [List.getElem_append_left hi] at this

/-- The second part of a byte string stored at `addr` is stored right after the first part. -/
theorem BytesAt.append_right {s : X86.State σ} {addr : BitVec 64} {l₁ l₂ : List UInt8}
    (h : BytesAt s addr (l₁ ++ l₂)) : BytesAt s (addr + BitVec.ofNat 64 l₁.length) l₂ :=
  fun i hi => by
  have := h (l₁.length + i) (by simp; omega)
  rw [List.getElem_append_right (by omega), BitVec.ofNat_add, ← BitVec.add_assoc] at this
  simpa only [Nat.add_sub_cancel_left] using this

/--
The fetch lemma. If `bytes` are code bytes at RIP below the model's limit, and `k` bytes were
already fetched, fetching byte `i` of the instruction (one of the first 15, lean-x86's
instruction-length limit) returns `bytes[i]` and uses up one more fetch's oracle bits.

Only the fetched bytes need to lie below the limit, not lean-x86's whole 15-byte window:
`Mem_Fetch` translates one address per byte, and the 15-byte limit is a check on the offset from
RIP, not on the address.
-/
theorem memFetch_run_of_bytesAt (s : X86.State σ) (k : Nat) (h : MemoryModel.FetchReady s)
    {bytes : List UInt8} (hcode : BytesAt s s.RIP bytes)
    (hlow : s.RIP.toNat + bytes.length ≤ memoryLimit σ) (i : Nat)
    (hi : i < bytes.length) (h15 : i < 15) :
    (Mem_Fetch (BitVec.add s.RIP (BitVec.ofNat 64 i)) 8).run (afterFetches s k) =
      (.ok bytes[i].toBitVec, afterFetches s (k + 1)) := by
  have haddr := code_address_limit s.RIP hlow hi
  exact memFetch_run s k _ bytes[i] h (fetch_offset_limit s.RIP i h15) haddr (hcode i hi)

end Fetch

end X86Proofs
