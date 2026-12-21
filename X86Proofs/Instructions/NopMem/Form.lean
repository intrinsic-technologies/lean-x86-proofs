import X86Proofs.Step.Address
import X86Proofs.Instructions.Nop.Form

/-!
# The form of `NOP_MEMv_0F1F` (`0F 1F /0` with a memory operand)

At address size 64 the decoder fetches the SIB and displacement one byte at a time.
It never reads the data operand. With no LOCK prefix the form sets `Next_IP` to the
address after those instruction bytes.
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ] [Translate_Linear_To_Physical.Semantics σ]

/-- A memory NOP uses the final address and state from fetching its operand bytes. -/
theorem nop_m_form [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (rm : BitVec 3)
    (haddr : ctx.address_size = 64) (hlock : ctx.lock_prefix_present = false)
    (next : BitVec 64) (hf : (Fetch_Address_Bytes ip mod rm).run s = (.ok next, t)) :
    (X86.Instructions.NOP_MEMv_0F1F ip ctx mod rm).run s = (.ok (), withNextIP t next) := by
  unfold X86.Instructions.NOP_MEMv_0F1F X86.Instructions.NOP_Address_End
  simp only [haddr, show ((64 : Int) == 16) = false by decide, Bool.false_eq_true, ↓reduceIte]
  rw [specM_bind_run _ _ hf]
  simp [hlock]
  rfl

section Fetch
variable [Bindings] [Handle_Vectored_Event.Semantics σ] [MemoryModel σ]

/-- Fetching the displacement advances the instruction fetch state once per byte. -/
private theorem fetchBytes_run (s : X86.State σ) (k : Nat) (h : MemoryModel.FetchReady s)
    {bytes : List UInt8} (hc : BytesAt s s.RIP bytes) (hlow : s.RIP.toNat + bytes.length ≤ memoryLimit σ)
    (i n : Nat) (hlen : i + n ≤ bytes.length) (h15 : i + n ≤ 15) :
    (Fetch_Bytes (BitVec.add s.RIP (BitVec.ofNat 64 i)) n).run (afterFetches s k) =
      (.ok (), afterFetches s (k + n)) := by
  unfold Fetch_Bytes
  rw [intRange_zero n _ rfl]
  refine (specM_bind_run _ _ (specM_forIn_range'_run (fun j : Nat => (0 : Int) + j) _
    (fun _ => PUnit.unit) (fun j => afterFetches s (k + j)) n 0 ?_)).trans ?_
  · intro j _ hj
    simp only [Int.zero_add]
    rw [specM_bind_run _ _ (add_int_nat _ j _), ← BitVec.add_eq, add_ofNat_add,
      specM_bind_run _ _ (memFetch_run_of_bytesAt s (k + j) h hc hlow (i + j) (by omega) (by omega))]
    rfl
  · rw [Nat.zero_add]
    rfl

/-- The number of bytes fetched after the ModRM is exactly the length of the encoded tail. -/
theorem fetchAddressBytes_run (s : X86.State σ) (k : Nat) (h : MemoryModel.FetchReady s)
    (am : AddrMode) (hv : am.Valid)
    {bytes : List UInt8} (hc : BytesAt s s.RIP bytes) (hlow : s.RIP.toNat + bytes.length ≤ memoryLimit σ)
    (i : Nat) (htail : ∀ j < am.tail.length, bytes[i + j]? = am.tail[j]?)
    (hlen : i + am.tail.length ≤ bytes.length) (h15 : i + am.tail.length ≤ 15) :
    (Fetch_Address_Bytes (BitVec.add s.RIP (BitVec.ofNat 64 i)) am.mod am.rm).run
        (afterFetches s k) =
      (.ok (BitVec.add s.RIP (BitVec.ofNat 64 (i + am.tail.length))),
        afterFetches s (k + am.tail.length)) := by
  -- The displacement starts after zero or one SIB bytes.
  have finish (j n : Nat) (hj : am.tail.length = j + n) :
      (do
        let ip := BitVec.add s.RIP (BitVec.ofNat 64 (i + j))
        Fetch_Bytes ip n
        liftM (Std.Bits.Add_int (n := 64) ip n) :
          Runtime.SpecM Exception (X86.State σ) (BitVec 64)).run (afterFetches s (k + j)) =
        (.ok (BitVec.add s.RIP (BitVec.ofNat 64 (i + am.tail.length))),
          afterFetches s (k + am.tail.length)) := by
    rw [specM_bind_run _ _ (fetchBytes_run s (k + j) h hc hlow (i + j) n (by omega) (by omega)),
      add_int_nat, ← BitVec.add_eq, add_ofNat_add, Nat.add_assoc, Nat.add_assoc, hj]
  have low (b : BitVec 8) : Runtime.sliceInclusive b 2 0 = b.extractLsb' 0 3 := rfl
  unfold Fetch_Address_Bytes
  simp only [HOr.hOr, OrOp.or, strictOr, HAnd.hAnd, AndOp.and, strictAnd, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, low]
  split
  · rename_i h4
    have hpos : 0 < am.tail.length := by
      cases am with
      | base b d => exact (hv.1 h4).elim
      | rip => simp [AddrMode.rm] at h4
      | _ => simp [AddrMode.tail]
    have hi : i < bytes.length := by omega
    have hb : some bytes[i] = am.tail[0]? := (List.getElem?_eq_getElem hi).symm.trans (htail 0 hpos)
    have hd : (if am.mod = 0 ∧ bytes[i].toBitVec.extractLsb' 0 3 = 5 then (4 : Int)
        else if am.mod = 1 then 1 else if am.mod = 2 ∨ am.rm = 5 then 4 else 0) =
        ↑(am.tail.length - 1) := by
      cases am with
      | base b d => exact (hv.1 h4).elim
      | rip => simp [AddrMode.rm] at h4
      | sib b ix sc d =>
        have hsb := Option.some.inj hb
        rw [hsb, sibByte_toBitVec, append_lo]
        cases d with
        | none =>
          simp [AddrMode.mod, AddrMode.rm, AddrMode.tail, Disp.mod, Disp.bytes]
          exact hv.2 rfl
        | d8 => rfl
        | d32 => rfl
      | abs ix sc v =>
        have hsb := Option.some.inj hb
        rw [hsb, sibByte_toBitVec, append_lo]
        rfl
    have inc := add_int_nat (BitVec.add s.RIP (BitVec.ofNat 64 i)) 1 (afterFetches s (k + 1))
    rw [show ((1 : Nat) : Int) = 1 by rfl, ← BitVec.add_eq, add_ofNat_add] at inc
    rw [specM_bind_run _ _ (memFetch_run_of_bytesAt s k h hc hlow i hi (by omega)),
      specM_bind_run _ _ inc]
    split
    · rename_i hs
      rw [ite_eq_left hs] at hd
      rw [hd]
      exact finish 1 _ (by omega)
    · rename_i hs
      rw [ite_eq_right hs] at hd
      rw [hd]
      exact finish 1 _ (by omega)
  · rename_i h4
    have hd : (if am.mod = 1 then (1 : Int) else if am.mod = 2 ∨ am.rm = 5 then 4 else 0) =
        ↑am.tail.length := by
      cases am with
      | base b d =>
        cases d with
        | none =>
          simp [AddrMode.mod, AddrMode.rm, AddrMode.tail, Disp.mod, Disp.bytes]
          exact hv.2 rfl
        | d8 => rfl
        | d32 => rfl
      | rip => rfl
      | _ => exact (h4 rfl).elim
    rw [hd]
    exact finish 0 _ (Nat.zero_add _).symm

end Fetch
end X86Proofs
