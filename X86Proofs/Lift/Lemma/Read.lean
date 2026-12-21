import X86Proofs.Lift.Lemma.Reg
import X86Proofs.Program.ReadWrite.Stack
import X86Proofs.Instructions.Call.Form

/-!
# Reads as reads of the lifted IR's registers

The normal form in which an instruction effect's reads are compared at the machine state and at
an instruction state (`ReadsOnly`, `Lift/Footprint.lean`): every operand read becomes a read of a
lifted register at a width (`Operand.read_reg_get`, `Operand.read_xmm_get`, …; a byte register
without REX its register's low byte or bits 8–15, `Operand.read_byteReg_get`), the status flags
the six flag registers (`ofRFLAGS_eq_regs`), the stack pointer register 4 (`stackPtr_get`), a
segment's base its base register (`segBase_read_get`, `SegReg.baseReg`). A
register among an instruction state's entries then reads its value at the machine state
(`read_stateOf_entriesOf`, `read_reg_stateOf`), memory is the machine's (`stateOf_external`,
`read_mem_stateOf`), and so is a memory operand's address when the entries have its registers
(`addr_stateOf`, and `addr_stateOf_append`, `addr_stateOf_addrRegs` when they
end with them).
-/

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs

variable {σ : Type} [PhysicalMemory σ]

theorem Operand.read_reg_get (t : X86.State σ) (r : BitVec 5) (n : Nat) :
    (Operand.reg r : Operand n).read t = ((Reg.gpr r).read t).get n := by
  simp [Reg.read, Value.get, Operand.read]

/-- A byte register as an instruction without a REX prefix numbers it (`Operand.byteReg`: AL–BL,
AH–BH) is the low byte or bits 8–15 of its register `byteRegGpr r`. -/
theorem Operand.read_byteReg_get (t : X86.State σ) (r : BitVec 3) :
    (Operand.byteReg r).read t =
      if r.toNat < 4 then ((Reg.gpr (byteRegGpr r)).read t).get 8
      else (((Reg.gpr (byteRegGpr r)).read t).get 64).extractLsb' 8 8 := by
  rw [Operand.read_byteReg]
  split <;> simp [Reg.read, Value.get, Operand.read]

theorem Operand.read_xmm_get (t : X86.State σ) (r : BitVec 5) {n : Nat} (hn : n ≤ 128) :
    (Operand.xmm r : Operand n).read t = ((Reg.xmm r).read t).get n := by
  simp [Reg.read, Value.get, Operand.read, BitVec.setWidth_setWidth_of_le _ hn]

theorem Operand.read_df_get (t : X86.State σ) :
    (Operand.df : Operand 1).read t = ((Reg.df).read t).get 1 := by
  simp [Reg.read, Value.get]

theorem Operand.read_mxcsr_get (t : X86.State σ) :
    (Operand.mxcsr : Operand 32).read t = ((Reg.mxcsr).read t).get 32 := by
  simp [Reg.read, Value.get]

/-- The base of a segment register is its base register's value (`SegReg.baseReg`). -/
theorem segBase_read_get (t : X86.State σ) (seg : SegReg) :
    segBase (seg.read t) = (seg.baseReg.read t).get 64 := by
  cases seg <;> simp [Reg.read, Value.get, SegReg.baseReg, SegReg.select, PrefixSegments.ofState]

theorem stackPtr_get (t : X86.State σ) : stackPtr t = ((Reg.gpr 4).read t).get 64 := by
  simp [Reg.read, Value.get, stackPtr]

theorem ofRFLAGS_eq_regs (t : X86.State σ) :
    StatusFlags.ofRFLAGS t.RFLAGS =
      ⟨((Reg.flag .CF).read t).truth, ((Reg.flag .PF).read t).truth,
        ((Reg.flag .AF).read t).truth, ((Reg.flag .ZF).read t).truth,
        ((Reg.flag .SF).read t).truth, ((Reg.flag .OF).read t).truth⟩ := by
  simp [Reg.read, StatusFlags.get]

theorem Operand.read_mem_external (t : X86.State σ) (a : BitVec 64) (n : Nat) :
    (Operand.mem a : Operand n).read t = memLoad t.external a n := rfl

/-- A general-purpose register among an instruction state's entries reads at any width as at the
machine state. -/
theorem read_reg_stateOf {p : BitVec 64} {L : List Reg} {r : BitVec 5} {n : Nat} {mem : σ}
    (s : X86.State σ) (h : Reg.gpr r ∈ L) :
    (Operand.reg r : Operand n).read (stateOf p (entriesOf L s) mem) =
      (Operand.reg r : Operand n).read s := by
  rw [Operand.read_reg_get, Operand.read_reg_get, read_stateOf_entriesOf s h]

/-- Memory reads at an instruction state with the machine's memory as at the machine state. -/
theorem read_mem_stateOf {p : BitVec 64} {L : List Reg} {n : Nat} (s : X86.State σ)
    (a : BitVec 64) :
    (Operand.mem a : Operand n).read (stateOf p (entriesOf L s) s.external) =
      (Operand.mem a : Operand n).read s := by
  rw [Operand.read_mem_external, Operand.read_mem_external, stateOf_external]

/-! ### Memory operands' addresses -/

/-- The registers of an address are general-purpose registers 0–15, each at its own position. -/
theorem isTracked_of_mem_addrRegs {am : AddrMode} {r : Reg}
    (h : r ∈ addrRegs am) : r.isTracked = true := by
  have hb : ∀ b : BitVec 4, (Reg.gpr (b.setWidth 5)).isTracked = true := by decide
  cases am with
  | base b d => simp_all [addrRegs]
  | sib b i sc d => cases i <;> simp only [addrRegs, List.mem_cons, List.not_mem_nil,
      or_false] at h <;> rcases h with rfl | rfl <;> simp_all
  | rip d => simp [addrRegs] at h
  | abs i sc d => cases i <;> simp_all [addrRegs]

theorem addrRegs_any_isFlag (am : AddrMode) :
    (addrRegs am).any Reg.isFlag = false := by
  cases am with
  | sib b i sc d => cases i <;> rfl
  | abs i sc d => cases i <;> rfl
  | _ => rfl

theorem mem_of_addrRegsIn {am : AddrMode} {R : List Reg}
    (h : addrRegsIn am R = true) {r : Reg} (hr : r ∈ addrRegs am) : r ∈ R := by
  simp only [addrRegsIn, List.all_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨r', hr', htr, hi⟩ := h r hr
  rwa [← Reg.ofIndex_index (isTracked_of_mem_addrRegs hr), ← Nat.eq_of_beq_eq_true hi,
    Reg.ofIndex_index htr]

/-- A memory operand's address at an instruction state whose entries have its registers is the
address at the machine state. -/
theorem addr_stateOf (am : AddrMode) {p : BitVec 64} {mem : σ}
    {R : List Reg} (s : X86.State σ) (h : ∀ r ∈ addrRegs am, r ∈ R) (q : BitVec 64) :
    am.addr (stateOf p (entriesOf R s) mem) q = am.addr s q := by
  have hr : ∀ r ∈ addrRegs am, r.read (stateOf p (entriesOf R s) mem) = r.read s :=
    fun r hr => read_stateOf_entriesOf s (h r hr)
  cases am with
  | base b d =>
    simp only [AddrMode.addr, AddrMode.reg64, Operand.read_reg_get]
    rw [hr _ (by simp [addrRegs])]
  | sib b i sc d =>
    cases i <;> simp only [AddrMode.addr, AddrMode.reg64, Operand.read_reg_get]
    · rw [hr _ (by simp [addrRegs])]
    · rw [hr _ (by simp [addrRegs]), hr (.gpr _) (by simp [addrRegs])]
  | rip d => rfl
  | abs i sc d =>
    cases i <;> simp only [AddrMode.addr, AddrMode.reg64, Operand.read_reg_get]
    rw [hr _ (by simp [addrRegs])]

theorem addr_stateOf_append (am : AddrMode) {p : BitVec 64} {mem : σ}
    (L : List Reg) (s : X86.State σ) (q : BitVec 64) :
    am.addr (stateOf p (entriesOf (L ++ addrRegs am) s) mem) q = am.addr s q :=
  addr_stateOf am s (fun _ h => List.mem_append_right _ h) q

theorem addr_stateOf_addrRegs (am : AddrMode) {p : BitVec 64} {mem : σ}
    (s : X86.State σ) (q : BitVec 64) :
    am.addr (stateOf p (entriesOf (addrRegs am) s) mem) q = am.addr s q :=
  addr_stateOf am s (fun _ h => h) q

/-! ### All ones

`or r, -1` sets its register to all ones whatever it held (`x ||| -1 = -1`): with these and
`BitVec.or_allOnes`, the lifter's `<effect>_ones_footprint` reads nothing and its value lemmas are
constants. -/

theorem _root_.BitVec.signExtend_allOnes_of_pos {n : Nat} (hn : 0 < n) (w : Nat) :
    (BitVec.allOnes n).signExtend w = BitVec.allOnes w := by
  ext i hi
  simp [BitVec.getElem_signExtend, BitVec.msb_allOnes hn]

theorem _root_.BitVec.signExtend_0xff (w : Nat) :
    (0xff : BitVec 8).signExtend w = BitVec.allOnes w := by
  rw [show (0xff : BitVec 8) = BitVec.allOnes 8 by decide,
    BitVec.signExtend_allOnes_of_pos (by decide)]

theorem _root_.BitVec.signExtend_0xffffffff (w : Nat) :
    (0xffffffff : BitVec 32).signExtend w = BitVec.allOnes w := by
  rw [show (0xffffffff : BitVec 32) = BitVec.allOnes 32 by decide,
    BitVec.signExtend_allOnes_of_pos (by decide)]

end X86Proofs.Lift
