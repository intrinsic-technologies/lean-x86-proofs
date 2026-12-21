import X86Proofs.Program.Compose

/-!
# The lifted IR's registers and values

The lifted IR is an SSA program whose block arguments are the
machine's registers. It tracks every register an instruction effect of the library reads or writes
(`Effect`, `Component`):

| `Reg` | Index | Width | Read as |
|---|---|---|---|
| `gpr r` (0–15) | `r` | 64 | `Operand.reg r` |
| `flag f` (CF, PF, AF, ZF, SF, OF) | 16–21 | 1 | `StatusFlags.ofRFLAGS` |
| `df` | 22 | 1 | `Operand.df` |
| `xmm r` (0–15) | 23–38 | 128 | `Operand.xmm r` |
| `mxcsr` | 39 | 32 | `Operand.mxcsr` |
| `fpr r` (0–7) | 40–47 | 80 | `Operand.fpr r` |
| `fsw`, `fcc`, `ftw`, `fcw` | 48–51 | 16, 4, 16, 16 | `Operand.fsw`, `Operand.fcc 0xF`, … |
| `fpuPtr` | 52 | 171 | `Operand.fpuPtr` |
| `fsBase`, `gsBase` | 53, 54 | 64 | `segBase s.FS`, `segBase s.GS` |

`Reg.ofIndex` and `Reg.index` convert between registers and positions in a block's 55 arguments,
and `Reg.positions` gives a component's positions; a register is tracked (`Reg.isTracked`) if it
has a position (a general-purpose or XMM register above 15 does not). Each status flag is a
register of its own, so a block can keep the flags it needs defined and leave the others, as the
instructions do. A memory operand's address (`AddrMode`) reads its base and index registers
(`addrRegs`).

A `Value` is a bit vector of any width. `Reg.read r s` is register `r`'s value in `s`, and
`Reg.write r v s` writes it with the library's `Operand.write`. An instruction's operation evaluates
the instruction's effect at `stateOf p entries mem` (`Lift/IR.lean`): lean-x86's default state with
RIP `p`, memory `mem` and the registers `entries` written, so that the effect sees exactly the
values the operation's operands hold. `EffectPart` says which part of the effect an operation
returns: the value it writes to a register, a status flag, or its next RIP.

The bases of FS and GS are registers so that an operand with a segment override (`mov rax, fs:[0]`,
musl's read of its thread pointer; a stack protector's `fs:0x28`) can be lifted: the IR's
instruction state then holds the base the effect reads, and its guard reads the operand's address
from the lifted registers. No instruction effect writes a base, so no operation outputs one, and a
block passes them along unchanged. Writing a base installs `nullSegmentWithBase` (the segment
`arch_prctl` leaves), whose base reads back (`segBase_nullSegmentWithBase`); nothing else of the
segment is read. Each register is a component of the state (`Reg.component`, total: what
`AgreesExcept` keeps and what an effect's writes name), and no existing component can stand for a
base: RIP and memory are not registers' components (`Reg.component_ne_rip`, `Reg.component_isMem`),
and a register's or an x87 component is one that writes name (`Reg.ofWrite?_of_component`). So the
bases are components of their own (`Component.fsBase`, `.gsBase`): they agree when the bases are
equal, which `AgreesExcept` always gives (`fixedPart` keeps FS and GS), and no effect lists them, as
no instruction writes them.
-/

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs

variable {σ : Type} [PhysicalMemory σ]

/-- A value of the lifted IR: `bits`, of width `width`. -/
structure Value where
  width : Nat
  bits : BitVec width
  deriving DecidableEq

namespace Value

/-- The value's bits at width `n` (zero-extended or truncated). -/
def get (n : Nat) (v : Value) : BitVec n := v.bits.setWidth n

/-- A Boolean as a 1-bit value. -/
def ofBool (b : Bool) : Value := ⟨1, BitVec.ofBool b⟩

/-- A value is true when it is not zero. -/
def truth (v : Value) : Bool := v.bits != 0

/-- A 64-bit value's 64 bits. -/
theorem get_mk64 (x : BitVec 64) : (⟨64, x⟩ : Value).get 64 = x := by
  simp [Value.get]

end Value

/-- A register of the lifted IR. -/
inductive Reg where
  | gpr (r : BitVec 5)
  | flag (f : StatusFlag)
  | df
  | xmm (r : BitVec 5)
  | mxcsr
  | fpr (r : BitVec 3)
  | fsw
  | fcc
  | ftw
  | fcw
  | fpuPtr
  | fsBase
  | gsBase
  deriving DecidableEq

namespace Reg

/-- How many registers the lifted IR tracks: a block's arguments. -/
abbrev count : Nat := 55

/-- The register's width. -/
def width : Reg → Nat
  | .gpr _ => 64
  | .flag _ => 1
  | .df => 1
  | .xmm _ => 128
  | .mxcsr => 32
  | .fpr _ => 80
  | .fsw => 16
  | .fcc => 4
  | .ftw => 16
  | .fcw => 16
  | .fpuPtr => 171
  | .fsBase => 64
  | .gsBase => 64

/-- The register's value in `s`. -/
def read (r : Reg) (s : X86.State σ) : Value :=
  match r with
  | .gpr r => ⟨64, (Operand.reg r : Operand 64).read s⟩
  | .flag f => .ofBool ((StatusFlags.ofRFLAGS s.RFLAGS).get f)
  | .df => ⟨1, (Operand.df : Operand 1).read s⟩
  | .xmm r => ⟨128, (Operand.xmm r : Operand 128).read s⟩
  | .mxcsr => ⟨32, (Operand.mxcsr : Operand 32).read s⟩
  | .fpr r => ⟨80, (Operand.fpr r : Operand 80).read s⟩
  | .fsw => ⟨16, (Operand.fsw : Operand 16).read s⟩
  | .fcc => ⟨4, (Operand.fcc 0xF : Operand 4).read s⟩
  | .ftw => ⟨16, (Operand.ftw : Operand 16).read s⟩
  | .fcw => ⟨16, (Operand.fcw : Operand 16).read s⟩
  | .fpuPtr => ⟨171, (Operand.fpuPtr : Operand 171).read s⟩
  | .fsBase => ⟨64, segBase s.FS⟩
  | .gsBase => ⟨64, segBase s.GS⟩

/-- `s` with register `r` set to `v` (at the register's width). -/
def write (r : Reg) (v : Value) (s : X86.State σ) : X86.State σ :=
  match r with
  | .gpr r => (Operand.reg r : Operand 64).write s (v.get 64)
  | .flag f =>
      { s with RFLAGS := ((StatusFlags.ofRFLAGS s.RFLAGS).set f v.truth).store s.RFLAGS }
  | .df => (Operand.df : Operand 1).write s (v.get 1)
  | .xmm r => (Operand.xmm r : Operand 128).write s (v.get 128)
  | .mxcsr => (Operand.mxcsr : Operand 32).write s (v.get 32)
  | .fpr r => (Operand.fpr r : Operand 80).write s (v.get 80)
  | .fsw => (Operand.fsw : Operand 16).write s (v.get 16)
  | .fcc => (Operand.fcc 0xF : Operand 4).write s (v.get 4)
  | .ftw => (Operand.ftw : Operand 16).write s (v.get 16)
  | .fcw => (Operand.fcw : Operand 16).write s (v.get 16)
  | .fpuPtr => (Operand.fpuPtr : Operand 171).write s (v.get 171)
  | .fsBase => { s with FS := nullSegmentWithBase (v.get 64) }
  | .gsBase => { s with GS := nullSegmentWithBase (v.get 64) }

/-- The register's position among a block's arguments (meaningful for a tracked register). -/
def index : Reg → Nat
  | .gpr r => r.toNat
  | .flag f => 16 + f.index
  | .df => 22
  | .xmm r => 23 + r.toNat
  | .mxcsr => 39
  | .fpr r => 40 + r.toNat
  | .fsw => 48
  | .fcc => 49
  | .ftw => 50
  | .fcw => 51
  | .fpuPtr => 52
  | .fsBase => 53
  | .gsBase => 54

/-- The register at position `i` of a block's arguments. -/
def ofIndex (i : Nat) : Reg :=
  if i < 16 then .gpr (BitVec.ofNat 5 i)
  else if i < 22 then .flag (StatusFlag.ofIndex (i - 16))
  else if i = 22 then .df
  else if i < 39 then .xmm (BitVec.ofNat 5 (i - 23))
  else if i = 39 then .mxcsr
  else if i < 48 then .fpr (BitVec.ofNat 3 (i - 40))
  else if i = 48 then .fsw
  else if i = 49 then .fcc
  else if i = 50 then .ftw
  else if i = 51 then .fcw
  else if i = 52 then .fpuPtr
  else if i = 53 then .fsBase
  else .gsBase

/-- The register has a position among a block's arguments (`Reg.ofIndex_index`), decided with
`Nat` comparisons alone. -/
def isTracked : Reg → Bool
  | .gpr r => r.toNat.blt 16
  | .xmm r => r.toNat.blt 16
  | _ => true

/-- A tracked register's position is below `Reg.count`. -/
theorem index_lt_count {r : Reg} (h : r.isTracked = true) : r.index < count := by
  cases r with
  | gpr r => exact Nat.lt_trans (Nat.le_of_ble_eq_true h) (by decide)
  | flag f => cases f <;> decide
  | xmm r =>
    have hr : r.toNat < 16 := Nat.le_of_ble_eq_true h
    simp only [index, count]; omega
  | fpr r =>
    have hr : r.toNat < 8 := r.isLt
    simp only [index, count]; omega
  | _ => decide

/-- The block-argument slot of a register-map position `i`: `i` itself for full-width positions
(`i < count`), and `i - count` (the GPR number) for low-8-bit GPR positions (`count ≤ i < count + 16`). -/
def slotIndex (i : Nat) : Nat :=
  if i < count then i else i - count

/-- Every valid register-map position (`i < count + 16`) maps to a block-argument slot below `count`. -/
theorem slotIndex_lt {i : Nat} (h : i < count + 16) : slotIndex i < count := by
  simp only [slotIndex, count] at h ⊢
  split <;> omega

/-- A register-map position `i` matches value `v` at state `t`: exact full-width equality for
positions below `count`, and low-8-bit equality for GPR `i - count` at positions `count .. count + 15`. -/
def slotMatches (i : Nat) (v : Value) (t : X86.State σ) : Prop :=
  if i < count then v = (ofIndex i).read t
  else v.get 8 = ((Operand.reg (BitVec.ofNat 5 (i - count)) : Operand 64).read t).setWidth 8

theorem slotMatches_of_lt {i : Nat} (h : i < count) {v : Value} {t : X86.State σ} :
    slotMatches i v t ↔ v = (ofIndex i).read t := by
  simp [slotMatches, h]

theorem slotMatches_of_read_eq {i : Nat} {v : Value} {t u : X86.State σ}
    (h : slotMatches i v t) (heq : ∀ r : Reg, r.read u = r.read t) : slotMatches i v u := by
  by_cases hi : i < count
  · simp only [slotMatches, hi, ↓reduceIte] at h ⊢
    exact h.trans (heq (ofIndex i)).symm
  · simp only [slotMatches, hi, ↓reduceIte] at h ⊢
    have hg := heq (.gpr (BitVec.ofNat 5 (i - count)))
    simp only [Reg.read, Value.mk.injEq, heq_eq_eq, true_and] at hg
    rw [hg]
    exact h

theorem slotMatches_low8_of_eq {g : Nat} (hg : g < 16) {v : Value} {t : X86.State σ}
    (h : v = (ofIndex g).read t) : slotMatches (count + g) v t := by
  have hnot : ¬ count + g < count := by omega
  simp only [slotMatches, hnot, ↓reduceIte, Nat.add_sub_cancel_left]
  have hof : ofIndex g = .gpr (BitVec.ofNat 5 g) := by simp [ofIndex, hg]
  rw [hof] at h
  rw [h]
  rfl

/-- The component of the state the register is (`AgreesExcept`, `Effect.components`). -/
def component : Reg → Component
  | .gpr r => .reg r
  | .flag _ => .flags
  | .df => .df
  | .xmm r => .xmm r
  | .mxcsr => .mxcsr
  | .fpr r => .fpr r
  | .fsw => .fsw
  | .fcc => .fcc
  | .ftw => .ftw
  | .fcw => .fcw
  | .fpuPtr => .fpuPtr
  | .fsBase => .fsBase
  | .gsBase => .gsBase

/-- The positions of the registers that are component `c` (`Reg.mem_positions`). A general-purpose
or XMM register above 15 has no position; the number listed for it (another register's position, or
none) only makes the checks that use the list stricter. -/
def positions : Component → List Nat
  | .reg r => [r.toNat]
  | .flags => [16, 17, 18, 19, 20, 21]
  | .df => [22]
  | .xmm r => [23 + r.toNat]
  | .mxcsr => [39]
  | .fpr r => [40 + r.toNat]
  | .fsw => [48]
  | .fcc => [49]
  | .ftw => [50]
  | .fcw => [51]
  | .fpuPtr => [52]
  | .fsBase => [53]
  | .gsBase => [54]
  | .rip | .mem _ _ => []

/-- A status flag. -/
def isFlag : Reg → Bool
  | .flag _ => true
  | _ => false

/-- The six status flags. -/
def flags : List Reg := [.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF]

/-- `rs` reads all six status flags if it reads any (an effect reads them as one `StatusFlags`). -/
def FlagsClosed (rs : List Reg) : Prop := rs.any isFlag = true → ∀ r ∈ flags, r ∈ rs

instance (rs : List Reg) : Decidable (FlagsClosed rs) := inferInstanceAs (Decidable (_ → _))

end Reg

/-- The register that holds the base of segment register `seg` (`Reg.fsBase`, `Reg.gsBase`): an
operand with the segment's override reads it. -/
def _root_.X86Proofs.SegReg.baseReg : SegReg → Reg
  | .fs => .fsBase
  | .gs => .gsBase

/-- The registers a memory operand's address reads (`AddrMode.addr`): its base and its index. -/
def addrRegs : AddrMode → List Reg
  | .base b _ => [.gpr (b.setWidth 5)]
  | .sib b none _ _ => [.gpr (b.setWidth 5)]
  | .sib b (some i) _ _ => [.gpr (b.setWidth 5), .gpr (i.setWidth 5)]
  | .rip _ => []
  | .abs none _ _ => []
  | .abs (some i) _ _ => [.gpr (i.setWidth 5)]

/-- The registers `am`'s address reads are among `R` (decided on literals with `Nat` comparisons
alone, as `Lift/Lockstep.lean`'s side conditions are). -/
def addrRegsIn (am : AddrMode) (R : List Reg) : Bool :=
  (addrRegs am).all fun r => R.any fun r' => r'.isTracked && r'.index.beq r.index

/-- The state an instruction's operation evaluates its effect at: lean-x86's default state with RIP
`p`, memory `mem`, and each register of `entries` set to its value (the first entry of a register
wins). -/
def stateOf (p : BitVec 64) (entries : List (Reg × Value)) (mem : σ) : X86.State σ :=
  haveI : Inhabited σ := ⟨mem⟩
  entries.foldr (fun e t => e.1.write e.2 t)
    { (default : X86.State σ) with RIP := p, external := mem }

/-- The register a write sets and the value the register then holds (`none` for memory, and for
the condition codes, which a write sets only partly). -/
def Reg.ofWrite? (w : Write) : Option (Reg × Value) :=
  match w with
  | ⟨.reg r, v⟩ => some (.gpr r, ⟨64, v.setWidth 64⟩)
  | ⟨.xmm r, v⟩ => some (.xmm r, ⟨128, v.setWidth 128⟩)
  | ⟨.df, v⟩ => some (.df, ⟨1, v.setWidth 1⟩)
  | ⟨.mxcsr, v⟩ => some (.mxcsr, ⟨32, v.setWidth 32⟩)
  | ⟨.fpr r, v⟩ => some (.fpr r, ⟨80, v.setWidth 80⟩)
  | ⟨.fsw, v⟩ => some (.fsw, ⟨16, fswRest (v.setWidth 16)⟩)
  | ⟨.ftw, v⟩ => some (.ftw, ⟨16, v.setWidth 16⟩)
  | ⟨.fcw, v⟩ => some (.fcw, ⟨16, v.setWidth 16⟩)
  | ⟨.fpuPtr, v⟩ => some (.fpuPtr, ⟨171, v.setWidth 171⟩)
  | _ => none

/-- The value `writes` gives register `r`: that of the first write that sets it (`⟨width, 0⟩` if
none does). -/
def writtenValue (r : Reg) (writes : List Write) : Value :=
  (writes.findSome? fun w => match Reg.ofWrite? w with
    | some (r', v) => if r' = r then some v else none
    | none => none).getD ⟨r.width, 0⟩

/-- What an instruction's operation returns: the value its effect writes to a register, the low 8
bits written to a GPR (independent of its upper 56 bits), a status flag after it, or its next RIP. -/
inductive EffectPart where
  | reg (r : Reg)
  | flag (f : StatusFlag)
  | target
  | regLow8 (r : BitVec 5)
  deriving DecidableEq

/-- Output `o` of effect `e` taken at state `t`. A flag the effect leaves undefined reads as
false. A low-byte output shares a GPR argument slot on a block edge. Zero-extend it to the
slot's width, while `Reg.slotMatches` relates only the low byte to the machine. -/
def EffectPart.value (o : EffectPart) (e : Effect) (t : X86.State σ) : Value :=
  match o with
  | .reg r => writtenValue r e.writes
  | .flag f => .ofBool ((e.flag t f).getD false)
  | .target => ⟨64, e.rip⟩
  | .regLow8 r => ⟨64, ((writtenValue (.gpr r) e.writes).get 8).setWidth 64⟩

omit [PhysicalMemory σ] in
theorem EffectPart.get_regLow8 (r : BitVec 5) (e : Effect) (t : X86.State σ) :
    ((EffectPart.regLow8 r).value e t).get 8 = (writtenValue (.gpr r) e.writes).get 8 := by
  simp [EffectPart.value, Value.get]

/-- The registers of `reads` that are not status flags. -/
def Reg.nonFlags (reads : List Reg) : List Reg := reads.filter fun r => !r.isFlag

/-- The registers an instruction's operations read: those of `reads` that are not status flags,
then the flags `F` its effect's parameter reads (ADC's carry-in, CMOVcc's condition: `atFlags`,
`Lift/IR.lean`). Its `exec` operation reads these. -/
def Reg.operands (reads : List Reg) (F : List StatusFlag) : List Reg :=
  Reg.nonFlags reads ++ F.map Reg.flag

/-- The registers an output of an effect that reads `reads`, its parameter the flags `F`, depends
on: the registers it reads, but of the status flags only those of `F` and the output flag itself
(`LocalWith`: the next RIP and the writes read no other status flag, and an output flag reads at
most the same flag besides `F`). A flag the effect sets without reading the flags but `F`
(`FlagFresh`) depends on `Reg.operands reads F` alone (`InstrInsideOn.fresh`). -/
def EffectPart.reads (o : EffectPart) (reads : List Reg) (F : List StatusFlag) : List Reg :=
  match o with
  | .flag f =>
    if reads.any Reg.isFlag then Reg.operands reads F ++ [.flag f] else Reg.operands reads F
  | _ => Reg.operands reads F

/-- A status-flag output. -/
def EffectPart.isFlag : EffectPart → Bool
  | .flag _ => true
  | _ => false

end X86Proofs.Lift
