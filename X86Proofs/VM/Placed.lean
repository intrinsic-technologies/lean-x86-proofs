import X86Proofs.VM.Reach
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Call.Triple

/-!
# A function's certificate at any placement

A lifted function names instruction indices and symbols, never addresses (`VM/Func.lean`): its
blocks (`b<k> π`) and step equations (`b<k>_eval π`) hold at every placement `π`. Its lockstep
(`FuncInstrs`) is generated at the image's placement (`place_<F>`), whose side conditions the
kernel decides on literal addresses. For a *self-contained* function (no relocation, no link, no
symbol named: its bytes are the same wherever it is placed) `tools/lift` can instead write the
lockstep once for every placement (`FnEmitter.generic`), `funcInstrs π ctx cm hbelow hplaced`, and
instantiate it at each placement whose code holds the bytes: both copies of a function a binary
has twice, or a library's function in every binary that links it. What such a
certificate asks of the placement:

- `FuncCode.Placed π cm`: the function's bytes are in the code map at `π.base`, from which each
  block's bytes are (`FuncCode.Placed.block_bytes`, the block's slice of the code by `rfl`), in
  place of a comparison with the image's section;
- `Placement.Below π fc`: the code ends below 4 GiB, so that a branch's target inside the function
  is (`Placement.branch_lt`), as the bare machine's branch steps ask (`jmp_rel8_effect_step`'s
  `htarget`, `jcc_rel8_effect_step`'s precondition).

Every address equation is one on the code's literal offsets, decided by the kernel whatever the
base: `Placement.add_eq_pc` (`VM/Reach.lean`), `Placement.branch_eq_pc`,
`Placement.branch_eq_blockAddr`, and `jccEffect_rip_eq` for a conditional branch's two targets.
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

/-- Code `fc` placed at `π` ends below 4 GiB, as the bare machine's addresses are:
an address inside it is. -/
def Placement.Below (π : Placement) (fc : FuncCode) : Prop :=
  π.base.toNat + fc.bytes.length ≤ 2 ^ 32

/-- Decided on a literal placement and code (`below_<F>`, `decide +kernel`). -/
instance (π : Placement) (fc : FuncCode) : Decidable (π.Below fc) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- The target of a relative branch at instruction `j`, of `len` bytes and displacement `off`, is
instruction `j'`'s address when the offsets say so (closed: `by decide` on literals). -/
theorem Placement.branch_eq_pc (π : Placement) (fc : FuncCode) {j j' len : Nat}
    {off : BitVec 64}
    (h : BitVec.ofNat 64 (fc.offsets.get j) + BitVec.ofNat 64 len + off =
      BitVec.ofNat 64 (fc.offsets.get j')) :
    branchTarget (π.pc fc j) len off = π.pc fc j' := by
  simp only [branchTarget, Placement.pc, ← h, BitVec.add_assoc]

/-- The base plus an offset inside code placed below 4 GiB is below 4 GiB. -/
theorem Placement.Below.lt {π : Placement} {fc : FuncCode} (hb : π.Below fc) {c : BitVec 64}
    (h : c.toNat < fc.bytes.length) : (π.base + c).toNat < 2 ^ 32 := by
  unfold Placement.Below at hb
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

/-- A relative branch's target inside code placed below 4 GiB is below 4 GiB, when the offsets
say it is inside (closed: `by decide` on literals). -/
theorem Placement.branch_lt {π : Placement} {fc : FuncCode} (hb : π.Below fc) {j len : Nat}
    {off : BitVec 64}
    (h : (BitVec.ofNat 64 (fc.offsets.get j) + BitVec.ofNat 64 len + off).toNat <
      fc.bytes.length) :
    (branchTarget (π.pc fc j) len off).toNat < 2 ^ 32 := by
  have e : branchTarget (π.pc fc j) len off =
      π.base + (BitVec.ofNat 64 (fc.offsets.get j) + BitVec.ofNat 64 len + off) := by
    simp only [branchTarget, Placement.pc, BitVec.add_assoc]
  rw [e]
  exact hb.lt h

/-- A conditional branch's next RIP is `taken` or `fall` as its condition holds, when its target is
`taken` and its fall-through `fall`. -/
theorem jccEffect_rip_eq {σ : Type} {p : BitVec 64} {len : Nat} {cc : BitVec 4}
    {off taken fall : BitVec 64} (ht : branchTarget p len off = taken)
    (hf : p + BitVec.ofNat 64 len = fall) (s : X86.State σ) :
    (jccEffect p len cc off s).rip =
      if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) then taken else fall := by
  subst ht hf
  rfl

/-- A call's step with the return address it pushes as the next instruction's: the step theorems
state it as the call's address plus its length (`call_r64_effect_step`), the block as `π.pc code
(j + 1)`, equal by the offsets (`Placement.add_eq_pc`). -/
theorem call_step_ret [Bindings] {pre : RamState → Prop} {code : CodeMap}
    {target : RamState → BitVec 64} {a b : BitVec 64}
    (hs : StepEffect pre code (callEffect target a)) (h : a = b) :
    StepEffect pre code (callEffect target b) :=
  h ▸ hs

/-! ### Block addresses

The three lemmas that read `Placement.blockAddr`'s definition (`π.pc fc (fc.firsts.get b)`, the
block's first instruction read from the balanced table `FuncCode.firsts`):
the rest of the module is about instruction addresses (`π.pc`) alone, so a change to how a
block's first instruction is found changes these only. -/

/-- A relative branch's target is block `b`'s address when the offsets say so. -/
theorem Placement.branch_eq_blockAddr (π : Placement) (fc : FuncCode) {j b len : Nat}
    {off : BitVec 64}
    (h : BitVec.ofNat 64 (fc.offsets.get j) + BitVec.ofNat 64 len + off =
      BitVec.ofNat 64 (fc.offsets.get (fc.firsts.get b))) :
    branchTarget (π.pc fc j) len off = π.blockAddr fc b :=
  π.branch_eq_pc fc h

/-- The address of instruction `j` plus `d` is block `b`'s when the offsets say so. -/
theorem Placement.add_eq_blockAddr (π : Placement) (fc : FuncCode) {j b : Nat} {d : BitVec 64}
    (h : BitVec.ofNat 64 (fc.offsets.get j) + d =
      BitVec.ofNat 64 (fc.offsets.get (fc.firsts.get b))) :
    π.pc fc j + d = π.blockAddr fc b :=
  π.add_eq_pc fc h

/-- The bytes of block `b` of placed code: the bytes the filled code has from the block's first
instruction on are in the code map at the block's address (`bytes` the block's slice of the
function's code, by `rfl` on literals when it has no relocation, `fc.fill π` being its bytes). -/
theorem FuncCode.Placed.block_bytes {fc : FuncCode} {π : Placement} {code : CodeMap}
    (h : fc.Placed π code) {b : Nat} {bytes : List UInt8}
    (hb : ((fc.fill π).drop (fc.offsets.get (fc.firsts.get b))).take bytes.length = bytes) :
    ∀ x ∈ codeRange (π.blockAddr fc b) bytes, x ∈ code :=
  h.instr_bytes hb

end X86Proofs.VM
