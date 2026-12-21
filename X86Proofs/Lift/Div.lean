import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Eval
import X86Proofs.Instructions.Div.Operation
import X86Proofs.Instructions.Idiv.Operation

/-!
# `div` and `idiv` in the lifted IR

The library's step theorems of `div` and `idiv` (`div_r64_effect_step`, `div_m64_effect_step`, …,
for any memory) take as precondition the form's own (RIP alone, or the load of the memory operand,
`LoadPre`, `DataLoadPre`) and that the step completes: the divisor is not zero and the quotient
fits (`DivDefined`, `IdivDefined` of the dividend `RDX:RAX`, `AX` at 8 bits, and the divisor),
else the machine raises a divide error (#DE). No analysis of the code can decide that, so the
lifted IR checks it: the instruction's `exec` is guarded by both (`DivPre pre ok`, with `ok` the
side condition as the step theorem states it), and a block that would divide by zero, or whose
quotient would not fit, is stuck, as one whose load would fault is. Whoever proves an execution
discharges it, like any guard; the machine's simulation of the VM asks nothing of a stuck block.
BSF behind an ignored `F3` (`F3 0F BC`, TZCNT on a processor with BMI1) is lifted under the same
guard, its side condition that the source is not zero (`BsfDefined`).

- **The precondition** (`DivPre pre ok`) is the step theorem's own, `fun s => pre s ∧ ok s`
  (definitionally), so the step theorem gives the instruction's run as it is.
- **Carried over** from the instruction state (`DivPre.of_stateOf`): `pre` as its own lemma does
  (`pre_rip`, `LoadPre.of_addr`, `DataLoadPre.of_addr`), `ok` since it reads only the effect's
  registers and memory, which the instruction state has (`lift_reads`, a memory operand's address
  unfolded into its registers).
- **Step equation** (`Op.eval_exec_divPre`, `@[cfg_eval ↓]`): stuck unless `ok` holds at the
  instruction state, else the `exec` of `pre`, whose own exec lemma (`<effect>_exec`) then
  applies; `cfg_eval` states the guard on the block's values, its reads of the instruction state
  as it reads registers and memory there
  (`Operand.read_reg_stateOf_get`, `Operand.read_mem_stateOf_load`):
  `DivDefined (rdx ++ rax) rcx`, `DivDefined (rdx ++ rax) (memLoad mem rbx 64) ∧ LoadOk mem rbx 8`.
  The outputs are the library's (`(divResult (rdx ++ rax) rcx).fst` to RAX, `.snd` to RDX).
-/

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

variable {σ : Type} [PhysicalMemory σ]

/-- The precondition `pre` of a `div` or `idiv` (RIP alone, or the load of its memory operand)
with the side condition `ok` its step completes under (`DivDefined`, `IdivDefined` of its dividend
and divisor: no divide error); also of BSF behind an ignored `F3`, whose side condition is its
source not zero (`BsfDefined`: there BSF and TZCNT agree). It is the step theorem's precondition
`fun s => pre s ∧ ok s`; the lifted IR's guard checks both. -/
def DivPre (pre ok : X86.State σ → Prop) (s : X86.State σ) : Prop :=
  pre s ∧ ok s

/-- `DivPre` carried over from the instruction state: its precondition by `pre`'s own carry-over
`hpre`, its side condition since it reads at the instruction state what it reads at the machine
state (`lift_reads`). -/
theorem DivPre.of_stateOf {p : BitVec 64} {L : List Reg} {pre ok : X86.State σ → Prop}
    (hpre : ∀ s : X86.State σ, s.RIP = p → pre (stateOf p (entriesOf L s) s.external) → pre s)
    (hok : ∀ s : X86.State σ, ok (stateOf p (entriesOf L s) s.external) = ok s) :
    ∀ s : X86.State σ, s.RIP = p → DivPre pre ok (stateOf p (entriesOf L s) s.external) →
      DivPre pre ok s :=
  fun s hrip h => ⟨hpre s hrip h.1, hok s ▸ h.2⟩

/-! ### Step equations -/

/-- A register read of an instruction state, as `cfg_eval` reads registers there (`Reg.read`,
`read_stateOf_cons`): the side condition reads its operands as the step theorem states it. -/
@[cfg_eval] theorem Operand.read_reg_stateOf_get (p : BitVec 64) (entries : List (Reg × Value))
    (mem : σ) (r : BitVec 5) (n : Nat) :
    (Operand.reg r : Operand n).read (stateOf p entries mem) =
      ((Reg.gpr r).read (stateOf p entries mem)).get n :=
  Operand.read_reg_get _ r n

/-- A memory read of an instruction state is one of its memory (a memory operand's, in the side
condition). -/
@[cfg_eval] theorem Operand.read_mem_stateOf_load (p : BitVec 64) (entries : List (Reg × Value))
    (mem : σ) (a : BitVec 64) (n : Nat) :
    (Operand.mem a : Operand n).read (stateOf p entries mem) = memLoad mem a n := by
  rw [Operand.read_mem_external, stateOf_external]

variable {code : CodeMap} {p : BitVec 64} {e : RamState → Effect} {R : List Reg}
  {args : Values Value R.length} {mem : Ram}

/-- The `exec` of a `div` or `idiv` (`DivPre`): stuck unless its side condition holds at the
instruction state, else the `exec` of its own precondition. Before the operation is visited (`↓`),
so that the precondition's own exec lemma sees it as the block writes it. -/
@[cfg_eval ↓] theorem Op.eval_exec_divPre {pre ok : RamState → Prop} [DecidablePred ok] :
    Op.eval code (.exec p (DivPre pre ok) e R) args mem =
      if ok (Op.state p R args mem) then Op.eval code (.exec p pre e R) args mem
      else none := by
  by_cases h : ok (Op.state p R args mem)
  · have hg : Guard code (DivPre pre ok) e (Op.state p R args mem) mem ↔
        Guard code pre e (Op.state p R args mem) mem :=
      ⟨fun ⟨⟨hp, _⟩, ha⟩ => ⟨hp, ha⟩, fun ⟨hp, ha⟩ => ⟨⟨hp, h⟩, ha⟩⟩
    simp only [h, ↓reduceIte, Op.eval_exec]
    by_cases hp : Guard code pre e (Op.state p R args mem) mem
    · simp only [hp, hg.mpr hp, ↓reduceIte]
    · simp only [hp, mt hg.mp hp, ↓reduceIte]
  · have hg : ¬ Guard code (DivPre pre ok) e (Op.state p R args mem) mem := fun hg => h hg.1.2
    simp only [h, ↓reduceIte, Op.eval_exec, hg]

end X86Proofs.Lift
