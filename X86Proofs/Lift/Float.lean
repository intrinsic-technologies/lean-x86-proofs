import Prelude.Execution.CallingConvention
import X86Proofs.Program.ReadWrite.Float
import X86Proofs.Lift.Sse

namespace X86Proofs.Lift

open X86 X86.Machine X86Proofs
open Prelude.Execution.CallingConvention (mxcsrControlBits)

variable {σ : Type}

/-- The System V controls include DAZ, the exception masks, rounding mode and FTZ. -/
theorem mxcsrControlBits_mxOr (mx : BitVec 32) (flags : BitVec 6) :
    mxcsrControlBits (mxOr mx flags) = mxcsrControlBits mx :=
  mxOr_extractLsb'_high mx flags 6 10 (by decide)

/-- An activation with masked exceptions may accumulate any exception flags. -/
theorem mxcsrPre_of_controlBits {entry : BitVec 32} {s : X86.State σ}
    (hm : entry.extractLsb' 7 6 = 63) (hc : mxcsrControlBits s.MXCSR = mxcsrControlBits entry) :
    MxcsrPre s := by
  have masks (mx : BitVec 32) :
      (mxcsrControlBits mx).extractLsb' 1 6 = mx.extractLsb' 7 6 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [mxcsrControlBits, hi, show 1 + i < 10 by omega,
      show 6 + (1 + i) = 7 + i by omega]
  unfold MxcsrPre
  rw [← masks, hc, masks, hm]

/-- A floating-point step needs the operand guard (RIP, or a readable, possibly aligned
memory operand) and the six SIMD exception masks from the thread's own MXCSR. -/
def FpMasked (pre : X86.State σ → Prop) (s : X86.State σ) : Prop :=
  pre s ∧ MxcsrPre s

variable [PhysicalMemory σ]

theorem mxcsr_get (s : X86.State σ) : s.MXCSR = (Reg.mxcsr.read s).get 32 := by
  simpa only [Operand.read_mxcsr, BitVec.setWidth_eq] using Operand.read_mxcsr_get s

theorem Operand.read_xmm32_get (s : X86.State σ) (r : BitVec 5) :
    (Operand.xmm r : Operand 32).read s = ((Reg.xmm r).read s).get 32 :=
  Operand.read_xmm_get s r (by decide)

theorem Operand.read_xmm64_get (s : X86.State σ) (r : BitVec 5) :
    (Operand.xmm r : Operand 64).read s = ((Reg.xmm r).read s).get 64 :=
  Operand.read_xmm_get s r (by decide)

theorem FpMasked.of_stateOf {p : BitVec 64} {L : List Reg} {pre : X86.State σ → Prop}
    (h : Reg.mxcsr ∈ L)
    (hpre : ∀ s, s.RIP = p → pre (stateOf p (entriesOf L s) s.external) → pre s) :
    ∀ s : X86.State σ, s.RIP = p → FpMasked pre (stateOf p (entriesOf L s) s.external) →
      FpMasked pre s := by
  intro s hrip hp
  have hx := congrArg (fun v : Value => v.get 32)
    (read_stateOf_entriesOf (p := p) (mem := s.external) s h)
  refine ⟨hpre s hrip hp.1, ?_⟩
  have hm := hp.2
  unfold MxcsrPre at hm ⊢
  rw [mxcsr_get (stateOf p (entriesOf L s) s.external), hx, ← mxcsr_get] at hm
  exact hm

end X86Proofs.Lift
