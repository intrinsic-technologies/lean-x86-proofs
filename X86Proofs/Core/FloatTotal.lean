import X86Proofs.Core.Float
import X86Proofs.Core.FloatTotal.Convert
import X86Proofs.Core.FloatTotal.ToInt
import X86Proofs.Instructions.Cvtts2si.Operation
import X86Proofs.Instructions.Cvttpd2dq.Operation
import X86Proofs.Instructions.Cvtsd2ss.Operation
import X86Proofs.Instructions.Cvtss2sd.Operation
import X86Proofs.Instructions.Addp.Operation
import X86Proofs.Instructions.Adds.Operation
import X86Proofs.Instructions.Cmpfp.Operation
import X86Proofs.Instructions.Cmpfs.Operation
import X86Proofs.Instructions.Comis.Operation
import X86Proofs.Instructions.Cvtdq2pd.Operation
import X86Proofs.Instructions.Cvtdq2ps.Operation
import X86Proofs.Instructions.Cvtpi2ps.Operation
import X86Proofs.Instructions.Cvtsi2s.Operation
import X86Proofs.Instructions.Divp.Operation
import X86Proofs.Instructions.Divs.Operation
import X86Proofs.Instructions.Maxp.Operation
import X86Proofs.Instructions.Maxs.Operation
import X86Proofs.Instructions.Minp.Operation
import X86Proofs.Instructions.Mins.Operation
import X86Proofs.Instructions.Mulp.Operation
import X86Proofs.Instructions.Muls.Operation
import X86Proofs.Instructions.Sqrtp.Operation
import X86Proofs.Instructions.Sqrts.Operation
import X86Proofs.Instructions.Subp.Operation
import X86Proofs.Instructions.Subs.Operation
import X86Proofs.Instructions.Ucomis.Operation

/-!
# lean-x86's floating-point lanes return a value on every input

`Core/Float.lean` states each SSE floating-point lane against a definedness predicate
(`FpArithOk`, `FpSqrtOk`, …: lean-x86's helper returns a value, `LaneOk`), because lean-x86's
helpers are written in a monad with runtime errors (`Runtime.assert`, `Runtime.readInitialized`,
`require`) and the library did not prove that they never fail. The step theorems of the SSE
floating-point forms take that predicate as a premise (`addsOk`, `sqrtsOk`, `ucomisOk`, …), on
the operand values.

The theorems below discharge those premises for every MXCSR and operand at the two SSE
widths. The instruction's separate `MxcsrPre` premise controls delivery of SIMD exceptions.
The helper proofs track initialized status fields on arithmetic results and relate unpacked
NaN flags to the exponent and fraction bits used in comparisons.
-/

namespace X86Proofs

open X86 X86.Machine X86.Helpers

theorem fpArithOk_total (e : Nat) (he : e = 32 ∨ e = 64) (op : «FP::Arithmetic_Op_Type»)
    (mx : BitVec 32) (x y : BitVec e) : FpArithOk e op mx x y := by
  rcases he with rfl | rfl
  · exact (FloatTotal.arithmetic .single op x y _ _ _ _ _).lane
  · exact (FloatTotal.arithmetic .double op x y _ _ _ _ _).lane

theorem fpSqrtOk_total (e : Nat) (he : e = 32 ∨ e = 64) (mx : BitVec 32) (x : BitVec e) :
    FpSqrtOk e mx x := by
  rcases he with rfl | rfl
  · exact (FloatTotal.sqrt_lane .single x _ _ _ _).lane
  · exact (FloatTotal.sqrt_lane .double x _ _ _ _).lane

theorem fpCompareOk_total (e : Nat) (he : e = 32 ∨ e = 64) (signalling : Bool) (mx : BitVec 32)
    (x y : BitVec e) : FpCompareOk e signalling mx x y := by
  rcases he with rfl | rfl
  · exact (FloatTotal.compare_lane .single x y signalling _ _).lane
  · exact (FloatTotal.compare_lane .double x y signalling _ _).lane

theorem fpFromIntOk_total (e r : Nat) (he : e = 32 ∨ e = 64) (hr : r = 32 ∨ r = 64)
    (mx : BitVec 32) (x : BitVec e) : FpFromIntOk e r mx x := by
  have hw : (e : Int) = 16 ∨ (e : Int) = 32 ∨ (e : Int) = 64 := by omega
  rcases hr with rfl | rfl
  · exact (FloatTotal.from_int .single hw x _ _).lane
  · exact (FloatTotal.from_int .double hw x _ _).lane

theorem fpConvertOk_total (e r : Nat) (h : e = 32 ∧ r = 64 ∨ e = 64 ∧ r = 32)
    (rm : Rounding_Mode) (ftz : Bool) (mx : BitVec 32) (x : BitVec e) :
    FpConvertOk e r rm ftz mx x := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (FloatTotal.convert_lane .single .double x _ rm ftz _ (fun u => FloatTotal.widen u rm ftz)).lane
  · exact (FloatTotal.convert_lane .double .single x _ rm ftz _ (fun u => FloatTotal.narrow u rm ftz)).lane

theorem cvtsd2ssOk_total (mx : BitVec 32) (a : BitVec 128) (b : BitVec 64) : cvtsd2ssOk mx a b :=
  fpConvertOk_total 64 32 (by decide) _ _ mx b

theorem cvtss2sdOk_total (mx : BitVec 32) (a : BitVec 128) (b : BitVec 32) : cvtss2sdOk mx a b :=
  fpConvertOk_total 32 64 (by decide) _ _ mx b

theorem fpToIntOk_truncate (e r : Nat) (he : e = 32 ∨ e = 64) (hr : r = 32 ∨ r = 64)
    (mx : BitVec 32) (x : BitVec e) : FpToIntOk e r .Rounding_Mode_RTZ mx x :=
  FloatTotal.truncate_lane e r (by omega) (by omega) x (mxDaz mx)

theorem cvtts2siOk_total (e r : Nat) (he : e = 32 ∨ e = 64) (hr : r = 32 ∨ r = 64)
    {n : Nat} (mx : BitVec 32) (b : BitVec n) : cvtts2siOk e r mx b :=
  fpToIntOk_truncate e r he hr mx (b.extractLsb' 0 e)

theorem cvttpd2dqOk_total (mx : BitVec 32) (a b : BitVec 128) : cvttpd2dqOk mx a b :=
  fun i _ => fpToIntOk_truncate 64 32 (by decide) (by decide) mx (lane 64 b i)

theorem fpMinMaxOk_total (e : Nat) (he : e = 32 ∨ e = 64) (isMax : Bool) (mx : BitVec 32)
    (x y : BitVec e) : FpMinMaxOk e isMax mx x y := by
  rcases he with rfl | rfl
  · exact (FloatTotal.minmax .single x y isMax _ _).lane
  · exact (FloatTotal.minmax .double x y isMax _ _).lane

theorem fpCompare5Ok_total (e : Nat) (he : e = 32 ∨ e = 64) (pred : BitVec 5) (mx : BitVec 32)
    (x y : BitVec e) : FpCompare5Ok e pred mx x y := by
  rcases he with rfl | rfl
  · exact (FloatTotal.compare5 .single x y pred _ _).lane
  · exact (FloatTotal.compare5 .double x y pred _ _).lane

/-! ### Instruction premises -/

theorem addsOk_total (e : Nat) (he : e = 32 ∨ e = 64) (mx : BitVec 32)
    (a : BitVec 128) (b : BitVec e) : addsOk e mx a b :=
  fpArithOk_total e he .FP_ADD mx (a.extractLsb' 0 e) b

theorem subsOk_total (e : Nat) (he : e = 32 ∨ e = 64) (mx : BitVec 32)
    (a : BitVec 128) (b : BitVec e) : subsOk e mx a b :=
  fpArithOk_total e he .FP_SUB mx (a.extractLsb' 0 e) b

theorem mulsOk_total (e : Nat) (he : e = 32 ∨ e = 64) (mx : BitVec 32)
    (a : BitVec 128) (b : BitVec e) : mulsOk e mx a b :=
  fpArithOk_total e he .FP_MUL mx (a.extractLsb' 0 e) b

theorem divsOk_total (e : Nat) (he : e = 32 ∨ e = 64) (mx : BitVec 32)
    (a : BitVec 128) (b : BitVec e) : divsOk e mx a b :=
  fpArithOk_total e he .FP_DIV mx (a.extractLsb' 0 e) b

theorem sqrtsOk_total (e : Nat) (he : e = 32 ∨ e = 64) (mx : BitVec 32)
    (a : BitVec 128) (b : BitVec e) : sqrtsOk e mx a b :=
  fpSqrtOk_total e he mx b

theorem ucomisOk_total (e : Nat) (he : e = 32 ∨ e = 64) (mx : BitVec 32)
    (a : BitVec 128) (b : BitVec e) : ucomisOk e mx a b :=
  fpCompareOk_total e he false mx (a.extractLsb' 0 e) b

theorem comisOk_total (e : Nat) (he : e = 32 ∨ e = 64) (mx : BitVec 32)
    (a : BitVec 128) (b : BitVec e) : comisOk e mx a b :=
  fpCompareOk_total e he true mx (a.extractLsb' 0 e) b

theorem cvtsi2sOk_total (e r : Nat) (he : e = 32 ∨ e = 64) (hr : r = 32 ∨ r = 64) (mx : BitVec 32)
    (a : BitVec 128) (b : BitVec e) : cvtsi2sOk e r mx a b :=
  fpFromIntOk_total e r he hr mx b

theorem minsOk_total (e : Nat) (he : e = 32 ∨ e = 64) (mx : BitVec 32)
    (a : BitVec 128) (b : BitVec e) : minsOk e mx a b :=
  fpMinMaxOk_total e he false mx (a.extractLsb' 0 e) b

theorem maxsOk_total (e : Nat) (he : e = 32 ∨ e = 64) (mx : BitVec 32)
    (a : BitVec 128) (b : BitVec e) : maxsOk e mx a b :=
  fpMinMaxOk_total e he true mx (a.extractLsb' 0 e) b

theorem cmpfsOk_total (e : Nat) (he : e = 32 ∨ e = 64) (mx : BitVec 32)
    (a : BitVec 128) (b : BitVec e) (imm : BitVec 8) : cmpfsOk e mx a b imm :=
  fpCompare5Ok_total e he (cmpPred imm) mx (a.extractLsb' 0 e) b

theorem addpOk_total (e : Nat) (he : e = 32 ∨ e = 64) (mx : BitVec 32)
    (a b : BitVec 128) : addpOk e mx a b :=
  fun i _ => fpArithOk_total e he .FP_ADD mx (lane e a i) (lane e b i)

theorem subpOk_total (e : Nat) (he : e = 32 ∨ e = 64) (mx : BitVec 32)
    (a b : BitVec 128) : subpOk e mx a b :=
  fun i _ => fpArithOk_total e he .FP_SUB mx (lane e a i) (lane e b i)

theorem mulpOk_total (e : Nat) (he : e = 32 ∨ e = 64) (mx : BitVec 32)
    (a b : BitVec 128) : mulpOk e mx a b :=
  fun i _ => fpArithOk_total e he .FP_MUL mx (lane e a i) (lane e b i)

theorem divpOk_total (e : Nat) (he : e = 32 ∨ e = 64) (mx : BitVec 32)
    (a b : BitVec 128) : divpOk e mx a b :=
  fun i _ => fpArithOk_total e he .FP_DIV mx (lane e a i) (lane e b i)

theorem sqrtpOk_total (e : Nat) (he : e = 32 ∨ e = 64) (mx : BitVec 32)
    (a b : BitVec 128) : sqrtpOk e mx a b :=
  fun i _ => fpSqrtOk_total e he mx (lane e b i)

theorem minpOk_total (e : Nat) (he : e = 32 ∨ e = 64) (mx : BitVec 32)
    (a b : BitVec 128) : minpOk e mx a b :=
  fun i _ => fpMinMaxOk_total e he false mx (lane e a i) (lane e b i)

theorem maxpOk_total (e : Nat) (he : e = 32 ∨ e = 64) (mx : BitVec 32)
    (a b : BitVec 128) : maxpOk e mx a b :=
  fun i _ => fpMinMaxOk_total e he true mx (lane e a i) (lane e b i)

theorem cmpfpOk_total (e : Nat) (he : e = 32 ∨ e = 64) (mx : BitVec 32)
    (a b : BitVec 128) (imm : BitVec 8) : cmpfpOk e mx a b imm :=
  fun i _ => fpCompare5Ok_total e he (cmpPred imm) mx (lane e a i) (lane e b i)

theorem cvtdq2psOk_total (mx : BitVec 32)
    (a : BitVec 128) (b : BitVec 128) : cvtdq2psOk mx a b :=
  fun i _ => fpFromIntOk_total 32 32 (by decide) (by decide) mx (lane 32 b i)

theorem cvtdq2pdOk_total {n : Nat} (mx : BitVec 32)
    (a : BitVec 128) (b : BitVec n) : cvtdq2pdOk mx a b :=
  fun i _ => fpFromIntOk_total 32 64 (by decide) (by decide) mx (lane 32 b i)

theorem cvtpi2psOk_total (mx : BitVec 32)
    (a : BitVec 128) (b : BitVec 64) : cvtpi2psOk mx a b :=
  fun i _ => fpFromIntOk_total 32 32 (by decide) (by decide) mx (lane 32 b i)

theorem cvtpi2pdOk_total (mx : BitVec 32)
    (a : BitVec 128) (b : BitVec 64) : cvtpi2pdOk mx a b :=
  fun i _ => fpFromIntOk_total 32 64 (by decide) (by decide) mx (lane 32 b i)

end X86Proofs
