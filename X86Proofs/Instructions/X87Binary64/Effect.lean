import X86Proofs.Instructions.Fld.Operation
import X86Proofs.Instructions.Fst.Operation
import X86Proofs.Program.ReadWrite.X87Mem
import X86Proofs.Step.PrefixScan
import X86Proofs.Step.MemOperand

/-! Binary64 stack transfers on a processor that records FIP and FDP on every operation.
The eight physical registers give FLD a fixed SSA footprint at any runtime TOP. -/

namespace X86Proofs

set_option maxRecDepth 3000

open X86 X86.Machine X86.UserProcess X86.Helpers

def x87Slots : List (BitVec 3) := [0, 1, 2, 3, 4, 5, 6, 7]

theorem mem_x87Slots : ∀ r : BitVec 3, r ∈ x87Slots := by decide

def x87ModRM (am : AddrMode) (reg : BitVec 3) : BitVec 8 :=
  Runtime.concatBits (leftSize := 5) (rightSize := 3)
    (Runtime.concatBits (leftSize := 2) (rightSize := 3) am.mod reg) am.rm

def x87Binary64Ptr (modrm : BitVec 8) (p addr : BitVec 64) (cs : BitVec 16 := 0x33) : BitVec 171 :=
  (Runtime.concatBits (leftSize := 3) (rightSize := 8) (Runtime.BitSlice.get (0xdd : BitVec 8) 0 3) modrm) ++
    (0 : BitVec 16) ++ addr ++ cs ++ p

variable {σ : Type} [PhysicalMemory σ]

def fld64Value (s : X86.State σ) (addr : BitVec 64) : BitVec 80 × BitVec 6 :=
  let x := x87FromFloat (size := 64) ((Operand.mem addr : Operand 64).read s)
  fldConvertSpec x.1 x.2

def x87Top (s : X86.State σ) : BitVec 3 := fswTop ((Operand.fsw : Operand 16).read s)

def fstp64Value (s : X86.State σ) : BitVec 64 × Bool × BitVec 6 :=
  x87ToFloat 64 ((Operand.fcw : Operand 16).read s)
    ((Operand.fpr (x87Top s) : Operand 80).read s)

/-- The four architectural non-stack-register outputs shared by FLD and FSTP. Only C1 is
defined. The FCS is Linux's user selector and the flat data operand has a null selector. -/
def x87MemWrites (ftw fsw : BitVec 16) (c1 : BitVec 4) (ptr : BitVec 171) : List Write :=
  [⟨(Operand.ftw : Operand 16), ftw⟩, ⟨(Operand.fsw : Operand 16), fsw⟩,
   ⟨(Operand.fcc 2 : Operand 4), c1⟩, ⟨(Operand.fpuPtr : Operand 171), ptr⟩]

def fld64Effect (p : BitVec 64) (len : Nat) (am : AddrMode) (s : X86.State σ) : Effect :=
  let next := BitVec.add p (BitVec.ofNat 64 len)
  let addr := am.addr s next
  let v := fld64Value s addr
  let top := x87Top s - 1
  { rip := next
    writes := x87Slots.map (fun r =>
      ⟨(Operand.fpr r : Operand 80), if r = top then v.1 else (Operand.fpr r : Operand 80).read s⟩) ++
      x87MemWrites (ftwSet ((Operand.ftw : Operand 16).read s) top (x87Tag v.1))
        (fswSetTop (fswOrFlags ((Operand.fsw : Operand 16).read s) v.2) top) 0
        (x87Binary64Ptr (x87ModRM am 0) p addr) }

def fstp64Effect (p : BitVec 64) (len : Nat) (am : AddrMode) (s : X86.State σ) : Effect :=
  let next := BitVec.add p (BitVec.ofNat 64 len)
  let addr := am.addr s next
  let v := fstp64Value s
  let top := x87Top s
  { rip := next
    writes := ⟨(Operand.mem addr : Operand 64), v.1⟩ ::
      x87MemWrites (ftwSet ((Operand.ftw : Operand 16).read s) top 3)
        (fswSetTop (fswOrFlags ((Operand.fsw : Operand 16).read s) v.2.2) (top + 1)) (ccC1 v.2.1)
        (x87Binary64Ptr (x87ModRM am 3) p addr) }

theorem fld64Effect_components (p : BitVec 64) (len : Nat) (am : AddrMode) (s : X86.State σ) :
    (fld64Effect p len am s).components =
      x87Slots.map Component.fpr ++ [.ftw, .fsw, .fcc, .fpuPtr, .rip] := rfl

theorem fstp64Effect_components (p : BitVec 64) (len : Nat) (am : AddrMode) (s : X86.State σ) :
    (fstp64Effect p len am s).components =
      [.mem (am.addr s (p + BitVec.ofNat 64 len)) 8, .ftw, .fsw, .fcc, .fpuPtr, .rip] := by
  simp [fstp64Effect, x87MemWrites, Effect.components, Write.component, Operand.component]

/-- State following the flat binary64 stack load, with the model's oracle and access trace. -/
noncomputable def fld64After (s : X86.State σ) (len : Nat) (am : AddrMode) : X86.State σ :=
  let next := BitVec.add s.RIP (BitVec.ofNat 64 len)
  let a := am.addr s next
  afterStep s len fun t =>
    let top := fswTop t.FP87_Status - 1
    let v := fld64Value t a
    x87MemOut 0xdd (x87ModRM am 0) (nullDataSegment (if am.isStack then s.SS else s.DS))
      a (dataAccess t "load") next 3 (fprSet t.FP87 top v.1)
      (ftwSet t.FP87_Tag_Word top (x87Tag v.1))
      (fswSetTop (fldConvStatus t.FP87_Status (dataAccess t "load").oracle v.2) top)

/-- State following the flat binary64 pop-store. The permission probe and the write consume
separate oracle bits. -/
noncomputable def fstp64After (s : X86.State σ) (len : Nat) (am : AddrMode) : X86.State σ :=
  let next := BitVec.add s.RIP (BitVec.ofNat 64 len)
  let a := am.addr s next
  afterStep s len fun t =>
    let top := fswTop t.FP87_Status
    let v := x87ToFloat 64 t.FP87_Control t.FP87[fprIndex top]
    x87MemOut 0xdd (x87ModRM am 3) (nullDataSegment (if am.isStack then s.SS else s.DS)) a
      ((Operand.mem a : Operand 64).write (dataAccess { t with oracle := oracleSkip t.oracle 464 } "store") v.1)
      next 3 t.FP87 (ftwSet t.FP87_Tag_Word top 3)
      (fswSetTop (x87StoreStatus t.FP87_Status (oracleSkip (oracleSkip t.oracle 464) 464) v.2.1 v.2.2) (top + 1))

@[simp] theorem x87Top_eq (s : X86.State σ) : x87Top s = fswTop s.FP87_Status := by
  simp [x87Top, Operand.read]

theorem fstp64Value_eq (s : X86.State σ) : fstp64Value s =
    x87ToFloat 64 s.FP87_Control s.FP87[fprIndex (fswTop s.FP87_Status)] := by
  simp [fstp64Value, Operand.read]

/-- A permitted legacy or REX prefix, including the effective-address extension bits. -/
structure X87Prefixes (pre : List UInt8) (am : AddrMode) : Prop where
  scan : ∀ p ∈ pre, ScanPrefix p
  length : pre.length ≤ 8
  context : ∀ ds segs, let ctx := scanContext ds segs pre
    ctx.address_size = 64 ∧ ctx.rex2_prefix_present = false ∧
    ctx.lock_prefix_present = false ∧ AddrContext ctx am

theorem X87Prefixes.legacy (am : AddrMode) (hx : am.rexX = 0) (hb : am.rexB = 0) : X87Prefixes [] am :=
  ⟨by simp, by decide, fun _ _ => ⟨rfl, rfl, rfl, AddrContext.legacy _ am hx hb⟩⟩

theorem X87Prefixes.rex (rex : UInt8) (hr : RexPrefix rex.toBitVec) (am : AddrMode)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) : X87Prefixes [rex] am :=
  ⟨by simpa using hr.scanPrefix, by simp, fun ds segs => by
    simp only [scanContext_rex ds segs hr]
    exact ⟨rfl, rfl, rfl, AddrContext.rex _ _ am hx hb⟩⟩

/-- Operand guard for the x87 unit. Mask all exceptions, require ES clear and the stack slot
in use by this operation to have the right tag. The pop-store also guards its opaque conversion. -/
def X87StackOk (pop : Bool) (s : X86.State σ) : Prop :=
  let status := (Operand.fsw : Operand 16).read s
  let control := (Operand.fcw : Operand 16).read s
  let tags := (Operand.ftw : Operand 16).read s
  let top := fswTop status
  FcwMasked control ∧ fswES status = 0 ∧
    (if pop then ftwTag tags top ≠ 3 ∧ X87ToFloatOk 64 control ((Operand.fpr top : Operand 80).read s)
     else ftwTag tags (top + 7) = 3)

end X86Proofs
