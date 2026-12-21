import X86Proofs.Instructions.NopMem.Triple
import X86Proofs.Step.Escape
import X86Proofs.Step.Decode.Legacy1Opcode18
import X86Proofs.Step.MemOperand

/-!
# PREFETCHNTA, PREFETCHT0, PREFETCHT1, PREFETCHT2 with a memory operand

`[REX] 0F 18 /0`–`/3` with a memory operand (`mod ≠ 3`, any `AddrMode`), by their hint
(`PrefetchHint`, `Step/Decode/Legacy1Opcode18.lean`): lean-x86's forms compute the operand's address
and pass it to the machine's cache binding (`Bindings.prefetch`, `Cache.Prefetch_By_Address`). With
the binding that ignores a prefetch (`Bindings.Cache.ignorePrefetch`), the step changes RIP alone:
effect `nopEffect`, the operand never read. The binding is the machine's, so the precondition
names it (`PrefetchPre`): a LinuxUser process's profile has it in every state
(`LinuxUserProofs/Instructions/Prefetch.lean`), the bare machine's bindings need not, so these
forms are lifted for a process alone.

`prefetch_effect_step`, `prefetch_effect_exact`: for every hint, behind a REX prefix or none (whose
B and X bits are the addressing's). The modules
`Prefetch<hint>/Generated/M/Triple.lean` state them per hint and REX prefix.
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

namespace Prefetch

variable {σ : Type} [PhysicalMemory σ] [translation : Translate_Linear_To_Physical.Semantics σ]
    [bindings : Bindings]

private theorem runForm (hint : PrefetchHint) (s t : State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (rm : BitVec 3) (off next addr : BitVec 64)
    (seg : Segment) (rip : Bool) {usesRsp : Bool} (addrSize : ctx.address_size = 64)
    (lock : ctx.lock_prefix_present = false)
    (ea : (Effective_Address 64 ctx mod rm 1 ip).run s = (.ok (off, seg, next, rip, usesRsp), t))
    (adjust : Handle_RIP_Relative_Address 64 rip off next = .ok addr)
    (linear : (Compute_Linear_Address seg addr t.CS).run (withNextIP t next) =
      (.ok addr, withNextIP t next))
    (ignore : bindings.prefetch (σ := σ) = Bindings.Cache.ignorePrefetch) :
    (hint.form ip ctx mod rm).run s = (.ok (), withNextIP t next) := by
  cases hint <;> simp only [PrefetchHint.form] <;>
    first
    | unfold Instructions.PREFETCHNTA_MEMmprefetch
    | unfold Instructions.PREFETCHT0_MEMmprefetch
    | unfold Instructions.PREFETCHT1_MEMmprefetch
    | unfold Instructions.PREFETCHT2_MEMmprefetch
  all_goals
    rw [addrSize]
    refine (specM_bind_run _ _ ea).trans ?_
    refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [adjust]; rfl)).trans ?_
    simp only [lock, Bool.false_eq_true, ↓reduceIte]
    unfold Instructions.Operations.PREFETCH
    spec_run [MonadState.get => get_run _, Compute_Linear_Address => linear]
    simp [Cache.Prefetch_By_Address, x86_runtime]
    first
    | change (X86.Runtime.liftNoSourceException (@Cache.Prefetch_By_Address.Binding.call σ
        bindings.prefetch addr 0 false true false)).run _ = _
    | change (X86.Runtime.liftNoSourceException (@Cache.Prefetch_By_Address.Binding.call σ
        bindings.prefetch addr 1 false true false)).run _ = _
    | change (X86.Runtime.liftNoSourceException (@Cache.Prefetch_By_Address.Binding.call σ
        bindings.prefetch addr 2 false true false)).run _ = _
    | change (X86.Runtime.liftNoSourceException (@Cache.Prefetch_By_Address.Binding.call σ
        bindings.prefetch addr 3 false true false)).run _ = _
    rw [ignore]
    rfl

variable [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]

omit [DataModel σ] in
private theorem decode (s : State σ) (h : ReadyToStep s) (hint : PrefetchHint)
    (pre : List UInt8) (am : AddrMode) (hlen : pre.length + 3 ≤ 15)
    (rex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (code : BytesAt s s.RIP (pre ++ 0x0F :: 0x18 :: am.modrm hint.reg :: am.tail))
    (low : s.RIP.toNat + (pre ++ 0x0F :: 0x18 :: am.modrm hint.reg :: am.tail).length ≤
      memoryLimit σ) :
    (Decode_Legacy_1 (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 1)))
      (scanContext s.DS (PrefixSegments.ofState s) pre)).run
        (afterFetches (beforeFetch s) (pre.length + 2)) =
      some ((hint.form (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3)))
        (scanContext s.DS (PrefixSegments.ofState s) pre) am.mod am.rm).run
          (afterFetches (beforeFetch s) (pre.length + 4))) := by
  have bytes : BytesAt (beforeFetch s) (beforeFetch s).RIP
      (pre ++ 0x0F :: 0x18 :: am.modrm hint.reg :: am.tail) := code
  have op := memFetch_run_of_bytesAt (beforeFetch s) (pre.length + 2) h.fetchReady bytes low
    (pre.length + 1) (by simp) (by omega)
  have modrm := memFetch_run_of_bytesAt (beforeFetch s) (pre.length + 3) h.fetchReady bytes low
    (pre.length + 2) (by simp) (by omega)
  simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem_cons_succ, List.getElem_cons_zero] at op modrm
  rw [show (beforeFetch s).RIP = s.RIP from rfl] at op modrm
  rw [show pre.length + 2 + 1 = pre.length + 3 by omega] at op
  rw [show pre.length + 3 + 1 = pre.length + 4 by omega,
    show pre.length + 2 = pre.length + 1 + 1 by omega, ← add_ofNat_add] at modrm
  have mode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have features : DecoderFeatures (afterFetches (beforeFetch s) (pre.length + 4)) :=
    DecoderFeatures.of_sameControls (s := s) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl⟩ h.features
  have dec := decodeLegacy1Opcode18_run_of_prefetch hint _ _ _
    (scanContext s.DS (PrefixSegments.ofState s) pre) (am.modrm hint.reg).toBitVec
    (show modrmMod (am.modrm hint.reg) ≠ 3 from
      (AddrMode.modrmMod_modrm am _).symm ▸ am.mod_ne_three)
    (AddrMode.modrmReg_modrm am _) (mode _) features modrm
  change _ = (hint.form _ _ (modrmMod (am.modrm hint.reg))
    (modrmRm (am.modrm hint.reg))).run _ at dec
  rw [AddrMode.modrmMod_modrm, AddrMode.modrmRm_modrm, add_ofNat_add,
    show pre.length + 1 + 2 = pre.length + 3 by omega] at dec
  rw [decodeLegacy1_run_of_opcode18 _ _ _ _ rex2 (mode _) op, dec]

private theorem step (s : State σ) (h : ReadyToStep s) (hint : PrefetchHint)
    (rex : Option UInt8) (am : AddrMode) (valid : am.Valid)
    (validRex : ∀ r ∈ rex, RexPrefix r.toBitVec)
    (hx : am.rexX = rex.elim 0 (fun r => rexX r.toBitVec))
    (hb : am.rexB = rex.elim 0 (fun r => rexB r.toBitVec))
    (ignore : bindings.prefetch (σ := σ) = Bindings.Cache.ignorePrefetch)
    (code : BytesAt s s.RIP (rex.toList ++ 0x0F :: 0x18 :: am.modrm hint.reg :: am.tail))
    (low : s.RIP.toNat + nopMemLen rex.toList am ≤ memoryLimit σ) :
    X86.Machine.step s translation events = some (.next (afterStep s (nopMemLen rex.toList am)
      (fun t => withNextIP t (BitVec.add s.RIP
        (BitVec.ofNat 64 (nopMemLen rex.toList am)))))) := by
  let pre := rex.toList
  have plen : pre.length ≤ 1 := by cases rex <;> simp [pre]
  have allowed : ∀ r ∈ pre, ScanPrefix r := by
    intro r hr
    apply RexPrefix.scanPrefix
    apply validRex r
    cases rex <;> simp_all [pre, eq_comm]
  let ctx := scanContext s.DS (PrefixSegments.ofState s) pre
  have context : ctx.address_size = 64 ∧ ctx.lock_prefix_present = false ∧
      ctx.rex2_prefix_present = false ∧ AddrContext ctx am := by
    cases rex with
    | none => exact ⟨rfl, rfl, rfl, AddrContext.legacy _ am hx hb⟩
    | some r =>
      have hr := validRex r (by simp)
      dsimp only [ctx, pre, Option.toList]
      rw [scanContext_rex _ _ hr]
      exact ⟨rfl, rfl, rfl, AddrContext.rex _ _ am hx.symm hb.symm⟩
  have bytes : BytesAt (beforeFetch s) (beforeFetch s).RIP
      (pre ++ 0x0F :: 0x18 :: am.modrm hint.reg :: am.tail) := code
  have bound : s.RIP.toNat + (pre ++ 0x0F :: 0x18 :: am.modrm hint.reg :: am.tail).length ≤
      memoryLimit σ := by
    change s.RIP.toNat + (pre.length + 3 + am.tail.length) ≤ memoryLimit σ at low
    simp only [List.length_append, List.length_cons]; omega
  have decoded := decode s h hint pre am (by omega) context.2.2.1 code bound
  have ea := effectiveAddress_run_data (beforeFetch s) (pre.length + 4) h.fetchReady am valid ctx
    context.2.2.2 bytes bound (pre.length + 3) (fun j _ => by
      rw [List.getElem?_append_right (by omega),
        show pre.length + 3 + j - pre.length = j + 1 + 1 + 1 by omega]
      rfl) (by simp; omega) (by have := am.tail_length_le; omega)
  rw [show pre.length + 4 + am.tail.length = nopMemLen pre am + 1 by
    simp only [nopMemLen]; omega] at ea
  let next := BitVec.add s.RIP (BitVec.ofNat 64 (nopMemLen pre am))
  let addr := am.addr (beforeFetch s) next
  let seg := if am.isStack = true then s.SS else s.DS
  let t := afterFetches (beforeFetch s) (nopMemLen pre am + 1)
  have segs := DataModel.modelReady_segments h.model am.isStack
  have lin : (Compute_Linear_Address (nullDataSegment seg) addr t.CS).run (withNextIP t next) =
      (.ok addr, withNextIP t next) :=
    (SegAccess.nullData seg segs.1 segs.2 addr).linear _ _ h.cpu.cs h.cpu.efer.lma
  rw [show (beforeFetch s).RIP = s.RIP from rfl] at ea
  dsimp only [ctx] at ea
  rw [runForm hint _ t _ (scanContext s.DS (PrefixSegments.ofState s) pre) _ _ _ next addr _ _
    context.1 context.2.1 ea (handleRIPRelativeAddress_addrMode_run am _ next) lin ignore]
    at decoded
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_scan_legacy1 s _ h pre 0x18 _ allowed (by decide) (by omega) code bound decoded
    (in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma)

omit [DataModel σ] in
private theorem below (hint : PrefetchHint) (rex : Option UInt8) (am : AddrMode)
    {s : State σ}
    (code : CodeIn (codeRange s.RIP (rex.toList ++ 0x0F :: 0x18 :: am.modrm hint.reg :: am.tail))
      s) :
    s.RIP.toNat + nopMemLen rex.toList am ≤ memoryLimit σ := by
  have len : (rex.toList ++ 0x0F :: 0x18 :: am.modrm hint.reg :: am.tail).length =
      nopMemLen rex.toList am := by
    simp only [nopMemLen, List.length_append, List.length_cons]; omega
  have bound : rex.toList.length ≤ 1 := by cases rex <;> simp
  have small := am.tail_length_le
  have limit := code.below (by rw [len]; unfold nopMemLen; omega)
    (by rw [len]; unfold nopMemLen; omega)
  rwa [len] at limit

end Prefetch

open Prefetch

variable {σ : Type} [PhysicalMemory σ] [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

/-- The precondition of a prefetch: RIP is `p`, and the machine's cache binding ignores a prefetch
(`Bindings.Cache.ignorePrefetch`). -/
def PrefetchPre [bindings : Bindings] (p : BitVec 64) (s : X86.State σ) : Prop :=
  s.RIP = p ∧ bindings.prefetch (σ := σ) = Bindings.Cache.ignorePrefetch

/-- A prefetch with the hint `hint`, behind the REX prefix `rex` if any, changes RIP alone. -/
theorem prefetch_effect_step [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64)
    (hint : PrefetchHint) (rex : Option UInt8) (am : AddrMode) (valid : am.Valid)
    (validRex : ∀ r ∈ rex, RexPrefix r.toBitVec)
    (hx : am.rexX = rex.elim 0 (fun r => rexX r.toBitVec))
    (hb : am.rexB = rex.elim 0 (fun r => rexB r.toBitVec)) :
    StepEffect (σ := σ) (PrefetchPre p)
      (codeRange p (rex.toList ++ 0x0F :: 0x18 :: am.modrm hint.reg :: am.tail))
      (fun _ => nopEffect p (nopMemLen rex.toList am)) := by
  rintro s h code ⟨rfl, ignore⟩
  exact ⟨_, Prefetch.step s h hint rex am valid validRex hx hb ignore code.bytesAt
      (Prefetch.below hint rex am code),
    ReadyToStep.afterStep_withNextIP h _ _, nopEffect_holds h _⟩

/-- A prefetch keeps the whole memory. -/
theorem prefetch_effect_exact [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64)
    (hint : PrefetchHint) (rex : Option UInt8) (am : AddrMode) (valid : am.Valid)
    (validRex : ∀ r ∈ rex, RexPrefix r.toBitVec)
    (hx : am.rexX = rex.elim 0 (fun r => rexX r.toBitVec))
    (hb : am.rexB = rex.elim 0 (fun r => rexB r.toBitVec)) :
    StepExact (σ := σ) (PrefetchPre p)
      (codeRange p (rex.toList ++ 0x0F :: 0x18 :: am.modrm hint.reg :: am.tail))
      (fun _ => nopEffect p (nopMemLen rex.toList am)) :=
  StepExact.of_keeps (fun s h code ⟨atPC, ignore⟩ => by
      obtain rfl := atPC
      exact ⟨_, Prefetch.step s h hint rex am valid validRex hx hb ignore code.bytesAt
        (Prefetch.below hint rex am code), rfl⟩)
    (fun _ _ => by simp [Component.isMem])

end X86Proofs
