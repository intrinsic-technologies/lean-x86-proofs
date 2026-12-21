import X86Proofs.Instructions.Prefetch.Step

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem prefetchnta_m_effect_step [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64)
    (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
    StepEffect (σ := σ) (PrefetchPre p) (codeRange p (0x0F :: 0x18 :: am.modrm 0 :: am.tail))
      (fun _ => nopEffect p (3 + am.tail.length)) := by
  simpa only [Option.toList, List.nil_append, nopMemLen, List.length_nil, Nat.zero_add,
    PrefetchHint.reg] using
    prefetch_effect_step (σ := σ) p .nta none am hv (fun _ h => nomatch h) hx hb

theorem prefetchnta_m_rex_effect_step [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64)
    (rex : UInt8) (hr : RexPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepEffect (σ := σ) (PrefetchPre p)
      (codeRange p (rex :: 0x0F :: 0x18 :: am.modrm 0 :: am.tail))
      (fun _ => nopEffect p (4 + am.tail.length)) := by
  simpa only [Option.toList, List.cons_append, List.nil_append, nopMemLen, List.length_cons,
    List.length_nil, Nat.zero_add, Nat.reduceAdd, PrefetchHint.reg] using
    prefetch_effect_step (σ := σ) p .nta (some rex) am hv
      (fun _ h => Option.some_inj.mp h ▸ hr) hx.symm hb.symm

theorem prefetchnta_m_effect_exact [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64)
    (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
    StepExact (σ := σ) (PrefetchPre p) (codeRange p (0x0F :: 0x18 :: am.modrm 0 :: am.tail))
      (fun _ => nopEffect p (3 + am.tail.length)) := by
  simpa only [Option.toList, List.nil_append, nopMemLen, List.length_nil, Nat.zero_add,
    PrefetchHint.reg] using
    prefetch_effect_exact (σ := σ) p .nta none am hv (fun _ h => nomatch h) hx hb

theorem prefetchnta_m_rex_effect_exact [Bindings] [MemoryModel σ] [DataModel σ] (p : BitVec 64)
    (rex : UInt8) (hr : RexPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepExact (σ := σ) (PrefetchPre p)
      (codeRange p (rex :: 0x0F :: 0x18 :: am.modrm 0 :: am.tail))
      (fun _ => nopEffect p (4 + am.tail.length)) := by
  simpa only [Option.toList, List.cons_append, List.nil_append, nopMemLen, List.length_cons,
    List.length_nil, Nat.zero_add, Nat.reduceAdd, PrefetchHint.reg] using
    prefetch_effect_exact (σ := σ) p .nta (some rex) am hv
      (fun _ h => Option.some_inj.mp h ▸ hr) hx.symm hb.symm

end X86Proofs
