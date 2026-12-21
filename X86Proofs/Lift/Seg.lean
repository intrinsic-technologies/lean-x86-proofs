import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.MovSeg.Triple

/-!
# The forms through FS or GS in the lifted IR

An operand with a segment override is at the segment's base plus its address. The lifted IR tracks
the bases of FS and GS as registers (`Reg.fsBase`, `Reg.gsBase`; `SegReg.baseReg`), so an effect
that reads one (`Instructions/MovSeg`) reads only registers and memory, and the guard of its `exec`
operation, a load's or a store's at the base plus the address, carries over from the instruction
state:

- `segBase_stateOf`: in the instruction state of registers `L` with the segment's base among them,
  the segment's base is the machine's;
- `DataLoadPre.of_segAddr`, `DataStorePre.of_segAddr`: a load's or a store's precondition at the
  segment's base plus a memory operand's address carries over, given the base and the operand's
  registers among the instruction's;
- the footprints of `movR64SegM64Effect`, `movSegM64R64Effect` and `cmpR64SegM64Effect`: each reads
  the segment's base, then its register (but a load's destination), then its memory operand's.

They are stated here, apart from the other effects' footprints: the forms are lifted for a
LinuxUser process alone, whose ready states have FS and GS usable (`SegReady`), which the library's
preconditions (`DataSegLoadPre`, `DataSegStorePre`) ask beside the guard
(`LinuxUserProofs/Lift/Seg.lean`).
-/

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs

variable {σ : Type} [PhysicalMemory σ]

/-- In the instruction state of registers `L` with the base of segment register `seg` among them,
the segment's base is the machine's. -/
theorem segBase_stateOf {p : BitVec 64} {mem : σ} {L : List Reg} {seg : SegReg}
    (hb : seg.baseReg ∈ L) (s : X86.State σ) :
    segBase (seg.read (stateOf p (entriesOf L s) mem)) = segBase (seg.read s) := by
  rw [segBase_read_get, segBase_read_get, read_stateOf_entriesOf s hb]

section Data

variable [Bindings] [X86.Helpers.Translate_Linear_To_Physical.Semantics σ]
  [X86.Helpers.Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]

/-- A load's precondition at the base of `seg` plus a memory operand's address carries over from
the instruction state of registers that hold the base and the operand's registers. -/
theorem DataLoadPre.of_segAddr {p q : BitVec 64} {seg : SegReg} {am : AddrMode} {len : Nat}
    {L : List Reg} (hb : seg.baseReg ∈ L) (h : addrRegsIn am L = true) :
    ∀ s : X86.State σ, s.RIP = p →
      DataLoadPre p (fun s => segBase (seg.read s) + am.addr s q) len
        (stateOf p (entriesOf L s) s.external) →
      DataLoadPre p (fun s => segBase (seg.read s) + am.addr s q) len s :=
  DataLoadPre.of_stateOf fun s => by
    rw [segBase_stateOf hb, addr_stateOf am s (fun _ => mem_of_addrRegsIn h)]

/-- A store's precondition at the base of `seg` plus a memory operand's address carries over from
the instruction state of registers that hold the base and the operand's registers. -/
theorem DataStorePre.of_segAddr {p q : BitVec 64} {seg : SegReg} {am : AddrMode} {len : Nat}
    {L : List Reg} (hb : seg.baseReg ∈ L) (h : addrRegsIn am L = true) :
    ∀ s : X86.State σ, s.RIP = p →
      DataStorePre p (fun s => segBase (seg.read s) + am.addr s q) len
        (stateOf p (entriesOf L s) s.external) →
      DataStorePre p (fun s => segBase (seg.read s) + am.addr s q) len s :=
  DataStorePre.of_stateOf fun s => by
    rw [segBase_stateOf hb, addr_stateOf am s (fun _ => mem_of_addrRegsIn h)]

end Data

/-! ### Footprints -/

theorem movR64SegM64Effect_footprint (p : BitVec 64) (len : Nat) (seg : SegReg) (dst : BitVec 5)
    (am : AddrMode) :
    EffectFootprint (σ := σ) p (movR64SegM64Effect p len seg dst am)
      (([seg.baseReg] : List Reg) ++ addrRegs am) [] [.reg dst, .rip] :=
  ⟨.ofLocal movR64SegM64Effect_local, by lift_reads [movR64SegM64Effect, segBase_read_get],
    by cases seg <;>
      simp [Reg.FlagsClosed, Reg.flags, Reg.isFlag, addrRegs_any_isFlag, SegReg.baseReg],
    by lift_params,
    by lift_components [movR64SegM64Effect_components]⟩

theorem movSegM64R64Effect_footprint (p : BitVec 64) (len : Nat) (seg : SegReg) (src : BitVec 5)
    (am : AddrMode) :
    EffectFootprint (σ := σ) p (movSegM64R64Effect p len seg src am)
      (([seg.baseReg, .gpr src] : List Reg) ++ addrRegs am) [] [.rip] :=
  ⟨.ofLocal movSegM64R64Effect_local,
    by lift_reads [movSegM64R64Effect, storeEffect, segBase_read_get],
    by cases seg <;>
      simp [Reg.FlagsClosed, Reg.flags, Reg.isFlag, addrRegs_any_isFlag, SegReg.baseReg],
    by lift_params,
    by lift_components [movSegM64R64Effect_components]⟩

theorem cmpR64SegM64Effect_footprint (p : BitVec 64) (len : Nat) (seg : SegReg) (dst : BitVec 5)
    (am : AddrMode) :
    EffectFootprint (σ := σ) p (cmpR64SegM64Effect p len seg dst am)
      (([seg.baseReg, .gpr dst] : List Reg) ++ addrRegs am) [] [.flags, .rip] :=
  ⟨.ofLocal cmpR64SegM64Effect_local, by lift_reads [cmpR64SegM64Effect, segBase_read_get],
    by cases seg <;>
      simp [Reg.FlagsClosed, Reg.flags, Reg.isFlag, addrRegs_any_isFlag, SegReg.baseReg],
    by lift_params,
    by lift_components [cmpR64SegM64Effect_components]⟩

theorem subR64SegM64Effect_footprint (p : BitVec 64) (len : Nat) (seg : SegReg) (dst : BitVec 5)
    (am : AddrMode) :
    EffectFootprint (σ := σ) p (subR64SegM64Effect p len seg dst am)
      (([seg.baseReg, .gpr dst] : List Reg) ++ addrRegs am) [] [.reg dst, .flags, .rip] :=
  ⟨.ofLocal subR64SegM64Effect_local, by lift_reads [subR64SegM64Effect, segBase_read_get],
    by cases seg <;>
      simp [Reg.FlagsClosed, Reg.flags, Reg.isFlag, addrRegs_any_isFlag, SegReg.baseReg],
    by lift_params,
    by lift_components [subR64SegM64Effect_components]⟩

end X86Proofs.Lift
