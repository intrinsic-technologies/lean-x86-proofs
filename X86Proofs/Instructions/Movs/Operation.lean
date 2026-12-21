import X86Proofs.Program.ReadWrite.String

/-!
# One string move

`movsSpec n t`: what one `MOVS` of `n` bits does with the direction flag clear: copy the `n`-bit
memory operand at RSI to the one at RDI and advance RSI and RDI by `n / 8`. Memory is read and
written through `Operand.mem`; the bookkeeping of the two data accesses (oracle bits and the
`load`/`store` trace events) is `dataAccess`. `movsSegSpec base n t`: the same with an FS/GS
segment override, the source read at `base + RSI`.
`movsDownSpec n t`, `movsDownSegSpec base n t`: the same with the direction flag set (DF = 1), the
addresses stepping down by `n / 8` (`mov_string_operation_down`, `_down_seg`).
`mov_string_operation_data`: the move on any machine with a data model (DF = 0, address size 64,
no segment override).
-/

namespace X86Proofs

open X86 X86.Machine

def movsDelta (n : Nat) (direction : BitVec 1) : BitVec 64 :=
  if direction = 0 then BitVec.ofNat 64 (n / 8) else -BitVec.ofNat 64 (n / 8)

abbrev movsStrideSpec {σ : Type} [PhysicalMemory σ] (n : Nat) (displacement : BitVec 64) (t : X86.State σ) : X86.State σ :=
  let src : Operand n := .mem (rsi.read t)
  let dst : Operand n := .mem (rdi.read t)
  let u := dst.write (dataAccess (dataAccess t "load") "store") (src.read t)
  rdi.write (rsi.write u (rsi.read t + displacement)) (rdi.read t + displacement)

/--
One string move of `n` bits with DF = 0, from state `t`: the `n`-bit value at RSI is stored at
RDI, then RSI and RDI each advance by `n / 8`.
-/
def movsSpec {σ : Type} [PhysicalMemory σ] (n : Nat) (t : X86.State σ) : X86.State σ :=
  movsStrideSpec n (BitVec.ofNat 64 (n / 8)) t

/--
`movsSpec` with an FS/GS segment override whose base is `base`: the source is read at
`base + RSI` (the destination ES:RDI takes no override), then RSI and RDI each advance by `n / 8`.
-/
def movsSegSpec (base : BitVec 64) (n : Nat) (t : RamState) : RamState :=
  let src : Operand n := .mem (base + rsi.read t)
  let dst : Operand n := .mem (rdi.read t)
  let u := dst.write (dataAccess (dataAccess t "load") "store") (src.read t)
  rdi.write (rsi.write u (rsi.read t + BitVec.ofNat 64 (n / 8))) (rdi.read t + BitVec.ofNat 64 (n / 8))

/--
One string move of `n` bits with DF = 1, from state `t`: the `n`-bit value at RSI is stored at
RDI, then RSI and RDI each go back by `n / 8`.
-/
def movsDownSpec {σ : Type} [PhysicalMemory σ] (n : Nat) (t : X86.State σ) : X86.State σ :=
  let src : Operand n := .mem (rsi.read t)
  let dst : Operand n := .mem (rdi.read t)
  let u := dst.write (dataAccess (dataAccess t "load") "store") (src.read t)
  rdi.write (rsi.write u (rsi.read t - BitVec.ofNat 64 (n / 8)))
    (rdi.read t - BitVec.ofNat 64 (n / 8))

/--
One string move of `n` bits in either direction (`DF = 0` advances RSI/RDI by `n / 8`; `DF = 1`
decrements RSI/RDI by `n / 8`).
-/
def movsDirSpec {σ : Type} [PhysicalMemory σ] (n : Nat) (t : X86.State σ) : X86.State σ :=
  if dfBit t.RFLAGS = 0 then movsSpec n t else movsDownSpec n t

/--
`movsDownSpec` with an FS/GS segment override whose base is `base`: the source is read at
`base + RSI` (the destination ES:RDI takes no override), then RSI and RDI each go back by `n / 8`.
-/
def movsDownSegSpec (base : BitVec 64) (n : Nat) (t : RamState) : RamState :=
  let src : Operand n := .mem (base + rsi.read t)
  let dst : Operand n := .mem (rdi.read t)
  let u := dst.write (dataAccess (dataAccess t "load") "store") (src.read t)
  rdi.write (rsi.write u (rsi.read t - BitVec.ofNat 64 (n / 8)))
    (rdi.read t - BitVec.ofNat 64 (n / 8))

open X86 X86.Machine X86.UserProcess X86.Helpers

theorem mov_string_operation [Bindings] (t : RamState) (h : DataReady t) (hmode : In64BitMode t)
    (n : Nat) (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64) (ctx : Instruction_Context)
    (hseg : ctx.seg_prefix_present = false) (hm64 : ctx.is_mode64 = true)
    (hds : t.DS = {userStackSegment with is_stack := some false})
    (hes : t.ES = {userStackSegment with is_stack := some false})
    (hdf : DirectionFlagClear t.RFLAGS)
    (hsrc : (rsi.read t).toNat + n / 8 ≤ 2^32)
    (hdst : (rdi.read t).toNat + n / 8 ≤ 2^32)
    (hsrcMem : ∀ i, i < n / 8 → (t.external[rsi.read t + BitVec.ofNat 64 i]?).isSome)
    (hdstMem : ∀ i, i < n / 8 → (t.external[rdi.read t + BitVec.ofNat 64 i]?).isSome) :
    (X86.Instructions.Operations.MOV_STRING 64 n ctx).run t = (.ok (), movsSpec n t) := by
  have hread := logicalMemRead_run t h false (rsi.read t) n hn .Memory_Read (.inl rfl)
    hsrc hsrcMem
  have hu : DataReady (dataAccess t "load") := h.dataAccess _
  have hwrite := logicalMemWrite_run (dataAccess t "load") hu false (rdi.read t) n hn
    ((Operand.mem (rsi.read t) : Operand n).read t) hdst hdstMem
  have hdfRun (u : RamState) (hu : u.RFLAGS = t.RFLAGS) :
      (X86.RFLAGS.DF : X86.Runtime.SpecM X86.Exception RamState (BitVec 1)).run u = (.ok 0, u) := by
    change (Except.ok (BitVec.extractLsb' 10 1 u.RFLAGS), u) = _
    rw [hu, show BitVec.extractLsb' 10 1 t.RFLAGS = dfBit t.RFLAGS from rfl, hdf]
  have hges : ∀ seg, Get_Effective_Segment ctx seg = .ok (nullDataSegment seg) :=
    fun seg => getEffectiveSegment_run ctx seg hseg hm64
  unfold X86.Instructions.Operations.MOV_STRING
  simp only [hges]
  have hg (u : RamState) : (get : X86.Runtime.SpecM X86.Exception RamState RamState).run u =
      (.ok u, u) := rfl
  have hadd (x : BitVec 64) (k : Int) (u : RamState) :
      (liftM (Std.Bits.Add_int (n := 64) x k) :
        X86.Runtime.SpecM X86.Exception RamState (BitVec 64)).run u =
        (.ok (x + BitVec.ofInt 64 k), u) := rfl
  rcases hn with rfl | rfl | rfl | rfl <;>
  · simp (config := { decide := true }) only [assert_of_true, pure_bind, bitSlice_get_bits_self]
    rw [specM_bind_run _ _ (hg t)]
    refine (specM_bind_run _ _ rfl).trans ?_
    rw [specM_bind_run _ _ hmode]
    simp only [↓reduceIte]
    rw [specM_bind_run _ _ (hg t)]
    refine (specM_bind_run _ _ rfl).trans ?_
    refine (specM_bind_run _ _ (rsi_run t)).trans ?_
    refine (specM_bind_run _ _ (zeroExtend64_run _ _)).trans ?_
    refine (specM_bind_run _ _ (rdi_run t)).trans ?_
    refine (specM_bind_run _ _ (zeroExtend64_run _ _)).trans ?_
    rw [hds, hes]
    refine (specM_bind_run _ _ hread).trans ?_
    refine (specM_bind_run _ _ hwrite).trans ?_
    refine (specM_bind_run _ _ rfl).trans ?_
    refine (specM_bind_run _ _ (hdfRun _ (by simp [Operand.write, dataAccess]))).trans ?_
    simp only [beq_self_eq_true, ↓reduceIte]
    refine (specM_bind_run _ _ (rsi_run _)).trans ?_
    refine (specM_bind_run _ _ (hadd _ _ _)).trans ?_
    refine (specM_bind_run _ _ (writeRSI64_run _ _)).trans ?_
    refine (specM_bind_run _ _ (rdi_run _)).trans ?_
    refine (specM_bind_run _ _ (hadd _ _ _)).trans ?_
    refine (writeRDI64_run _ _).trans ?_
    simp only [movsSpec, Operand.read_reg_write_mem, Operand.read_reg_dataAccess,
      Operand.read_write_reg_of_ne _ (show (6 : BitVec 5) ≠ 7 by decide), ofInt_div8]

/-- `mov_string_operation` on any machine with a data model: the source DS:RSI and the
destination ES:RDI go through the null data segments of DS and ES, which are flat
(`SegAccess.nullData`), and the bytes read and written may cross a page. -/
theorem mov_string_operation_stride {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] (t : X86.State σ) (h : DataModel.DataReady t)
    (hmode : In64BitMode t) (n : Nat) (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64)
    (ctx : Instruction_Context) (hseg : ctx.seg_prefix_present = false)
    (hm64 : ctx.is_mode64 = true)
    (hds : t.DS.is_code.isSome ∧ t.DS.is_64bit_mode_data_segment.isSome)
    (hes : t.ES.is_code.isSome ∧ t.ES.is_64bit_mode_data_segment.isSome)
    (hrd : DataReadable t (rsi.read t) (n / 8))
    (hwr : DataWritable t (rdi.read t) (n / 8)) :
    (X86.Instructions.Operations.MOV_STRING 64 n ctx).run t = (.ok (), movsStrideSpec n (movsDelta n (dfBit t.RFLAGS)) t) := by
  have hread := logicalMemRead_run_seg t h _ _ _ (SegAccess.nullData t.DS hds.1 hds.2 (rsi.read t))
    n hn .Memory_Read (.inl rfl) hrd.low hrd.mem
  have hu : DataModel.DataReady (dataAccess t "load") :=
    DataModel.dataReady_of_fixedPart h (by simp only [fixedPart, dataAccess, beforeFetch,
      resetStepFields]) rfl
  have hwrite := logicalMemWrite_run_seg (dataAccess t "load") hu _ _ _
    (SegAccess.nullData t.ES hes.1 hes.2 (rdi.read t)) n hn
    ((Operand.mem (rsi.read t) : Operand n).read t) hwr.low hwr.mem
  have hdfRun (u : X86.State σ) (hu : u.RFLAGS = t.RFLAGS) :
      (X86.RFLAGS.DF : X86.Runtime.SpecM X86.Exception (X86.State σ) (BitVec 1)).run u =
        (.ok (dfBit t.RFLAGS), u) := by
    change (Except.ok (BitVec.extractLsb' 10 1 u.RFLAGS), u) = _
    rw [hu]
    rfl
  have hges : ∀ seg, Get_Effective_Segment ctx seg = .ok (nullDataSegment seg) :=
    fun seg => getEffectiveSegment_run ctx seg hseg hm64
  unfold X86.Instructions.Operations.MOV_STRING
  simp only [hges]
  have hg (u : X86.State σ) : (get : X86.Runtime.SpecM X86.Exception (X86.State σ)
      (X86.State σ)).run u = (.ok u, u) := rfl
  have hadd (x : BitVec 64) (k : Int) (u : X86.State σ) :
      (liftM (Std.Bits.Add_int (n := 64) x k) :
        X86.Runtime.SpecM X86.Exception (X86.State σ) (BitVec 64)).run u =
        (.ok (x + BitVec.ofInt 64 k), u) := rfl
  rcases hn with rfl | rfl | rfl | rfl <;>
  · simp (config := { decide := true }) only [assert_of_true, pure_bind, bitSlice_get_bits_self]
    rw [specM_bind_run _ _ (hg t)]
    refine (specM_bind_run _ _ rfl).trans ?_
    rw [specM_bind_run _ _ hmode]
    simp only [↓reduceIte]
    rw [specM_bind_run _ _ (hg t)]
    refine (specM_bind_run _ _ rfl).trans ?_
    refine (specM_bind_run _ _ (rsi_run t)).trans ?_
    refine (specM_bind_run _ _ (zeroExtend64_run _ _)).trans ?_
    refine (specM_bind_run _ _ (rdi_run t)).trans ?_
    refine (specM_bind_run _ _ (zeroExtend64_run _ _)).trans ?_
    refine (specM_bind_run _ _ hread).trans ?_
    refine (specM_bind_run _ _ hwrite).trans ?_
    refine (specM_bind_run _ _ rfl).trans ?_
    refine (specM_bind_run _ _ (hdfRun _ (by simp [Operand.write, dataAccess]))).trans ?_
    split
    all_goals
      rename_i direction
      simp only [beq_iff_eq] at direction
      refine (specM_bind_run _ _ (rsi_run _)).trans ?_
      refine (specM_bind_run _ _ (hadd _ _ _)).trans ?_
      refine (specM_bind_run _ _ (writeRSI64_run _ _)).trans ?_
      refine (specM_bind_run _ _ (rdi_run _)).trans ?_
      refine (specM_bind_run _ _ (hadd _ _ _)).trans ?_
      refine (writeRDI64_run _ _).trans ?_
      simp only [movsStrideSpec, Operand.read_reg_write_mem, Operand.read_reg_dataAccess,
        Operand.read_write_reg_of_ne _ (show (6 : BitVec 5) ≠ 7 by decide), movsDelta]
      first | rw [ite_eq_left direction] | rw [ite_eq_right direction]
      rfl

theorem mov_string_operation_data {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] (t : X86.State σ) (h : DataModel.DataReady t)
    (hmode : In64BitMode t) (n : Nat) (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64)
    (ctx : Instruction_Context) (hseg : ctx.seg_prefix_present = false)
    (hm64 : ctx.is_mode64 = true)
    (hds : t.DS.is_code.isSome ∧ t.DS.is_64bit_mode_data_segment.isSome)
    (hes : t.ES.is_code.isSome ∧ t.ES.is_64bit_mode_data_segment.isSome)
    (hdf : DirectionFlagClear t.RFLAGS) (hrd : DataReadable t (rsi.read t) (n / 8))
    (hwr : DataWritable t (rdi.read t) (n / 8)) :
    (X86.Instructions.Operations.MOV_STRING 64 n ctx).run t = (.ok (), movsSpec n t) := by
  have direction : dfBit t.RFLAGS = 0 := hdf
  rw [mov_string_operation_stride t h hmode n hn ctx hseg hm64 hds hes hrd hwr,movsDelta,ite_eq_left direction]
  rfl

/-- `mov_string_operation_down` on any machine with a data model (`DF = 1`, address size 64,
no segment override). -/
theorem mov_string_operation_down_data {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] (t : X86.State σ) (h : DataModel.DataReady t)
    (hmode : In64BitMode t) (n : Nat) (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64)
    (ctx : Instruction_Context) (hseg : ctx.seg_prefix_present = false)
    (hm64 : ctx.is_mode64 = true)
    (hds : t.DS.is_code.isSome ∧ t.DS.is_64bit_mode_data_segment.isSome)
    (hes : t.ES.is_code.isSome ∧ t.ES.is_64bit_mode_data_segment.isSome)
    (hdf : DirectionFlagSet t.RFLAGS) (hrd : DataReadable t (rsi.read t) (n / 8))
    (hwr : DataWritable t (rdi.read t) (n / 8)) :
    (X86.Instructions.Operations.MOV_STRING 64 n ctx).run t = (.ok (), movsDownSpec n t) := by
  have hread := logicalMemRead_run_seg t h _ _ _ (SegAccess.nullData t.DS hds.1 hds.2 (rsi.read t))
    n hn .Memory_Read (.inl rfl) hrd.low hrd.mem
  have hu : DataModel.DataReady (dataAccess t "load") :=
    DataModel.dataReady_of_fixedPart h (by simp only [fixedPart, dataAccess, beforeFetch,
      resetStepFields]) rfl
  have hwrite := logicalMemWrite_run_seg (dataAccess t "load") hu _ _ _
    (SegAccess.nullData t.ES hes.1 hes.2 (rdi.read t)) n hn
    ((Operand.mem (rsi.read t) : Operand n).read t) hwr.low hwr.mem
  have hdfRun (u : X86.State σ) (hu : u.RFLAGS = t.RFLAGS) :
      (X86.RFLAGS.DF : X86.Runtime.SpecM X86.Exception (X86.State σ) (BitVec 1)).run u =
        (.ok 1, u) := by
    change (Except.ok (BitVec.extractLsb' 10 1 u.RFLAGS), u) = _
    rw [hu, show BitVec.extractLsb' 10 1 t.RFLAGS = dfBit t.RFLAGS from rfl, hdf]
  have hges : ∀ seg, Get_Effective_Segment ctx seg = .ok (nullDataSegment seg) :=
    fun seg => getEffectiveSegment_run ctx seg hseg hm64
  unfold X86.Instructions.Operations.MOV_STRING
  simp only [hges]
  have hg (u : X86.State σ) : (get : X86.Runtime.SpecM X86.Exception (X86.State σ)
      (X86.State σ)).run u = (.ok u, u) := rfl
  have hadd (x : BitVec 64) (k : Int) (u : X86.State σ) :
      (liftM (Std.Bits.Add_int (n := 64) x k) :
        X86.Runtime.SpecM X86.Exception (X86.State σ) (BitVec 64)).run u =
        (.ok (x + BitVec.ofInt 64 k), u) := rfl
  rcases hn with rfl | rfl | rfl | rfl <;>
  · simp (config := { decide := true }) only [assert_of_true, pure_bind, bitSlice_get_bits_self]
    rw [specM_bind_run _ _ (hg t)]
    refine (specM_bind_run _ _ rfl).trans ?_
    rw [specM_bind_run _ _ hmode]
    simp only [↓reduceIte]
    rw [specM_bind_run _ _ (hg t)]
    refine (specM_bind_run _ _ rfl).trans ?_
    refine (specM_bind_run _ _ (rsi_run t)).trans ?_
    refine (specM_bind_run _ _ (zeroExtend64_run _ _)).trans ?_
    refine (specM_bind_run _ _ (rdi_run t)).trans ?_
    refine (specM_bind_run _ _ (zeroExtend64_run _ _)).trans ?_
    refine (specM_bind_run _ _ hread).trans ?_
    refine (specM_bind_run _ _ hwrite).trans ?_
    refine (specM_bind_run _ _ rfl).trans ?_
    refine (specM_bind_run _ _ (hdfRun _ (by simp [Operand.write, dataAccess]))).trans ?_
    simp (config := { decide := true }) only [↓reduceIte]
    refine (specM_bind_run _ _ (rsi_run _)).trans ?_
    refine (specM_bind_run _ _ (hadd _ _ _)).trans ?_
    refine (specM_bind_run _ _ (writeRSI64_run _ _)).trans ?_
    refine (specM_bind_run _ _ (rdi_run _)).trans ?_
    refine (specM_bind_run _ _ (hadd _ _ _)).trans ?_
    refine (writeRDI64_run _ _).trans ?_
    simp only [movsDownSpec, Operand.read_reg_write_mem, Operand.read_reg_dataAccess,
      Operand.read_write_reg_of_ne _ (show (6 : BitVec 5) ≠ 7 by decide), ofInt_neg_div8,
      ← BitVec.sub_eq_add_neg]

/-- Direction-general `MOV_STRING` on any machine with a data model (`DF = 0` or `DF = 1`). -/
theorem mov_string_operation_dir_data {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] (t : X86.State σ) (h : DataModel.DataReady t)
    (hmode : In64BitMode t) (n : Nat) (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64)
    (ctx : Instruction_Context) (hseg : ctx.seg_prefix_present = false)
    (hm64 : ctx.is_mode64 = true)
    (hds : t.DS.is_code.isSome ∧ t.DS.is_64bit_mode_data_segment.isSome)
    (hes : t.ES.is_code.isSome ∧ t.ES.is_64bit_mode_data_segment.isSome)
    (hrd : DataReadable t (rsi.read t) (n / 8))
    (hwr : DataWritable t (rdi.read t) (n / 8)) :
    (X86.Instructions.Operations.MOV_STRING 64 n ctx).run t = (.ok (), movsDirSpec n t) := by
  by_cases hdf : dfBit t.RFLAGS = 0
  · simp only [movsDirSpec, hdf, ↓reduceIte]
    exact mov_string_operation_data t h hmode n hn ctx hseg hm64 hds hes hdf hrd hwr
  · have h1 : DirectionFlagSet t.RFLAGS :=
      (show ∀ b : BitVec 1, b ≠ 0 → b = 1 by decide) (dfBit t.RFLAGS) hdf
    simp only [movsDirSpec, hdf, ↓reduceIte]
    exact mov_string_operation_down_data t h hmode n hn ctx hseg hm64 hds hes h1 hrd hwr

theorem mov_string_operation_seg [Bindings] (t : RamState) (h : DataReady t) (hmode : In64BitMode t)
    (n : Nat) (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64) (ctx : Instruction_Context)
    (hseg : ctx.seg_prefix_present = true) (hsr : SegReady ctx.segment)
    (hes : t.ES = {userStackSegment with is_stack := some false})
    (hdf : DirectionFlagClear t.RFLAGS)
    (hsrc : (segBase ctx.segment + rsi.read t).toNat + n / 8 ≤ 2^32)
    (hdst : (rdi.read t).toNat + n / 8 ≤ 2^32)
    (hsrcMem : ∀ i, i < n / 8 →
      (t.external[segBase ctx.segment + rsi.read t + BitVec.ofNat 64 i]?).isSome)
    (hdstMem : ∀ i, i < n / 8 → (t.external[rdi.read t + BitVec.ofNat 64 i]?).isSome) :
    (X86.Instructions.Operations.MOV_STRING 64 n ctx).run t =
      (.ok (), movsSegSpec (segBase ctx.segment) n t) := by
  have hread := logicalMemRead_run_seg t h ctx.segment (rsi.read t) _ (hsr.access _) n hn
    .Memory_Read (.inl rfl) hsrc hsrcMem
  have hu : DataReady (dataAccess t "load") := h.dataAccess _
  have hwrite := logicalMemWrite_run (dataAccess t "load") hu false (rdi.read t) n hn
    ((Operand.mem (segBase ctx.segment + rsi.read t) : Operand n).read t) hdst hdstMem
  have hdfRun (u : RamState) (hu : u.RFLAGS = t.RFLAGS) :
      (X86.RFLAGS.DF : X86.Runtime.SpecM X86.Exception RamState (BitVec 1)).run u = (.ok 0, u) := by
    change (Except.ok (BitVec.extractLsb' 10 1 u.RFLAGS), u) = _
    rw [hu, show BitVec.extractLsb' 10 1 t.RFLAGS = dfBit t.RFLAGS from rfl, hdf]
  have hges : ∀ seg, Get_Effective_Segment ctx seg = .ok ctx.segment :=
    fun seg => getEffectiveSegment_run_of_seg ctx seg hseg
  unfold X86.Instructions.Operations.MOV_STRING
  simp only [hges]
  have hg (u : RamState) : (get : X86.Runtime.SpecM X86.Exception RamState RamState).run u =
      (.ok u, u) := rfl
  have hadd (x : BitVec 64) (k : Int) (u : RamState) :
      (liftM (Std.Bits.Add_int (n := 64) x k) :
        X86.Runtime.SpecM X86.Exception RamState (BitVec 64)).run u =
        (.ok (x + BitVec.ofInt 64 k), u) := rfl
  rcases hn with rfl | rfl | rfl | rfl <;>
  · simp (config := { decide := true }) only [assert_of_true, pure_bind, bitSlice_get_bits_self]
    rw [specM_bind_run _ _ (hg t)]
    refine (specM_bind_run _ _ rfl).trans ?_
    rw [specM_bind_run _ _ hmode]
    simp only [↓reduceIte]
    rw [specM_bind_run _ _ (hg t)]
    refine (specM_bind_run _ _ rfl).trans ?_
    refine (specM_bind_run _ _ (rsi_run t)).trans ?_
    refine (specM_bind_run _ _ (zeroExtend64_run _ _)).trans ?_
    refine (specM_bind_run _ _ (rdi_run t)).trans ?_
    refine (specM_bind_run _ _ (zeroExtend64_run _ _)).trans ?_
    rw [hes]
    refine (specM_bind_run _ _ hread).trans ?_
    refine (specM_bind_run _ _ hwrite).trans ?_
    refine (specM_bind_run _ _ rfl).trans ?_
    refine (specM_bind_run _ _ (hdfRun _ (by simp [Operand.write, dataAccess]))).trans ?_
    simp only [beq_self_eq_true, ↓reduceIte]
    refine (specM_bind_run _ _ (rsi_run _)).trans ?_
    refine (specM_bind_run _ _ (hadd _ _ _)).trans ?_
    refine (specM_bind_run _ _ (writeRSI64_run _ _)).trans ?_
    refine (specM_bind_run _ _ (rdi_run _)).trans ?_
    refine (specM_bind_run _ _ (hadd _ _ _)).trans ?_
    refine (writeRDI64_run _ _).trans ?_
    simp only [movsSegSpec, Operand.read_reg_write_mem, Operand.read_reg_dataAccess,
      Operand.read_write_reg_of_ne _ (show (6 : BitVec 5) ≠ 7 by decide), ofInt_div8]

theorem mov_string_operation_down [Bindings] (t : RamState) (h : DataReady t)
    (hmode : In64BitMode t)
    (n : Nat) (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64) (ctx : Instruction_Context)
    (hseg : ctx.seg_prefix_present = false) (hm64 : ctx.is_mode64 = true)
    (hds : t.DS = {userStackSegment with is_stack := some false})
    (hes : t.ES = {userStackSegment with is_stack := some false})
    (hdf : DirectionFlagSet t.RFLAGS)
    (hsrc : (rsi.read t).toNat + n / 8 ≤ 2^32)
    (hdst : (rdi.read t).toNat + n / 8 ≤ 2^32)
    (hsrcMem : ∀ i, i < n / 8 → (t.external[rsi.read t + BitVec.ofNat 64 i]?).isSome)
    (hdstMem : ∀ i, i < n / 8 → (t.external[rdi.read t + BitVec.ofNat 64 i]?).isSome) :
    (X86.Instructions.Operations.MOV_STRING 64 n ctx).run t = (.ok (), movsDownSpec n t) := by
  have hread := logicalMemRead_run t h false (rsi.read t) n hn .Memory_Read (.inl rfl)
    hsrc hsrcMem
  have hu : DataReady (dataAccess t "load") := h.dataAccess _
  have hwrite := logicalMemWrite_run (dataAccess t "load") hu false (rdi.read t) n hn
    ((Operand.mem (rsi.read t) : Operand n).read t) hdst hdstMem
  have hdfRun (u : RamState) (hu : u.RFLAGS = t.RFLAGS) :
      (X86.RFLAGS.DF : X86.Runtime.SpecM X86.Exception RamState (BitVec 1)).run u = (.ok 1, u) := by
    change (Except.ok (BitVec.extractLsb' 10 1 u.RFLAGS), u) = _
    rw [hu, show BitVec.extractLsb' 10 1 t.RFLAGS = dfBit t.RFLAGS from rfl, hdf]
  have hges : ∀ seg, Get_Effective_Segment ctx seg = .ok (nullDataSegment seg) :=
    fun seg => getEffectiveSegment_run ctx seg hseg hm64
  unfold X86.Instructions.Operations.MOV_STRING
  simp only [hges]
  have hg (u : RamState) : (get : X86.Runtime.SpecM X86.Exception RamState RamState).run u =
      (.ok u, u) := rfl
  have hadd (x : BitVec 64) (k : Int) (u : RamState) :
      (liftM (Std.Bits.Add_int (n := 64) x k) :
        X86.Runtime.SpecM X86.Exception RamState (BitVec 64)).run u =
        (.ok (x + BitVec.ofInt 64 k), u) := rfl
  rcases hn with rfl | rfl | rfl | rfl <;>
  · simp (config := { decide := true }) only [assert_of_true, pure_bind, bitSlice_get_bits_self]
    rw [specM_bind_run _ _ (hg t)]
    refine (specM_bind_run _ _ rfl).trans ?_
    rw [specM_bind_run _ _ hmode]
    simp only [↓reduceIte]
    rw [specM_bind_run _ _ (hg t)]
    refine (specM_bind_run _ _ rfl).trans ?_
    refine (specM_bind_run _ _ (rsi_run t)).trans ?_
    refine (specM_bind_run _ _ (zeroExtend64_run _ _)).trans ?_
    refine (specM_bind_run _ _ (rdi_run t)).trans ?_
    refine (specM_bind_run _ _ (zeroExtend64_run _ _)).trans ?_
    rw [hds, hes]
    refine (specM_bind_run _ _ hread).trans ?_
    refine (specM_bind_run _ _ hwrite).trans ?_
    refine (specM_bind_run _ _ rfl).trans ?_
    refine (specM_bind_run _ _ (hdfRun _ (by simp [Operand.write, dataAccess]))).trans ?_
    simp (config := { decide := true }) only [↓reduceIte]
    refine (specM_bind_run _ _ (rsi_run _)).trans ?_
    refine (specM_bind_run _ _ (hadd _ _ _)).trans ?_
    refine (specM_bind_run _ _ (writeRSI64_run _ _)).trans ?_
    refine (specM_bind_run _ _ (rdi_run _)).trans ?_
    refine (specM_bind_run _ _ (hadd _ _ _)).trans ?_
    refine (writeRDI64_run _ _).trans ?_
    simp only [movsDownSpec, Operand.read_reg_write_mem, Operand.read_reg_dataAccess,
      Operand.read_write_reg_of_ne _ (show (6 : BitVec 5) ≠ 7 by decide), ofInt_neg_div8,
      ← BitVec.sub_eq_add_neg]

theorem mov_string_operation_down_seg [Bindings] (t : RamState) (h : DataReady t)
    (hmode : In64BitMode t)
    (n : Nat) (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64) (ctx : Instruction_Context)
    (hseg : ctx.seg_prefix_present = true) (hsr : SegReady ctx.segment)
    (hes : t.ES = {userStackSegment with is_stack := some false})
    (hdf : DirectionFlagSet t.RFLAGS)
    (hsrc : (segBase ctx.segment + rsi.read t).toNat + n / 8 ≤ 2^32)
    (hdst : (rdi.read t).toNat + n / 8 ≤ 2^32)
    (hsrcMem : ∀ i, i < n / 8 →
      (t.external[segBase ctx.segment + rsi.read t + BitVec.ofNat 64 i]?).isSome)
    (hdstMem : ∀ i, i < n / 8 → (t.external[rdi.read t + BitVec.ofNat 64 i]?).isSome) :
    (X86.Instructions.Operations.MOV_STRING 64 n ctx).run t =
      (.ok (), movsDownSegSpec (segBase ctx.segment) n t) := by
  have hread := logicalMemRead_run_seg t h ctx.segment (rsi.read t) _ (hsr.access _) n hn
    .Memory_Read (.inl rfl) hsrc hsrcMem
  have hu : DataReady (dataAccess t "load") := h.dataAccess _
  have hwrite := logicalMemWrite_run (dataAccess t "load") hu false (rdi.read t) n hn
    ((Operand.mem (segBase ctx.segment + rsi.read t) : Operand n).read t) hdst hdstMem
  have hdfRun (u : RamState) (hu : u.RFLAGS = t.RFLAGS) :
      (X86.RFLAGS.DF : X86.Runtime.SpecM X86.Exception RamState (BitVec 1)).run u = (.ok 1, u) := by
    change (Except.ok (BitVec.extractLsb' 10 1 u.RFLAGS), u) = _
    rw [hu, show BitVec.extractLsb' 10 1 t.RFLAGS = dfBit t.RFLAGS from rfl, hdf]
  have hges : ∀ seg, Get_Effective_Segment ctx seg = .ok ctx.segment :=
    fun seg => getEffectiveSegment_run_of_seg ctx seg hseg
  unfold X86.Instructions.Operations.MOV_STRING
  simp only [hges]
  have hg (u : RamState) : (get : X86.Runtime.SpecM X86.Exception RamState RamState).run u =
      (.ok u, u) := rfl
  have hadd (x : BitVec 64) (k : Int) (u : RamState) :
      (liftM (Std.Bits.Add_int (n := 64) x k) :
        X86.Runtime.SpecM X86.Exception RamState (BitVec 64)).run u =
        (.ok (x + BitVec.ofInt 64 k), u) := rfl
  rcases hn with rfl | rfl | rfl | rfl <;>
  · simp (config := { decide := true }) only [assert_of_true, pure_bind, bitSlice_get_bits_self]
    rw [specM_bind_run _ _ (hg t)]
    refine (specM_bind_run _ _ rfl).trans ?_
    rw [specM_bind_run _ _ hmode]
    simp only [↓reduceIte]
    rw [specM_bind_run _ _ (hg t)]
    refine (specM_bind_run _ _ rfl).trans ?_
    refine (specM_bind_run _ _ (rsi_run t)).trans ?_
    refine (specM_bind_run _ _ (zeroExtend64_run _ _)).trans ?_
    refine (specM_bind_run _ _ (rdi_run t)).trans ?_
    refine (specM_bind_run _ _ (zeroExtend64_run _ _)).trans ?_
    rw [hes]
    refine (specM_bind_run _ _ hread).trans ?_
    refine (specM_bind_run _ _ hwrite).trans ?_
    refine (specM_bind_run _ _ rfl).trans ?_
    refine (specM_bind_run _ _ (hdfRun _ (by simp [Operand.write, dataAccess]))).trans ?_
    simp (config := { decide := true }) only [↓reduceIte]
    refine (specM_bind_run _ _ (rsi_run _)).trans ?_
    refine (specM_bind_run _ _ (hadd _ _ _)).trans ?_
    refine (specM_bind_run _ _ (writeRSI64_run _ _)).trans ?_
    refine (specM_bind_run _ _ (rdi_run _)).trans ?_
    refine (specM_bind_run _ _ (hadd _ _ _)).trans ?_
    refine (writeRDI64_run _ _).trans ?_
    simp only [movsDownSegSpec, Operand.read_reg_write_mem, Operand.read_reg_dataAccess,
      Operand.read_write_reg_of_ne _ (show (6 : BitVec 5) ≠ 7 by decide), ofInt_neg_div8,
      ← BitVec.sub_eq_add_neg]

theorem mov_string_operation_a32 [Bindings] (t : RamState) (h : DataReady t)
    (hmode : In64BitMode t) (n : Nat) (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64)
    (ctx : Instruction_Context)
    (hseg : ctx.seg_prefix_present = false) (hm64 : ctx.is_mode64 = true)
    (hds : t.DS = {userStackSegment with is_stack := some false})
    (hes : t.ES = {userStackSegment with is_stack := some false})
    (hdf : DirectionFlagClear t.RFLAGS)
    (hsrc : (rsi.read t).toNat + n / 8 < 2^32)
    (hdst : (rdi.read t).toNat + n / 8 < 2^32)
    (hsrcMem : ∀ i, i < n / 8 → (t.external[rsi.read t + BitVec.ofNat 64 i]?).isSome)
    (hdstMem : ∀ i, i < n / 8 → (t.external[rdi.read t + BitVec.ofNat 64 i]?).isSome) :
    (X86.Instructions.Operations.MOV_STRING 32 n ctx).run t = (.ok (), movsSpec n t) := by
  have hread := logicalMemRead_run t h false (rsi.read t) n hn .Memory_Read (.inl rfl)
    (by omega) hsrcMem
  have hu : DataReady (dataAccess t "load") := h.dataAccess _
  have hwrite := logicalMemWrite_run (dataAccess t "load") hu false (rdi.read t) n hn
    ((Operand.mem (rsi.read t) : Operand n).read t) (by omega) hdstMem
  have hdfRun (u : RamState) (hu : u.RFLAGS = t.RFLAGS) :
      (X86.RFLAGS.DF : X86.Runtime.SpecM X86.Exception RamState (BitVec 1)).run u = (.ok 0, u) := by
    change (Except.ok (BitVec.extractLsb' 10 1 u.RFLAGS), u) = _
    rw [hu, show BitVec.extractLsb' 10 1 t.RFLAGS = dfBit t.RFLAGS from rfl, hdf]
  have hges : ∀ seg, Get_Effective_Segment ctx seg = .ok (nullDataSegment seg) :=
    fun seg => getEffectiveSegment_run ctx seg hseg hm64
  have has : ((rsi.read t).setWidth 32).setWidth 64 = rsi.read t :=
    setWidth32_setWidth64_of_lt (by omega)
  have had : ((rdi.read t).setWidth 32).setWidth 64 = rdi.read t :=
    setWidth32_setWidth64_of_lt (by omega)
  unfold X86.Instructions.Operations.MOV_STRING
  simp only [hges]
  rcases hn with rfl | rfl | rfl | rfl <;>
  · simp (config := { decide := true }) only [assert_of_true, pure_bind,
      bitSliceGet_zero (N := 32) (by decide) (by decide), Int.reduceToNat]
    rw [specM_bind_run _ _ (get_run t)]
    refine (specM_bind_run _ _ rfl).trans ?_
    rw [specM_bind_run _ _ hmode]
    simp only [↓reduceIte]
    rw [specM_bind_run _ _ (get_run t)]
    refine (specM_bind_run _ _ rfl).trans ?_
    refine (specM_bind_run _ _ (rsi_run t)).trans ?_
    refine (specM_bind_run _ _ (zeroExtend32_run _ _)).trans ?_
    refine (specM_bind_run _ _ (rdi_run t)).trans ?_
    refine (specM_bind_run _ _ (zeroExtend32_run _ _)).trans ?_
    rw [has, had, hds, hes]
    refine (specM_bind_run _ _ hread).trans ?_
    refine (specM_bind_run _ _ hwrite).trans ?_
    refine (specM_bind_run _ _ rfl).trans ?_
    refine (specM_bind_run _ _ (hdfRun _ (by simp [Operand.write, dataAccess]))).trans ?_
    simp only [beq_self_eq_true, ↓reduceIte]
    refine (specM_bind_run _ _ (rsi_run _)).trans ?_
    refine (specM_bind_run _ _ (addInt32_run _ _ _)).trans ?_
    refine (specM_bind_run _ _ (writeRSI32_run _ _)).trans ?_
    refine (specM_bind_run _ _ (rdi_run _)).trans ?_
    refine (specM_bind_run _ _ (addInt32_run _ _ _)).trans ?_
    refine (writeRDI32_run _ _).trans ?_
    simp only [movsSpec, Operand.read_reg_write_mem, Operand.read_reg_dataAccess,
      Operand.read_write_reg_of_ne _ (show (6 : BitVec 5) ≠ 7 by decide), ofInt32_div8]
    rw [setWidth64_add_of_lt (by omega), setWidth64_add_of_lt (by omega)]

end X86Proofs
