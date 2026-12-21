import X86Proofs.Lift.Lockstep
import X86Proofs.Core.TheoremWithHoles
import X86Proofs.Lift.Lemma.Eval
import X86Proofs.CFG.Eval
import X86Proofs.Instructions.Jmp.Generated.R.Triple
import X86Proofs.Instructions.Jmp.Generated.M.Triple
import X86Proofs.Instructions.Push.Generated.M.Triple

/-!
# Step equations of the lifted IR

A block of a lifted program evaluates by `cfg_eval` (`CFG/Eval.lean`) to its transfer in a
word-level normal form: each value a `BitVec` expression of the block's arguments, each guard a
condition on the store, each store a `memStore` of the one before, named by a `let`
(`cfg_name_stores`). A lifted program states this for every block of at most a given number of
instructions as `block_<label>_eval`, a `theorem_by` (`Core/TheoremWithHoles.lean`) whose right
side `cfg_eval` computes (`args` the registers' vector, `#v[⟨64, rax⟩, …, .ofBool cf, …]`):

```lean
block_l101e_eval (code : CodeMap) (rax rcx … : BitVec 64) (cf … : Bool) … (mem : Ram) :
    program.runBlock (dialect code) ⟨.l101e, args, mem⟩ =
      if LoadOk mem rsp 8 then
        if LoadOk mem (rsp + 8) 8 ∧ (memLoad mem (rsp + 8) 64).toNat < 2^32 then
          .returned ⟨#v[⟨64, rax + rbx⟩, …, ⟨64, memLoad mem rsp 64⟩, ⟨64, rsp + 16⟩, …],
            some ⟨64, memLoad mem (rsp + 8) 64⟩, mem⟩
        else .stuck
      else .stuck
```

What `cfg_eval` uses here (simp set `cfg_eval`):

- **Operations.** `Op.eval_const`, `Op.eval_pure`, `Op.eval_out`, `Op.eval_expect`,
  `Op.eval_cut`; an `exec` by its effect's exec lemma, else (`Op.eval_exec`, low priority) by its
  `Guard`. `dialect_eval` applies before an operation is visited (`↓`), and so does a memory
  operand's exec lemma, so that it sees the precondition as the block writes it.
- **Effects** (`Lift/Generated/Values.lean` and the modules beside it): for each
  effect of the library that lifted programs use, a value lemma per output (`<effect>_<register>`,
  `<effect>_<flag>`, `<effect>_target`), stating the output in the effect's reads of its
  instruction state (`lift_value`: the library's flag functions, such as
  `(addSpec a b).snd.CF`; an effect that reads the flags, `inc`, `dec`, a shift or rotate, has its
  spec or flags function unfolded so that each flag reads only what it depends on; `imul`'s product
  and `mul`'s low half as `a * b`, `ofInt_toInt_mul`, `mulResult_fst`), and its exec lemma
  (`<effect>_exec`), the guard and the store after it from `Op.eval_exec_rip`, `_push`, `_load`,
  `_store` or `_ret` by its precondition: no guard and the store unchanged for an effect that
  writes no memory, `StoreOk` of the slot and a `memStore` for a push, a call or a store to a
  memory operand, `LoadOk` for a pop or a load (and the address below 4 GiB for a `ret`, an indirect
  call or a jump); an indirect call's or jump's guard that it goes to its target first
  (`Op.eval_exec_goesTo`, its `<effect>_rip`; for any memory); a `rep` string instruction's by
  `Lift/Rep.lean`. For an effect defined for any memory, the memory after a store or a
  read-modify-write (`<effect>_external`, for any memory), which a process's exec lemmas leave to
  it (`LinuxUserProofs/Lift/Eval.lean`); and the values of a process's SSE forms.
- **Instruction states.** `reduceOpState` writes `Op.state p reads args mem` as
  `stateOf p [(r, a), …] mem`, its registers (`EffectPart.reads`, `Reg.operands`) and operands
  paired; `read_stateOf_cons` reads a register off the entries, the first that names it
  (`Reg.read_write_gpr`, `Reg.read_write_flag`, `Reg.read_write_df`), so an instruction whose
  operands name one register twice reads it once. These lemmas are proved in `Lift/Lemma/Eval.lean`.
- **Values.** `Value.get_mk_setWidth`, `Value.truth_ofBool`, `BitVec.setWidth_eq`,
  `BitVec.setWidth_setWidth_of_le`: a 64-bit register read at 64 bits is the argument itself, at 32
  bits its `setWidth 32`, and a 32-bit result is `setWidth 64` of the 32-bit operation.
- **Guards.** An indirect call's or jump's target guard and its precondition's are one condition
  (`ite_ite_none`), the second with the literal target where the first equates it with the pointer
  read (`reduceEqAnd`: `memLoad mem 8192 64 = 4154 ∧ …`), so that its bound on the target is a
  literal below a literal power, decided (`reduceLtPow`, `BitVec.reduceToNat`) and dropped
  (`and_true`).
- **Literals.** Literal arithmetic folds (`BitVec.reduceAdd`, `BitVec.reduceAnd`, …,
  `BitVec.reduceRotateLeft`, `BitVec.reduceOfNat`, `Nat.reduceAdd`, …), a zero added or
  subtracted drops (`adc rdx, 0`'s `rdx + 0`: `add_zero_lit`, …), a register cleared by
  itself is zero (`xor ecx, ecx`: `xor_self_lit`, `sub_self_lit`), offsets on a
  value fold to one, added or subtracted as their sum's sign says (`reduceAddOffset`,
  `reduceSubOffset`: `rsp - 24 + 16` is `rsp - 8`), and a negative 32-bit displacement or
  immediate, sign-extended to 64 bits, is subtracted (`reduceAddNeg`, `reduceSubNeg`: `rbp - 88`);
  a narrower literal is data and stays as the instruction writes it (`add ebp, 0xd62f105d` adds
  `3593408605`). A carry's or borrow's literal operand stays a numeral inside the sum with the
  carry (`sbb rcx, -1` is `rcx - (18446744073709551615 + BitVec.ofNat 64 c.toNat)`).
- **Memory operands.** `AddrMode.addr` of a literal shape is its base register plus the
  displacement, the index shifted by the scale (`addr_base_d8`, …,
  `BitVec.shiftLeft_zero`), and RIP-relative the address after the instruction plus the
  displacement, which folds to a literal (`addr_rip`, the lengths of `AddrMode.tail`).
- **Edges and conditions.** `reduceRegMapArgs` writes an edge's `RegMap.args ρ n` as the literal
  vector of its `Reg.count` indices (an edge out of a label's entry, `RegMap.args (entryMap m) n`,
  first as `RegMap.args [] n` by `RegMap.args_entryMap`: each register as itself); `condOp`, `condFlags`,
  `flagsOf` unfold on a literal condition code, and `condHolds` of one is its case (`condHolds_15`:
  `!(f.ZF || f.SF != f.OF)`) before its flags are visited, so a `jcc`'s, a `cmov`'s or a `setcc`'s
  condition is a Boolean of the flags it reads, and only those are evaluated.
-/

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

/-! ### Operations -/

section Ops

variable {code : CodeMap} {p : BitVec 64} {mem : Ram}

@[cfg_eval] theorem Op.eval_const (v : Value) (args : Values Value 0) :
    Op.eval code (.const v) args mem = some (v, mem) := rfl

@[cfg_eval] theorem Op.eval_pure {n : Nat} (f : Vector Value n → Value) (args : Values Value n) :
    Op.eval code (.pure f) args mem = some (f args, mem) := rfl

@[cfg_eval] theorem Op.eval_out (e : RamState → Effect) (reads : List Reg) (o : EffectPart)
    (args : Values Value reads.length) :
    Op.eval code (.out p e reads o) args mem =
      some (o.value (e (Op.state p reads args mem)) (Op.state p reads args mem), mem) := rfl

@[cfg_eval] theorem Op.eval_expect (v : Value) (args : Values Value 1) :
    Op.eval code (.expect v) args mem = if args[0] = v then some (⟨1, 0⟩, mem) else none := rfl

@[cfg_eval] theorem Op.eval_cut (args : Values Value 0) : Op.eval code (.cut p) args mem = none :=
  rfl

open Classical in
/-- An `exec` by its guard, where its effect has no exec lemma. -/
@[cfg_eval low] theorem Op.eval_exec (pre : RamState → Prop) (e : RamState → Effect) (reads : List Reg)
    (args : Values Value reads.length) :
    Op.eval code (.exec p pre e reads) args mem =
      if Guard code pre e (Op.state p reads args mem) mem then
        some (⟨1, 0⟩, (applyWrites (Op.state p reads args mem)
          (e (Op.state p reads args mem)).writes).external)
      else none := rfl

variable {e : RamState → Effect} {R : List Reg} {args : Values Value R.length}

/-- The `exec` of an effect that writes no memory, whose precondition is RIP alone: it returns, and
the store stays. -/
theorem Op.eval_exec_rip (hmem : ∀ t, ∀ c ∈ (e t).components, c.isMem = false) :
    Op.eval code (.exec p (fun s => s.RIP = p) e R) args mem = some (⟨1, 0⟩, mem) := by
  simp only [Op.eval_exec, guard_rip (Op.state_RIP R args) (hmem _), ↓reduceIte,
    applyWrites_external_of_noMem _ fun w hw =>
      hmem _ _ (Effect.mem_components.mpr (.inl ⟨w, hw, rfl⟩)), Op.state_external]

/-- The `exec` of an effect that writes no memory, whose precondition is a load of the `len` bytes at
`addr` (a pop, a memory operand): it returns if they can be read (`LoadOk`), and the store stays. -/
theorem Op.eval_exec_load {addr : RamState → BitVec 64} {len : Nat}
    (hmem : ∀ t, ∀ c ∈ (e t).components, c.isMem = false) :
    Op.eval code (.exec p (LoadPre p addr len) e R) args mem =
      if LoadOk mem (addr (Op.state p R args mem)) len then some (⟨1, 0⟩, mem) else none := by
  rw [Op.eval_exec, applyWrites_external_of_noMem _ fun w hw =>
      hmem _ _ (Effect.mem_components.mpr (.inl ⟨w, hw, rfl⟩)), Op.state_external]
  rw [propext (guard_load_iff (Op.state_RIP R args) (Op.state_external R args) (hmem _))]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-- The `exec` of an effect whose only memory component is the `len` bytes at `addr`, its
precondition a store there (a push, a memory operand): it returns if they can be stored
(`StoreOk`), and the store gets the effect's writes. -/
theorem Op.eval_exec_store {codeLen len : Nat} {addr : RamState → BitVec 64}
    (hmem : ∀ t, (e t).components.filter Component.isMem = [.mem (addr t) len]) :
    Op.eval code (.exec p (StorePre p codeLen addr len) e R) args mem =
      if StoreOk code mem (addr (Op.state p R args mem)) len p codeLen then
        some (⟨1, 0⟩, (applyWrites (Op.state p R args mem) (e (Op.state p R args mem)).writes).external)
      else none := by
  rw [Op.eval_exec, propext (guard_store_iff (Op.state_RIP R args) (Op.state_external R args)
    (hmem _))]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-- The `exec` of a push of `v` (or a call): it returns if the eight bytes below RSP can be stored
(`StoreOk`), and the store gets `v` there. -/
theorem Op.eval_exec_push {len : Nat} {rip v : RamState → BitVec 64} :
    Op.eval code (.exec p (PushPre p len) (pushEffect rip v) R) args mem =
      if StoreOk code mem (pushAddr (Op.state p R args mem)) 8 p len then
        some (⟨1, 0⟩, memStore mem (pushAddr (Op.state p R args mem)) (v (Op.state p R args mem)))
      else none := by
  rw [Op.eval_exec_store fun t => by simp only [pushEffect_components]; rfl,
    applyWrites_pushEffect_external, Op.state_external]

/-- The `exec` of `push [am]` (`PushMemPre`): it returns if the eight bytes below RSP can be stored
(`StoreOk`) and the operand's eight bytes can be read (`LoadOk`), and the store gets the loaded
quadword below RSP. -/
theorem Op.eval_exec_pushMem {len : Nat} {am : AddrMode} :
    Op.eval code (.exec p (PushMemPre p len am) (pushM64Effect p len am) R) args mem =
      if StoreOk code mem (pushAddr (Op.state p R args mem)) 8 p len ∧
          LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 len)) 8 then
        some (⟨1, 0⟩, memStore mem (pushAddr (Op.state p R args mem))
          (memLoad mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 len)) 64))
      else none := by
  rw [Op.eval_exec, propext ((guard_and (pre := PushPre p len)
      (q := fun s => MemReadable s (am.addr s (p + BitVec.ofNat 64 len)) 8)).trans
      (and_congr (guard_store_iff (Op.state_RIP R args) (Op.state_external R args)
        (by simp only [pushM64Effect_components]; rfl))
        (loadOk_iff (Op.state_external R args)))),
    pushM64Effect, applyWrites_pushEffect_external, Operand.read_mem_external, Op.state_external]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-- The `exec` of a call through `target` that pushes `v` (`CallPre`): it returns if the eight bytes
below RSP can be stored (`StoreOk`) and the target is below 4 GiB, and the store gets `v` there. -/
theorem Op.eval_exec_call {len : Nat} {target v : RamState → BitVec 64} :
    Op.eval code (.exec p (CallPre p len target) (pushEffect target v) R) args mem =
      if StoreOk code mem (pushAddr (Op.state p R args mem)) 8 p len ∧
          (target (Op.state p R args mem)).toNat < 2^32 then
        some (⟨1, 0⟩, memStore mem (pushAddr (Op.state p R args mem)) (v (Op.state p R args mem)))
      else none := by
  rw [Op.eval_exec, propext ((guard_and (pre := PushPre p len)
      (q := fun s => (target s).toNat < 2^32)).trans (and_congr_left' (guard_store_iff
        (Op.state_RIP R args) (Op.state_external R args)
        (by simp only [pushEffect_components]; rfl)))),
    applyWrites_pushEffect_external, Op.state_external]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-- The `exec` of `call [am]` (`CallMemPre`): it returns if the eight bytes below RSP can be stored
(`StoreOk`), the pointer is below 4 GiB and its eight bytes can be read (`LoadOk`), and the store
gets the return address below RSP. -/
theorem Op.eval_exec_callMem {am : AddrMode} :
    Op.eval code (.exec p (CallMemPre p am)
        (callEffect (callMemPtr p am) (p + BitVec.ofNat 64 (callMemLen am))) R) args mem =
      if (StoreOk code mem (pushAddr (Op.state p R args mem)) 8 p (callMemLen am) ∧
            (callMemPtr p am (Op.state p R args mem)).toNat < 2^32) ∧
          LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 (callMemLen am))) 8 then
        some (⟨1, 0⟩, memStore mem (pushAddr (Op.state p R args mem))
          (p + BitVec.ofNat 64 (callMemLen am)))
      else none := by
  rw [Op.eval_exec, propext ((guard_and (pre := CallPre p (callMemLen am) (callMemPtr p am))
      (q := fun s => MemReadable s (am.addr s (p + BitVec.ofNat 64 (callMemLen am))) 8)).trans
      (and_congr ((guard_and (pre := PushPre p (callMemLen am))
        (q := fun s => (callMemPtr p am s).toNat < 2^32)).trans (and_congr_left' (guard_store_iff
          (Op.state_RIP R args) (Op.state_external R args)
          (by simp only [pushEffect_components]; rfl))))
        (loadOk_iff (Op.state_external R args)))),
    applyWrites_pushEffect_external, Op.state_external]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-- The `exec` of `call [am]` behind a REX prefix (`CallMemRexPre`), as `Op.eval_exec_callMem`'s at
the instruction's length with the prefix (`callMemRexLen`). -/
theorem Op.eval_exec_callMemRex {am : AddrMode} :
    Op.eval code (.exec p (CallMemRexPre p am)
        (callEffect (callMemRexPtr p am) (p + BitVec.ofNat 64 (callMemRexLen am))) R) args mem =
      if (StoreOk code mem (pushAddr (Op.state p R args mem)) 8 p (callMemRexLen am) ∧
            (callMemRexPtr p am (Op.state p R args mem)).toNat < 2^32) ∧
          LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 (callMemRexLen am)))
            8 then
        some (⟨1, 0⟩, memStore mem (pushAddr (Op.state p R args mem))
          (p + BitVec.ofNat 64 (callMemRexLen am)))
      else none := by
  rw [Op.eval_exec, propext ((guard_and (pre := CallPre p (callMemRexLen am) (callMemRexPtr p am))
      (q := fun s => MemReadable s (am.addr s (p + BitVec.ofNat 64 (callMemRexLen am))) 8)).trans
      (and_congr ((guard_and (pre := PushPre p (callMemRexLen am))
        (q := fun s => (callMemRexPtr p am s).toNat < 2^32)).trans (and_congr_left' (guard_store_iff
          (Op.state_RIP R args) (Op.state_external R args)
          (by simp only [pushEffect_components]; rfl))))
        (loadOk_iff (Op.state_external R args)))),
    applyWrites_pushEffect_external, Op.state_external]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-- The `exec` of `jmp r` (`JmpRegPre`), an effect that writes no memory: it returns if the target
is below 4 GiB, and the store stays. -/
theorem Op.eval_exec_jmpReg {r : BitVec 5} (hmem : ∀ t, ∀ c ∈ (e t).components, c.isMem = false) :
    Op.eval code (.exec p (JmpRegPre p r) e R) args mem =
      if ((Operand.reg r : Operand 64).read (Op.state p R args mem)).toNat < 2^32 then
        some (⟨1, 0⟩, mem)
      else none := by
  rw [Op.eval_exec, applyWrites_external_of_noMem _ fun w hw =>
      hmem _ _ (Effect.mem_components.mpr (.inl ⟨w, hw, rfl⟩)), Op.state_external,
    propext ((guard_and (pre := fun s => s.RIP = p)
      (q := fun s => ((Operand.reg r : Operand 64).read s).toNat < 2^32)).trans
      (and_iff_right (guard_rip (Op.state_RIP R args) (hmem _))))]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-- The `exec` of `jmp [am]` (`JmpMemPre`): it returns if the pointer's eight bytes can be read
(`LoadOk`) and it is below 4 GiB, and the store stays. -/
theorem Op.eval_exec_jmpMem {len : Nat} {am : AddrMode} :
    Op.eval code (.exec p (JmpMemPre p len am) (jmpM64Effect p len am) R) args mem =
      if LoadOk mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 len)) 8 ∧
          (memLoad mem (am.addr (Op.state p R args mem) (p + BitVec.ofNat 64 len)) 64).toNat <
            2^32 then
        some (⟨1, 0⟩, mem)
      else none := by
  have hmem : ∀ t : RamState, ∀ c ∈ (jmpM64Effect p len am t).components, c.isMem = false := by
    simp [Component.isMem]
  rw [Op.eval_exec, applyWrites_external_of_noMem _ fun w hw =>
      hmem _ _ (Effect.mem_components.mpr (.inl ⟨w, hw, rfl⟩)), Op.state_external,
    propext ((guard_and (pre := LoadPre p (fun s => am.addr s (p + BitVec.ofNat 64 len)) 8)
      (q := fun s => (jmpM64Effect p len am s).rip.toNat < 2^32)).trans
      (and_congr (guard_load_iff (Op.state_RIP R args) (Op.state_external R args) (hmem _))
        Iff.rfl))]
  simp only [jmpM64Effect, Operand.read_mem_external, Op.state_external]

/-- The `exec` of an indirect call or jump with its target fixed (`GoesTo`), on any memory: stuck
unless it goes to `t`, else the `exec` of its own precondition. Before the operation is visited
(`↓`), so that the precondition's own exec lemma sees it as the block writes it. -/
@[cfg_eval ↓] theorem Op.eval_exec_goesTo {σ : Type} [PhysicalMemory σ] [WriteGuard σ] {mem : σ}
    {e : X86.State σ → Effect} {pre : X86.State σ → Prop} {t : BitVec 64} :
    OpOn.eval code (.exec p (GoesTo pre e t) e R) args mem =
      if (e (Op.state p R args mem)).rip = t then OpOn.eval code (.exec p pre e R) args mem
      else none := by
  by_cases h : (e (Op.state p R args mem)).rip = t
  · have hg : Guard code (GoesTo pre e t) e (Op.state p R args mem) mem ↔
        Guard code pre e (Op.state p R args mem) mem :=
      ⟨fun ⟨⟨hp, _⟩, ha⟩ => ⟨hp, ha⟩, fun ⟨hp, ha⟩ => ⟨⟨hp, h⟩, ha⟩⟩
    simp only [h, ↓reduceIte, OpOn.eval]
    by_cases hp : Guard code pre e (Op.state p R args mem) mem
    · simp only [hp, hg.mpr hp, ↓reduceIte]
    · simp only [hp, mt hg.mp hp, ↓reduceIte]
  · have hg : ¬ Guard code (GoesTo pre e t) e (Op.state p R args mem) mem := fun hg => h hg.1.2
    simp only [h, ↓reduceIte, OpOn.eval, hg]

/-- The `exec` of a `ret`, an effect that writes no memory: it returns if the eight bytes at RSP
can be read (`LoadOk`) and the address they hold is below 4 GiB, and the store stays. -/
theorem Op.eval_exec_ret (hmem : ∀ t, ∀ c ∈ (e t).components, c.isMem = false) :
    Op.eval code (.exec p (RetPre p) e R) args mem =
      if LoadOk mem (stackPtr (Op.state p R args mem)) 8 ∧
          (memLoad mem (stackPtr (Op.state p R args mem)) 64).toNat < 2^32 then
        some (⟨1, 0⟩, mem)
      else none := by
  rw [Op.eval_exec, applyWrites_external_of_noMem _ fun w hw =>
      hmem _ _ (Effect.mem_components.mpr (.inl ⟨w, hw, rfl⟩)), Op.state_external]
  rw [propext (guard_ret_iff (Op.state_RIP R args) (Op.state_external R args) (hmem _))]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

end Ops

@[cfg_eval] theorem dialect_truth (code : CodeMap) (v : Value) :
    (dialect (σ := Ram) code).truth v = v.truth :=
  rfl

@[cfg_eval] theorem dialect_accepts (code : CodeMap) (guard tag : Value) :
    (dialect (σ := Ram) code).accepts guard tag = decide (guard = tag) := rfl

-- before the operation is visited, so that an exec lemma (`@[cfg_eval ↓]`) sees its memory
-- operand's address as the block writes it
attribute [cfg_eval ↓] dialect_eval

attribute [cfg_eval] cutBlock

/-! ### Byte registers without REX at a literal

A byte register an instruction without a REX prefix numbers by a literal (AL–BL 0–3, AH–BH 4–7,
`Operand.byteReg`) lives in register `byteRegGpr k` (`byteRegGpr_lit<k>`), and reads as its low byte
or its bits 8–15 (`Operand.read_byteReg_lit<k>`): what the value lemmas of the forms with such a
register and `cfg_eval` evaluate it with. -/

@[cfg_eval] theorem byteRegGpr_lit0 : byteRegGpr 0 = 0 := rfl
@[cfg_eval] theorem byteRegGpr_lit1 : byteRegGpr 1 = 1 := rfl
@[cfg_eval] theorem byteRegGpr_lit2 : byteRegGpr 2 = 2 := rfl
@[cfg_eval] theorem byteRegGpr_lit3 : byteRegGpr 3 = 3 := rfl
@[cfg_eval] theorem byteRegGpr_lit4 : byteRegGpr 4 = 0 := rfl
@[cfg_eval] theorem byteRegGpr_lit5 : byteRegGpr 5 = 1 := rfl
@[cfg_eval] theorem byteRegGpr_lit6 : byteRegGpr 6 = 2 := rfl
@[cfg_eval] theorem byteRegGpr_lit7 : byteRegGpr 7 = 3 := rfl

@[cfg_eval] theorem Operand.read_byteReg_lit0 {σ : Type} [PhysicalMemory σ] (t : X86.State σ) :
    (Operand.byteReg 0).read t = ((Reg.gpr 0).read t).get 8 := by
  simp [Operand.read_byteReg_get, byteRegGpr]

@[cfg_eval] theorem Operand.read_byteReg_lit1 {σ : Type} [PhysicalMemory σ] (t : X86.State σ) :
    (Operand.byteReg 1).read t = ((Reg.gpr 1).read t).get 8 := by
  simp [Operand.read_byteReg_get, byteRegGpr]

@[cfg_eval] theorem Operand.read_byteReg_lit2 {σ : Type} [PhysicalMemory σ] (t : X86.State σ) :
    (Operand.byteReg 2).read t = ((Reg.gpr 2).read t).get 8 := by
  simp [Operand.read_byteReg_get, byteRegGpr]

@[cfg_eval] theorem Operand.read_byteReg_lit3 {σ : Type} [PhysicalMemory σ] (t : X86.State σ) :
    (Operand.byteReg 3).read t = ((Reg.gpr 3).read t).get 8 := by
  simp [Operand.read_byteReg_get, byteRegGpr]

@[cfg_eval] theorem Operand.read_byteReg_lit4 {σ : Type} [PhysicalMemory σ] (t : X86.State σ) :
    (Operand.byteReg 4).read t = (((Reg.gpr 0).read t).get 64).extractLsb' 8 8 := by
  simp [Operand.read_byteReg_get, byteRegGpr]

@[cfg_eval] theorem Operand.read_byteReg_lit5 {σ : Type} [PhysicalMemory σ] (t : X86.State σ) :
    (Operand.byteReg 5).read t = (((Reg.gpr 1).read t).get 64).extractLsb' 8 8 := by
  simp [Operand.read_byteReg_get, byteRegGpr]

@[cfg_eval] theorem Operand.read_byteReg_lit6 {σ : Type} [PhysicalMemory σ] (t : X86.State σ) :
    (Operand.byteReg 6).read t = (((Reg.gpr 2).read t).get 64).extractLsb' 8 8 := by
  simp [Operand.read_byteReg_get, byteRegGpr]

@[cfg_eval] theorem Operand.read_byteReg_lit7 {σ : Type} [PhysicalMemory σ] (t : X86.State σ) :
    (Operand.byteReg 7).read t = (((Reg.gpr 3).read t).get 64).extractLsb' 8 8 := by
  simp [Operand.read_byteReg_get, byteRegGpr]

/-! ### Instruction states -/

namespace Eval

open Lean Meta

/-- The registers of `e`: a literal list, or `Reg.operands R F` or `o.reads R F`
(`EffectPart.reads`) of literal lists `R` and `F` and a literal output `o`. -/
partial def readsList? (e : Expr) : MetaM (Option (Array Expr)) := do
  if let some rs := CFG.Eval.listElements? e then return some rs
  let isFlag (r : Expr) : Bool := r.isAppOfArity ``Reg.flag 1
  let operands (R F : Expr) : MetaM (Option (Array Expr)) := do
    let some rs ← readsList? R | return none
    let some fs := CFG.Eval.listElements? F | return none
    return some (rs.filter (!isFlag ·) ++ fs.map (mkApp (mkConst ``Reg.flag) ·))
  match_expr e with
  | Reg.operands R F => operands R F
  | EffectPart.reads o R F =>
    let some rs ← readsList? R | return none
    let some ops ← operands R F | return none
    if o.isAppOfArity ``EffectPart.flag 1 && rs.any isFlag then
      return some (ops.push (mkApp (mkConst ``Reg.flag) o.appArg!))
    if o.isAppOfArity ``EffectPart.flag 1 || o.isAppOfArity ``EffectPart.reg 1 ||
        o.isAppOfArity ``EffectPart.regLow8 1 || o.isAppOf ``EffectPart.target then
      return some ops
    return none
  | filterDrop D L =>
    let some ds := CFG.Eval.listElements? D | return none
    let some ls ← readsList? L | return none
    let mut dropped : Array Nat := #[]
    for d in ds do
      let some ⟨_, v⟩ ← getBitVecValue? d | return none
      dropped := dropped.push v.toNat
    let mut out : Array Expr := #[]
    for r in ls do
      if r.isAppOfArity ``Reg.gpr 1 then
        if let some ⟨_, v⟩ ← getBitVecValue? r.appArg! then
          if dropped.contains v.toNat then continue
      out := out.push r
    return some out
  | _ => return none

/-- The literal vector of an edge's arguments `RegMap.args ρ n` (`Fin.ofNat n k` at each position:
the value `ρ` names for `i`, or for low-8 GPR `Reg.count + i`, or the position itself) for a
literal `ρ` of numerals. -/
def regMapArgs? (e : Expr) : MetaM (Option Expr) := do
  let_expr RegMap.args ρ n inst ← e | return none
  let some pairs := CFG.Eval.listElements? ρ | return none
  let mut map : Std.HashMap Nat Nat := {}
  for pr in pairs do
    let_expr Prod.mk _ _ i j := pr | return none
    let some i ← (evalNat i).run | return none
    let some j ← (evalNat j).run | return none
    unless map.contains i do map := map.insert i j
  let fin := mkApp (mkConst ``Fin) n
  let elems := (List.range Reg.count).toArray.map fun i =>
    let v := match map.get? i with
      | some j => j
      | none => if i < 16 then map.getD (Reg.count + i) i else i
    mkApp3 (mkConst ``Fin.ofNat) n inst (mkNatLit v)
  return some (← CFG.Eval.mkVectorLiteral fin (mkNatLit Reg.count) elems)

end Eval

open Lean Meta in
/-- `Op.state p reads args mem` for literal registers `reads` and operands `args`: the instruction
state `stateOf p [(r, a), …] mem` of the registers paired with the operands. -/
dsimproc [cfg_eval] reduceOpState (Op.state _ _ _ _) := fun e => do
  let_expr Op.state σ inst p reads _ args mem ← e | return .continue
  let some rs ← Eval.readsList? reads | return .continue
  let some vs ← CFG.Eval.vectorElements? args | return .continue
  let reg := mkConst ``Reg
  let value := mkConst ``Value
  let entries ← mkListLit (mkApp2 (mkConst ``Prod [0, 0]) reg value)
    ((rs.zip vs).toList.map fun (r, v) => mkApp4 (mkConst ``Prod.mk [0, 0]) reg value r v)
  return .done (mkApp5 (mkConst ``stateOf) σ inst p entries mem)

open Lean Meta in
/-- An edge's `RegMap.args ρ n` for a literal `ρ`: the literal vector of its `Reg.count` indices (an
edge out of a label's entry, `RegMap.args (entryMap m) n`, is `RegMap.args [] n` first, by
`RegMap.args_entryMap`). -/
dsimproc [cfg_eval] reduceRegMapArgs (RegMap.args _ _) := fun e => do
  let some e' ← Eval.regMapArgs? e | return .continue
  return .done e'

attribute [cfg_eval] RegMap.args_entryMap

/-- A low-byte output zero-extends the register's low 8 bits to 64 bits (`cfg_eval` rewrites
the inner output with the effect's existing value lemma, then drops the old upper 56 bits via
`setWidth_mergeGPR8` / `setWidth_mergeByteReg_*`). -/
@[cfg_eval] theorem EffectPart.value_regLow8 {σ : Type} [PhysicalMemory σ] (r : BitVec 5)
    (E : Effect) (t : X86.State σ) :
    (EffectPart.regLow8 r).value E t =
      ⟨64, (((EffectPart.reg (.gpr r)).value E t).get 8).setWidth 64⟩ := rfl

@[cfg_eval] theorem setWidth_mergeByteReg_0 (v : BitVec 8) (old : BitVec 64) :
    (mergeByteReg 0 v old).setWidth 8 = v := setWidth_mergeGPR8 v old
@[cfg_eval] theorem setWidth_mergeByteReg_1 (v : BitVec 8) (old : BitVec 64) :
    (mergeByteReg 1 v old).setWidth 8 = v := setWidth_mergeGPR8 v old
@[cfg_eval] theorem setWidth_mergeByteReg_2 (v : BitVec 8) (old : BitVec 64) :
    (mergeByteReg 2 v old).setWidth 8 = v := setWidth_mergeGPR8 v old
@[cfg_eval] theorem setWidth_mergeByteReg_3 (v : BitVec 8) (old : BitVec 64) :
    (mergeByteReg 3 v old).setWidth 8 = v := setWidth_mergeGPR8 v old

attribute [cfg_eval] read_stateOf_cons Reg.read_write_gpr Reg.read_write_flag Reg.read_write_df
  Value.get_mk_setWidth setWidth_mergeGPR8
  Reg.gpr.injEq Reg.flag.injEq stateOf_external stateOf_RIP Value.truth_ofBool BitVec.setWidth_eq
  BitVec.setWidth_setWidth_of_le eq_self_iff_true Option.getD_some Option.getD_none

/-! ### Conditions -/

attribute [cfg_eval] condOp condFlags flagsOf StatusFlags.set StatusFlags.get
  List.zip_cons_cons List.zip_nil_left List.zip_nil_right List.foldr_cons List.foldr_nil

-- before the flags are visited, so that only those the condition reads are evaluated
attribute [cfg_eval ↓] condHolds_0 condHolds_1 condHolds_2 condHolds_3 condHolds_4 condHolds_5
  condHolds_6 condHolds_7 condHolds_8 condHolds_9 condHolds_10 condHolds_11 condHolds_12
  condHolds_13 condHolds_14 condHolds_15

/-! ### Memory operands -/

attribute [cfg_eval] addr_base_none addr_base_d8 addr_base_d32
  addr_sib_none addr_sib_d8 addr_sib_d32 addr_index_none
  addr_index_d8 addr_index_d32 addr_rip addr_abs_none
  addr_abs_some AddrMode.tail_length_base AddrMode.tail_length_sib
  AddrMode.tail_length_rip AddrMode.tail_length_abs Disp.bytes_length_none Disp.bytes_length_d8
  Disp.bytes_length_d32 BitVec.shiftLeft_zero

/-! ### Literals -/

attribute [cfg_eval] Nat.reduceAdd Nat.reduceSub Nat.reduceMul BitVec.reduceOfNat
  BitVec.reduceAdd BitVec.reduceSub BitVec.reduceMul BitVec.reduceNeg BitVec.reduceAnd
  BitVec.reduceOr BitVec.reduceXOr BitVec.reduceNot BitVec.reduceHShiftLeft
  BitVec.reduceHShiftRight BitVec.reduceSShiftRight BitVec.reduceRotateLeft BitVec.reduceRotateRight
  BitVec.reduceToNat add_zero_lit zero_add_lit sub_zero_lit
  xor_self_lit sub_self_lit and_true ite_ite_none

open Lean Meta Simp in
/-- `n < b ^ k` for literals (a call's or jump's literal target below 4 GiB): decided, the power
left as written elsewhere (`(memLoad mem rsp 64).toNat < 2 ^ 32`). -/
simproc [cfg_eval] reduceLtPow ((_ : Nat) < _ ^ _) := fun e => do
  let_expr LT.lt _ _ a b ← e | return .continue
  let_expr HPow.hPow _ _ _ _ base k ← b | return .continue
  let some n ← Nat.fromExpr? a | return .continue
  let some x ← Nat.fromExpr? base | return .continue
  let some k ← Nat.fromExpr? k | return .continue
  if n < x ^ k then
    return .done { expr := mkConst ``True, proof? := some (← mkEqTrue (← mkDecideProof e)) }
  return .done { expr := mkConst ``False, proof? := some (← mkEqFalse (← mkDecideProof (mkNot e))) }

open Lean Meta Simp in
/-- `a = t ∧ q` for a literal `t` of 64 bits: `q` with `t` for `a` (`and_eq_subst`), so that an
indirect call's or jump's precondition bounds its target `t`, decided (`reduceLtPow`), not the
pointer it read (`(memLoad mem 8192 64).toNat < 2 ^ 32` beside `memLoad mem 8192 64 = 4154`). -/
simproc [cfg_eval] reduceEqAnd ((_ : BitVec 64) = _ ∧ _) := fun e => do
  let_expr And l q ← e | return .continue
  let_expr Eq ty a t ← l | return .continue
  if (← getBitVecValue? t).isNone then return .continue
  let body ← kabstract q a
  unless body.hasLooseBVars do return .continue
  let pf := mkApp4 (mkConst ``and_eq_subst [← getLevel ty]) ty a t (mkLambda `x .default ty body)
  return .visit { expr := mkAnd l (body.instantiate1 t), proof? := pf }

namespace Eval

open Lean Meta

/-- Whether a literal `c` of width `w` is written negated, `x - (2^w - c)` for `x + c`: a negative
32-bit displacement or immediate sign-extended to 64 bits (`2^64 - 2^31 ≤ c`). A narrower literal
is data, written as the instruction writes it (`add ebp, 0xd62f105d` adds `3593408605`). The
negation of a literal written negated, at most `2^31`, is not, so `reduceAddNeg` and `reduceSubNeg`
never undo each other (as they would on `2^(w-1)`, its own negation). -/
def isNegative (w c : Nat) : Bool := w == 64 && c ≥ 2 ^ 64 - 2 ^ 31

/-- The negation `c'` (`2^w - c`) of a literal `c` written negated (`isNegative`), and a proof that
`-c' = c`. -/
def negated? (c : Expr) : MetaM (Option (Expr × Expr)) := do
  let some ⟨w, v⟩ ← getBitVecValue? c | return none
  unless isNegative w v.toNat do return none
  let ty := mkApp (mkConst ``BitVec) (mkNatLit w)
  let c' ← mkNumeral ty (2 ^ w - v.toNat)
  return some (c', mkApp2 (mkConst ``Eq.refl [1]) ty c)

/-- `(x ± a) ± b` (`e`, its operation `add` or not) for literals `a` and `b`: `x + c` for the sum
`c` of `±a ± b`, or `x - c` when it is negative (`rsp - 8 - 8` as `rsp - 16`), and a proof
(`add_add_lit`, …); `x` itself when it is zero. -/
def offset? (e : Expr) (add : Bool) : MetaM (Option Simp.Result) := do
  let some ⟨w, b⟩ ← getBitVecValue? e.appArg! | return none
  let inner := e.appFn!.appArg!
  let some (x, a, inAdd) := (match_expr inner with
    | HAdd.hAdd _ _ _ _ x a => some (x, a, true)
    | HSub.hSub _ _ _ _ x a => some (x, a, false)
    | _ => none) | return none
  let some ⟨w', a'⟩ ← getBitVecValue? a | return none
  if w' != w || (← getBitVecValue? x).isSome then return none
  let signed (v : Nat) (pos : Bool) : Int := if pos then v else -(v : Int)
  let sum := signed a'.toNat inAdd + signed b.toNat add
  let ty := mkApp (mkConst ``BitVec) (mkNatLit w)
  let cl ← mkNumeral ty (sum % 2 ^ w).toNat
  let lemma := match inAdd, add with
    | true, true => ``add_add_lit | false, true => ``sub_add_lit
    | true, false => ``add_sub_lit | false, false => ``sub_sub_lit
  let h := mkApp2 (mkConst ``Eq.refl [1]) ty cl
  let pf := mkAppN (mkConst lemma) #[mkNatLit w, x, inner.appArg!, e.appArg!, cl, h]
  if sum % 2 ^ w == 0 then
    let zero := mkApp2 (mkConst ``BitVec.add_zero) (mkNatLit w) x
    return some { expr := x, proof? := ← mkEqTrans pf zero }
  if sum < 0 then
    let cl' ← mkNumeral ty ((-sum) % 2 ^ w).toNat
    let neg := mkApp5 (mkConst ``add_eq_sub_of_neg_eq) (mkNatLit w) x cl cl' h
    return some { expr := ← mkAppM ``HSub.hSub #[x, cl'], proof? := ← mkEqTrans pf neg }
  return some { expr := ← mkAppM ``HAdd.hAdd #[x, cl], proof? := pf }

end Eval

open Lean Meta Simp in
/-- `(x ± a) + b` for literals `a` and `b` as `x ± c` (`rsp - 24 + 16` as `rsp - 8`). -/
simproc [cfg_eval] reduceAddOffset ((_ : BitVec _) + _) := fun e => do
  let_expr HAdd.hAdd _ _ _ _ _ _ ← e | return .continue
  let some r ← Eval.offset? e true | return .continue
  return .visit r

open Lean Meta Simp in
/-- `(x ± a) - b` for literals `a` and `b` as `x ± c` (`rsp - 8 - 8` as `rsp - 16`). -/
simproc [cfg_eval] reduceSubOffset ((_ : BitVec _) - _) := fun e => do
  let_expr HSub.hSub _ _ _ _ _ _ ← e | return .continue
  let some r ← Eval.offset? e false | return .continue
  return .visit r

open Lean Meta Simp in
/-- `x + c` for a literal `c` written negated (`Eval.isNegative`) as `x - c'`, `c'` its negation
(`rbp - 88` for a displacement of `-88`); a literal `x` is left to `BitVec.reduceAdd`. -/
simproc [cfg_eval] reduceAddNeg ((_ : BitVec _) + _) := fun e => do
  let_expr HAdd.hAdd _ _ _ _ x c ← e | return .continue
  if (← getBitVecValue? x).isSome then return .continue
  let some (c', h) ← Eval.negated? c | return .continue
  let w := (← inferType x).appArg!
  return .visit { expr := ← mkAppM ``HSub.hSub #[x, c'],
                  proof? := mkApp5 (mkConst ``add_eq_sub_of_neg_eq) w x c c' h }

open Lean Meta Simp in
/-- `x - c` for a literal `c` written negated (`Eval.isNegative`) as `x + c'`, `c'` its negation
(`rax + 8` for `sub rax, -8`). -/
simproc [cfg_eval] reduceSubNeg ((_ : BitVec _) - _) := fun e => do
  let_expr HSub.hSub _ _ _ _ x c ← e | return .continue
  if (← getBitVecValue? x).isSome then return .continue
  let some (c', h) ← Eval.negated? c | return .continue
  let w := (← inferType x).appArg!
  return .visit { expr := ← mkAppM ``HAdd.hAdd #[x, c'],
                  proof? := mkApp5 (mkConst ``sub_eq_add_of_neg_eq) w x c c' h }

/-! ### Value lemmas -/

/-- `lift_value [defs]`: closes `lhs = ?rhs` for an output (or the `exec`) of an effect, `?rhs` the
output in the effect's reads of its instruction state (`Lift/Lemma/Read.lean`), by unfolding the
effect (`defs`) and `EffectPart.value`. -/
syntax "lift_value" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| lift_value $[[$ls,*]]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    `(tactic| (
      simp only [EffectPart.value, writtenValue, Reg.ofWrite?, List.findSome?_cons,
        List.findSome?_nil, Option.getD_some, Option.getD_none, Effect.flag, StatusFlagsOutcome.get,
        StatusFlagsOutcome.ofStatusFlags, StatusFlags.get, Operand.read_reg_get,
        Operand.read_df_get, Operand.read_mxcsr_get, stackPtr_get, pushAddr, stackTop,
        ofRFLAGS_eq_regs, Operand.read_mem_external, Reg.gpr.injEq, ↓reduceIte,
        BitVec.setWidth_eq, applyWrites_mem_external, applyWrites_mem_reg_external,
        Op.state_external, $ls,*]
      rfl))

namespace Eval

/-- What a step left unevaluated names (`lift_evaluated`): a block run by `Block.eval`'s equations
(an operation with no lemma: a guard of a precondition `cfg_eval` does not know), an operation's
guard, an effect's output, writes or components with no value lemma, an instruction state not
read off, a pointer not loaded. By name, as some are declared in modules this one does not import
(`ForAllInputs` on a process, `callMemPtr`). -/
def residues : List Lean.Name :=
  [``CFG.Block.eval, ``CFG.Dialect.eval, ``OpOn.eval, ``Guard, ``EffectPart.value, ``Op.state,
    ``stateOf, ``writtenValue, ``applyWrites, ``Write.apply, ``Effect.components, ``Effect.writes,
    ``Effect.rip, `X86Proofs.callMemPtr, `LinuxUserProofs.ForAllInputs]

end Eval

open Lean Meta Elab Tactic in
/-- `lift_evaluated`: after `cfg_eval`, in a goal `lhs = rhs` stating a block's step, fails unless
`lhs` is evaluated whole into the step equations' normal form: no constant of `Eval.residues` is
left in it (an operation `cfg_eval` has no lemma for leaves its block to `Block.eval`'s equations;
an output with no value lemma, `EffectPart.value` of the effect at its instruction state).
A lifted process's step equations use it after `cfg_eval`, so that a block taken to be evaluated
that is not fails to check. -/
elab "lift_evaluated" : tactic => withMainContext do
  let some (_, lhs, _) := (← instantiateMVars (← getMainTarget)).eq?
    | throwError "lift_evaluated: the goal is not an equation"
  for c in Eval.residues do
    if let some e := lhs.find? (·.isAppOf c) then
      throwError "lift_evaluated: the block is not evaluated whole: {c} is left, at{indentExpr e}"

/-- `lift_no_mem [lemmas]`: an effect writes no memory, from its `_components` lemma. -/
macro "lift_no_mem" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  intro t
  simp [$ls,*, Component.isMem]))

end X86Proofs.Lift
