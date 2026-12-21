import X86Proofs.VM.Thread
import X86Proofs.Lift.Low8

/-!
# Where a lifted function's block goes, on the machine

The per-instruction rules (`Lift/InstrOn.lean`) are generic in a block's labels and in what a
state after the block's last instruction is (`Reach`). For a lifted function
 the labels
are `Target`s and `Reach` is `ReachedV M code fc π ctx fn`: the machine is ready at a boundary,
with the image's code in memory, and the transfer's target is where the machine is
(`TransferAt`):

- a block of the function (`.local b`): RIP its address `π.blockAddr fc b`, the registers live
  there (`fn.live b`) its arguments;
- a function by name (`.fn g`): RIP the symbol's address `π.sym g`, the registers `g`'s declared
  signature passes (`(ctx.sigOf g).args`) its arguments, and, for a jump (a tail call), `g`
  returning every register the function's own returns fix;
- a function through a pointer (`.dyn`): RIP the address, the last argument (`dynAddr`), the
  ABI's registers (`FnSig.abi.args`) the callee's arguments, and, for a jump, the function's
  returns among the ABI's;
  a call or jump through a pointer whose target is known (found in the code or given) is one by
  name, the instruction's precondition fixing the pointer's value (`GoesTo`);
- a call: the callee as above, and its frame resuming at a block `k` of the function, guarded by
  `k`'s address, the registers live at `k` among those the callee's returns fix (`FrameAt`);
- a return: its tag RIP, the registers the function's signature returns (`fn.sig.ret`) its values.

The function sees the rest of the image only through its placement `π` and its callees' declared
signatures (`ctx : FnCtx`), so each function's instructions are checked on their own. A transfer
to the kernel (`.sys`, `.trap`, `.sigreturn`) is not reached by a machine step: a block that ends
in one is certified up to its kernel instruction (`BlockLockstep.kernel`, `VM/Instrs.lean`).

**The rules** discharge what the generic rules ask at a target from the function's addresses,
live registers and signatures, with Boolean side conditions on literals (`maskLe`) and address
equations (`Placement.add_eq_pc`): `InstrTail.br` (a block), `InstrTail.tailFn` (a function by
name), `InstrTail.callFn`, `InstrTail.callLocal`; `InstrLastInside.callDyn`, `.jmpDyn` (through a
pointer, the target the effect's `target` output), `InstrLastInside.callVia`, `.jmpVia` (through a
pointer whose target is a function by name, which the instruction's precondition fixes, `GoesTo`),
`InstrLastInside.ret`, `InstrLastInside.execBr`;
`InstrLast.jmp`, `InstrLast.jmpFn`, `InstrLast.jcc`. A cut is the generic `InstrLast.cut`, and a
mixed case (a `jcc` to another function) composes the generic cores (`InstrLast.jccWith`) with
these tails. They live in `X86Proofs.VM`; a lifted program names them `VM.InstrTail.br`, ….
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

variable {σ : Type}

/-- A function's view of the image: the declared signature of each function it calls or jumps to
by name. -/
structure FnCtx where
  sigOf : Sym → FnSig

/-- The address of instruction `j` of placed code plus `d` is instruction `j'`'s, when the offsets
say so (a closed computation on the code's literal offsets, `by decide`: two lookups in the balanced
table `fc.offsets`, `log n` steps each). -/
theorem Placement.add_eq_pc (π : Placement) (fc : FuncCode) {j j' : Nat} {d : BitVec 64}
    (h : BitVec.ofNat 64 (fc.offsets.get j) + d = BitVec.ofNat 64 (fc.offsets.get j')) :
    π.pc fc j + d = π.pc fc j' := by
  simp only [Placement.pc, BitVec.add_assoc, h]

/-- The addresses of a chunk of a block's instructions and of the chunks after it: `n` instructions
from `j` on, then the rest's from `j + n` on, the counts likewise (a lifted program's
`instrs_b<k>_<g>_pcs`, so that no proof compares a long block's addresses at once, and the
elaborator's recursion is as deep as a chunk, not as the block). -/
theorem Placement.pcs_cons {π : Placement} {fc : FuncCode} {j n : Nat} {xs ys : List (BitVec 64)}
    {cs c rest : List Nat}
    (hys : ys = (List.range rest.length).map fun i => π.pc fc (j + n + i))
    (hxs : xs = (List.range n).map (fun i => π.pc fc (j + i)) ++ ys)
    (hcs : cs = c ++ rest) (hc : c.length = n) :
    xs = (List.range cs.length).map fun i => π.pc fc (j + i) := by
  subst hys hxs hcs hc
  rw [List.length_append, List.range_add, List.map_append, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => by simp [Nat.add_assoc]

/-- A block's addresses from its counts (`BlockInstrs.pcs`), given them for a list equal to its
counts (a lifted program's chained `instrs_b<k>_pcs` and `instrs_b<k>_counts`). -/
theorem Placement.pcs_counts {Label : Type} {signature : Label → Nat} {n : Nat}
    {is : InstrsOn σ Label signature n} {cs : List Nat} {f : Nat → BitVec 64}
    (hc : is.counts = cs) (h : is.addresses = (List.range cs.length).map f) :
    is.addresses = (List.range is.counts.length).map f := by
  rw [hc]
  exact h

/-- Each register slot of the mask `m` matches the value of `args` at its block-argument slot, at
the state `u`: full-width equality for bits `0 .. Reg.count - 1` and low-8-bit GPR equality for
bits `Reg.count .. Reg.count + 15`. -/
def RegsAt (m : Nat) (args : CFG.Values Value Reg.count) (u : X86.State σ) [PhysicalMemory σ] :
    Prop :=
  ∀ i (h : i < Reg.count + 16), Live m i →
    Reg.slotMatches i (args[Reg.slotIndex i]'(Reg.slotIndex_lt h)) u

/-- The registers of a smaller mask are related too. -/
theorem RegsAt.mono [PhysicalMemory σ] {m m' : Nat} {args : CFG.Values Value Reg.count}
    {u : X86.State σ} (h : RegsAt m' args u) (hle : maskLe m m' = true) : RegsAt m args u :=
  fun i hi hlive => h i hi (maskLe_spec hle i hlive)

/-- A call's frame, at the function `fn` placed at `π`: it resumes at a block `k` of the function,
guarded by `k`'s address, and the registers live at `k` are among `ret`, those the callee's returns
fix. -/
def FrameAt (fc : FuncCode) (π : Placement) (fn : Func σ)
    (ret : Nat) (fr : CFG.StackFrame Value Target Target.sig Reg.count) : Prop :=
  ∃ k, fr.target = .local k ∧ fr.guard = some ⟨64, π.blockAddr fc k⟩ ∧
    maskLe (fn.live k) ret = true

section Reached

variable [PhysicalMemory σ] [MemoryLayout σ]

/-- Where a transfer of the function `fn`, placed at `π` with code `fc`, seeing the image through
`ctx`, is at the machine state `u`: RIP the target's address, the registers the target fixes its
arguments, the state's memory the store, and a call's frame one the VM pushes (see the module
doc). A transfer to the kernel, and a stuck one, are not. -/
def TransferAt (fc : FuncCode) (π : Placement) (ctx : FnCtx) (fn : Func σ) (u : X86.State σ) :
    CFG.Transfer Value σ Target Target.sig Reg.count → Prop
  | .jump ⟨.local b, args, m⟩ =>
    u.RIP = π.blockAddr fc b ∧ RegsAt (fn.live b) args u ∧ m = u.external
  | .jump ⟨.fn g, args, m⟩ =>
    u.RIP = π.sym g ∧ RegsAt (ctx.sigOf g).args args u ∧ m = u.external ∧
      maskLe fn.sig.ret (ctx.sigOf g).ret = true
  | .jump ⟨.dyn, args, m⟩ =>
    u.RIP = dynAddr args ∧ RegsAt FnSig.abi.args (dynArgs args) u ∧ m = u.external ∧
      maskLe fn.sig.ret FnSig.abi.ret = true
  | .call ⟨.local b, args, m⟩ fr =>
    u.RIP = π.blockAddr fc b ∧ RegsAt (fn.live b) args u ∧ m = u.external ∧
      FrameAt fc π fn fn.sig.ret fr
  | .call ⟨.fn g, args, m⟩ fr =>
    u.RIP = π.sym g ∧ RegsAt (ctx.sigOf g).args args u ∧ m = u.external ∧
      FrameAt fc π fn (ctx.sigOf g).ret fr
  | .call ⟨.dyn, args, m⟩ fr =>
    u.RIP = dynAddr args ∧ RegsAt FnSig.abi.args (dynArgs args) u ∧ m = u.external ∧
      FrameAt fc π fn FnSig.abi.ret fr
  | .returned o =>
    o.tag = some ⟨64, u.RIP⟩ ∧ RegsAt fn.sig.ret o.values u ∧ o.store = u.external
  | _ => False

/-- Where a block's transfer leaves the machine `M`, for the function `fn` placed at `π` in a
program whose code is `code`: ready at a boundary, with the code in memory, at the transfer's
target (`TransferAt`). The reach predicate of a lifted function's blocks (`InstrLast`). -/
def ReachedV (M : InstrMachine σ) (code : CodeMap) (fc : FuncCode) (π : Placement) (ctx : FnCtx)
    (fn : Func σ) (u : X86.State σ) (tr : CFG.Transfer Value σ Target Target.sig Reg.count) :
    Prop :=
  M.Ready code u ∧ CodeIn code u ∧ TransferAt fc π ctx fn u tr

end Reached

/-! ## The rules -/

section Rules

variable [PhysicalMemory σ] [MemoryLayout σ] [WriteGuard σ] {M : InstrMachine σ}
  {code blockCode : CodeMap} {fc : FuncCode} {π : Placement} {ctx : FnCtx} {fn : Func σ}
  {n : Nat}

/-- A fall-through or a jump into block `b` of the function, its precondition fixing its target
`p` (`InstrLastInside.exec`): its arguments are the registers, every register live at `b` known. -/
theorem InstrTail.br {ρ : RegMap} {p : BitVec 64} {b : Nat} [NeZero n]
    (haddr : π.blockAddr fc b = p) (hlive : maskLe (fn.live b) ρ.mask = true) :
    InstrTail M code (ReachedV M code fc π ctx fn) ρ p (.terminate (.br ⟨.local b, ρ.args n⟩)) :=
  InstrTail.brWith fun _ _ hrip hat hready hcode =>
    ⟨hready, hcode, hrip.trans haddr.symm, hat.args hlive, rfl⟩

/-- A fall-through or a jump into function `g` by name (a tail call): its arguments are the
registers, every register `g`'s declared signature passes known, and `g` returns every register
the function's returns fix. -/
theorem InstrTail.tailFn {ρ : RegMap} {p : BitVec 64} {g : Sym} [NeZero n]
    (haddr : π.sym g = p) (hlive : maskLe (ctx.sigOf g).args ρ.mask = true)
    (hret : maskLe fn.sig.ret (ctx.sigOf g).ret = true) :
    InstrTail M code (ReachedV M code fc π ctx fn) ρ p (.terminate (.br ⟨.fn g, ρ.args n⟩)) :=
  InstrTail.brWith fun _ _ hrip hat hready hcode =>
    ⟨hready, hcode, hrip.trans haddr.symm, hat.args hlive, rfl, hret⟩

/-- A call of function `g` by name ends the block, after the call instruction, at `g`'s address
`p`: the return address `ret` as a constant, and the IR's `call` of `g` with the registers, every
register `g`'s declared signature passes known, resuming at block `k` of the function, whose
address `ret` is and whose live registers `g`'s returns fix. -/
theorem InstrTail.callFn {ρ : RegMap} {p ret : BitVec 64} {g : Sym} {k : Nat}
    (haddr : π.sym g = p) (hcont : π.blockAddr fc k = ret)
    (hret : maskLe (fn.live k) (ctx.sigOf g).ret = true)
    (hlive : maskLe (ctx.sigOf g).args ρ.mask = true) :
    InstrTail M code (ReachedV M code fc π ctx fn) ρ p
      (.letOp (.const ⟨64, ret⟩) #v[] (.terminate (.call ⟨.fn g, ρ.args (n + 1)⟩
        { target := .local k, kept := #v[], arity := rfl, guard := some (Fin.last n) }))) :=
  InstrTail.callWith (signature := Target.sig) (cont := .local k) rfl
    fun _ _ hrip hat hready hcode =>
      ⟨hready, hcode, hrip.trans haddr.symm, (hat.push _).args hlive, rfl, k, rfl,
        by rw [hcont], hret⟩

/-- A call of block `b` of the function itself ends the block, after the call instruction, at `b`'s
address `p`: as `InstrTail.callFn`, the function's own returns fixing the registers live at the
continuation `k`. -/
theorem InstrTail.callLocal {ρ : RegMap} {p ret : BitVec 64} {b k : Nat}
    (haddr : π.blockAddr fc b = p) (hcont : π.blockAddr fc k = ret)
    (hret : maskLe (fn.live k) fn.sig.ret = true) (hlive : maskLe (fn.live b) ρ.mask = true) :
    InstrTail M code (ReachedV M code fc π ctx fn) ρ p
      (.letOp (.const ⟨64, ret⟩) #v[] (.terminate (.call ⟨.local b, ρ.args (n + 1)⟩
        { target := .local k, kept := #v[], arity := rfl, guard := some (Fin.last n) }))) :=
  InstrTail.callWith (signature := Target.sig) (cont := .local k) rfl
    fun _ _ hrip hat hready hcode =>
      ⟨hready, hcode, hrip.trans haddr.symm, (hat.push _).args hlive, rfl, k, rfl,
        by rw [hcont], hret⟩

omit [PhysicalMemory σ] [MemoryLayout σ] [WriteGuard σ] in
/-- The value of an effect's `target` output, as an address: the effect's next RIP. -/
theorem target_get (E : Effect) (t : X86.State σ) :
    (EffectPart.target.value E t).get 64 = E.rip := by
  simp [EffectPart.value, Value.get]

/-- A call through a pointer ends the block: the call instruction's `exec` operation, the machine's
run of it, the return address `ret` as a constant, and the IR's `call` of `.dyn` with the
registers and the instruction's next RIP (its `target` output, the value `jt`), every register the
ABI passes known, resuming at block `k` of the function, whose address `ret` is and whose live
registers the ABI's returns fix. -/
theorem InstrLastInside.callDyn {ρ ρ' : RegMap} {p ret : BitVec 64} {ib : List UInt8}
    {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {R : List Reg} {F : List StatusFlag}
    {cs : List Component} {outs : List (EffectPart × Nat)} {jt k : Nat}
    (facts : InstrFacts p pre e R F cs)
    (run : M.RunsEffect code blockCode p ib (Reg.operands R F) pre e)
    (htarget : (EffectPart.target, jt) ∈ outs) {args : Vector (Fin n) (Reg.operands R F).length}
    (hargs : operandsOk ρ (Reg.operands R F) args = true) (remap : remapOk ρ outs cs ρ' = true)
    (hjt : jt < n + 2) (hcont : π.blockAddr fc k = ret)
    (hret : maskLe (fn.live k) FnSig.abi.ret = true)
    (hlive : maskLe FnSig.abi.args ρ'.mask = true) :
    InstrLastInside M code blockCode (ReachedV M code fc π ctx fn) ρ e cs outs p ib
      (.letOp (.exec p pre e (Reg.operands R F)) args
        (.letOp (.const ⟨64, ret⟩) #v[]
          (.terminate (.call ⟨.dyn, ρ'.args (n + 2) ++ #v[(⟨jt, hjt⟩ : Fin (n + 2))]⟩
            { target := .local k, kept := #v[], arity := rfl,
              guard := some (Fin.last (n + 1)) })))) :=
  InstrLastInside.execWith facts run hargs remap
    fun regs v t u _ houts hrip hat hready hcode _ => by
    obtain ⟨-, hjn, hj⟩ := houts _ htarget
    have hval : ((regs.push v).push (⟨64, ret⟩ : Value))[jt] = EffectPart.target.value (e t) t := by
      rw [Vector.getElem_push_lt (by omega), Vector.getElem_push_lt hjn, hj]
    refine ⟨hready, hcode, ?_, ?_, rfl, k, rfl, ?_, hret⟩
    · show u.RIP = dynAddr (Values.select ((regs.push v).push (⟨64, ret⟩ : Value))
        (ρ'.args (n + 2) ++ #v[(⟨jt, hjt⟩ : Fin (n + 2))]))
      rw [dynAddr_select]
      show u.RIP = (((regs.push v).push (⟨64, ret⟩ : Value))[jt]).get 64
      rw [hval, target_get, hrip]
    · show RegsAt _ (dynArgs (Values.select ((regs.push v).push (⟨64, ret⟩ : Value))
        (ρ'.args (n + 2) ++ #v[(⟨jt, hjt⟩ : Fin (n + 2))]))) u
      rw [dynArgs_select]
      exact (hat.push _).args hlive
    · show some (((regs.push v).push (⟨64, ret⟩ : Value))[n + 1]) = _
      rw [Vector.getElem_push_eq, hcont]

/-- A jump through a pointer ends the block (a tail call): the jump instruction's `exec` operation,
the machine's run of it, and the IR's jump to `.dyn` with the registers and the instruction's next
RIP (its `target` output, the value `jt`), every register the ABI passes known, the function's
returns among the ABI's. -/
theorem InstrLastInside.jmpDyn {ρ ρ' : RegMap} {p : BitVec 64} {ib : List UInt8}
    {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {R : List Reg} {F : List StatusFlag}
    {cs : List Component} {outs : List (EffectPart × Nat)} {jt : Nat}
    (facts : InstrFacts p pre e R F cs)
    (run : M.RunsEffect code blockCode p ib (Reg.operands R F) pre e)
    (htarget : (EffectPart.target, jt) ∈ outs) {args : Vector (Fin n) (Reg.operands R F).length}
    (hargs : operandsOk ρ (Reg.operands R F) args = true) (remap : remapOk ρ outs cs ρ' = true)
    (hjt : jt < n + 1) (hret : maskLe fn.sig.ret FnSig.abi.ret = true)
    (hlive : maskLe FnSig.abi.args ρ'.mask = true) :
    InstrLastInside M code blockCode (ReachedV M code fc π ctx fn) ρ e cs outs p ib
      (.letOp (.exec p pre e (Reg.operands R F)) args
        (.terminate (.br ⟨.dyn, ρ'.args (n + 1) ++ #v[(⟨jt, hjt⟩ : Fin (n + 1))]⟩))) :=
  InstrLastInside.execWith facts run hargs remap
    fun regs v t u _ houts hrip hat hready hcode _ => by
    obtain ⟨-, hjn, hj⟩ := houts _ htarget
    refine ⟨hready, hcode, ?_, ?_, rfl, hret⟩
    · show u.RIP = dynAddr (Values.select (regs.push v)
        (ρ'.args (n + 1) ++ #v[(⟨jt, hjt⟩ : Fin (n + 1))]))
      rw [dynAddr_select]
      show u.RIP = ((regs.push v)[jt]).get 64
      rw [Vector.getElem_push_lt hjn, hj, target_get, hrip]
    · show RegsAt _ (dynArgs (Values.select (regs.push v)
        (ρ'.args (n + 1) ++ #v[(⟨jt, hjt⟩ : Fin (n + 1))]))) u
      rw [dynArgs_select]
      exact hat.args hlive

/-- The rest of a block after a jump table's jump (`InstrLastInside.jmpSwitch`), with `m` values in
scope: from every state the jump goes to, related by `ρ` to the values, its RIP the value `jt` and
each value `k` of `known` the address of the function's block `b` (`(k, b)`), ready at a boundary
with the code in memory, `ReachedV` holds of the state with the transfer of `tail`, if it is not
stuck. -/
def SwitchTail (M : InstrMachine σ) (code : CodeMap) (fc : FuncCode) (π : Placement) (ctx : FnCtx)
    (fn : Func σ) (ρ : RegMap) (jt : Nat) (known : List (Nat × Nat)) (m : Nat) (tail : Body σ m) :
    Prop :=
  ∀ (vals : Values Value m) (u : X86.State σ), At ρ vals u → M.Ready code u → CodeIn code u →
    (∃ h : jt < m, u.RIP = (vals[jt]).get 64) →
    (∀ kb ∈ known, ∃ h : kb.1 < m, vals[kb.1] = ⟨64, π.blockAddr fc kb.2⟩) →
    tail.eval (dialect code) vals u.external ≠ .stuck →
      ReachedV M code fc π ctx fn u (tail.eval (dialect code) vals u.external)

/-- A constant for block `b`'s address in front of the rest of the block (`SwitchTail`). -/
theorem SwitchTail.const {ρ : RegMap} {jt m b : Nat} {known : List (Nat × Nat)}
    {tail : Body σ (m + 1)}
    (h : SwitchTail M code fc π ctx fn ρ jt ((m, b) :: known) (m + 1) tail) :
    SwitchTail M code fc π ctx fn ρ jt known m
      (.letOp (.const ⟨64, π.blockAddr fc b⟩) #v[] tail) := by
  intro vals u hat hready hcode hjt hknown hns
  have heval : (Block.letOp (.const ⟨64, π.blockAddr fc b⟩) #v[] tail : Body σ m).eval
      (dialect code) vals u.external =
      tail.eval (dialect code) (vals.push ⟨64, π.blockAddr fc b⟩) u.external := by
    simp [Block.eval, dialect_eval, OpOn.eval]
  rw [heval] at hns ⊢
  obtain ⟨hlt, hv⟩ := hjt
  refine h _ u (hat.push _) hready hcode ⟨by omega, by rw [Vector.getElem_push_lt hlt]; exact hv⟩
    ?_ hns
  intro kb hkb
  rcases List.mem_cons.mp hkb with rfl | hkb
  · exact ⟨by simp, by simp⟩
  · obtain ⟨hk, hkv⟩ := hknown kb hkb
    exact ⟨by omega, by rw [Vector.getElem_push_lt hk]; exact hkv⟩

/-- The jump table's `switch` of the value `jt` among keys (`SwitchTail`): each case `(k, b)` of
`blocks` jumps to block `b` with the registers, every register live at `b` known, the key `k` a
value `known` gives `b`'s address. -/
theorem SwitchTail.switch {ρ : RegMap} {jt m : Nat} [NeZero m] {known : List (Nat × Nat)}
    (value : Fin m) (blocks : List (Fin m × Nat)) (hvalue : value.val = jt)
    (hknown : ∀ kb ∈ blocks, (kb.1.val, kb.2) ∈ known)
    (hlive : ∀ kb ∈ blocks, maskLe (fn.live kb.2) ρ.mask = true) :
    SwitchTail M code fc π ctx fn ρ jt known m
      (.terminate (.switch value (blocks.map fun kb => (kb.1, ⟨.local kb.2, ρ.args m⟩)))) := by
  intro vals u hat hready hcode hjt hkeys hns
  simp only [Block.eval, Terminator.eval] at hns ⊢
  by_cases hnone : (blocks.map fun kb => ((kb.1, ⟨.local kb.2, ρ.args m⟩) :
      Fin m × Edge Target Target.sig m)).find?
      (fun c => (dialect (σ := σ) code).equal vals[c.1] vals[value]) = none
  · rw [hnone] at hns
    contradiction
  obtain ⟨pair, hfind0⟩ := Option.ne_none_iff_exists.mp hnone
  have hfind := hfind0.symm
  rcases pair with ⟨key, edge⟩
  have hmem : (key, edge) ∈ blocks.map fun kb => ((kb.1, ⟨.local kb.2, ρ.args m⟩) :
      Fin m × Edge Target Target.sig m) := by
    obtain ⟨_, ⟨i, hi, heq, _⟩⟩ := List.find?_eq_some_iff_getElem.mp hfind
    exact List.mem_of_getElem (i := i) (h := hi) heq
  have hkey : vals[key] = vals[value] := by
    apply of_decide_eq_true
    simpa [X86Proofs.Lift.dialect] using List.find?_some hfind
  rw [hfind]
  obtain ⟨kb, hkb, hpair⟩ := List.mem_map.mp hmem
  simp only [Prod.mk.injEq] at hpair
  obtain ⟨rfl, rfl⟩ := hpair
  obtain ⟨hk, hkv⟩ := hkeys _ (hknown kb hkb)
  obtain ⟨hj, hrip⟩ := hjt
  have haddr : π.blockAddr fc kb.2 = u.RIP := by
    subst hvalue
    dsimp only at hkv
    simp only [Fin.getElem_fin] at hkey hkv hrip
    rw [hrip, ← hkey, hkv]
    simp [Value.get]
  exact (InstrTail.br (M := M) (code := code) (ctx := ctx) haddr (hlive kb hkb)) vals u rfl hat
    hready hcode (by simp [Block.eval, Terminator.eval])

/-- A jump table's jump ends the block: the instruction's `exec` operation, the machine's run of it,
and the rest of the block (`SwitchTail`), from its target (its `target` output, the value `jt`):
a constant for each case's block address (`SwitchTail.const`) and the `switch` of the target among
them (`SwitchTail.switch`). -/
theorem InstrLastInside.jmpSwitch {ρ ρ' : RegMap} {p : BitVec 64} {ib : List UInt8}
    {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {R : List Reg} {F : List StatusFlag}
    {cs : List Component} {outs : List (EffectPart × Nat)} {jt : Nat}
    (facts : InstrFacts p pre e R F cs)
    (run : M.RunsEffect code blockCode p ib (Reg.operands R F) pre e)
    (htarget : (EffectPart.target, jt) ∈ outs) {args : Vector (Fin n) (Reg.operands R F).length}
    (hargs : operandsOk ρ (Reg.operands R F) args = true) (remap : remapOk ρ outs cs ρ' = true)
    {tail : Body σ (n + 1)} (htail : SwitchTail M code fc π ctx fn ρ' jt [] (n + 1) tail) :
    InstrLastInside M code blockCode (ReachedV M code fc π ctx fn) ρ e cs outs p ib
      (.letOp (.exec p pre e (Reg.operands R F)) args tail) :=
  InstrLastInside.execWith facts run hargs remap
    fun regs v t u _ houts hrip hat hready hcode hns => by
    obtain ⟨-, hjn, hj⟩ := houts _ htarget
    refine htail (regs.push v) u hat hready hcode ⟨by omega, ?_⟩ (by simp) hns
    rw [Vector.getElem_push_lt hjn, hj, target_get, hrip]

/-- An indirect jump to a listed local block. An unlisted machine RIP makes the VM stuck. -/
theorem InstrLastInside.jmpTable {ρ ρ' : RegMap} {p : BitVec 64} {ib : List UInt8}
    {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {R : List Reg} {F : List StatusFlag}
    {cs : List Component} {outs : List (EffectPart × Nat)} {jt : Nat} {blocks : List Nat}
    (facts : InstrFacts p pre e R F cs)
    (run : M.RunsEffect code blockCode p ib (Reg.operands R F) pre e)
    (htarget : (EffectPart.target, jt) ∈ outs) {args : Vector (Fin n) (Reg.operands R F).length}
    (hargs : operandsOk ρ (Reg.operands R F) args = true) (remap : remapOk ρ outs cs ρ' = true)
    (hjt : jt < n + 1) (hlive : blocks.all (fun b => maskLe (fn.live b) ρ'.mask) = true) :
    InstrLastInside M code blockCode (ReachedV M code fc π ctx fn) ρ e cs outs p ib
      (.letOp (.exec p pre e (Reg.operands R F)) args
        (.terminate (.switchBr ⟨jt, hjt⟩ (tableEdges π fc blocks (ρ'.args (n + 1)))))) :=
  InstrLastInside.execWith facts run hargs remap
    fun regs v t u _ houts hrip hat hready hcode hns => by
      obtain ⟨_, hjn, hj⟩ := houts _ htarget
      simp only [Block.eval, Terminator.eval] at hns ⊢
      split at hns
      · rename_i edge he
        have hm := mem_of_lookup_edge he
        obtain ⟨b, hb, eq⟩ := List.mem_map.mp hm
        obtain ⟨hkey, rfl⟩ := Prod.mk.inj eq
        refine ⟨hready, hcode, ?_, hat.args (List.all_eq_true.mp hlive b hb), rfl⟩
        apply BitVec.eq_of_toNat_eq
        change (π.blockAddr fc b).toNat = (((regs.push v)[jt]).get 64).toNat at hkey
        rw [Vector.getElem_push_lt hjn, hj, target_get, ← hrip] at hkey
        exact hkey.symm
      · exact False.elim (hns rfl)

/-- A checked indirect tail transfer to a listed function. -/
theorem InstrLastInside.jmpTargets {ρ ρ' : RegMap} {p : BitVec 64} {ib : List UInt8}
    {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {R : List Reg} {F : List StatusFlag}
    {cs : List Component} {outs : List (EffectPart × Nat)} {jt : Nat} {names : List Sym}
    (facts : InstrFacts p pre e R F cs)
    (run : M.RunsEffect code blockCode p ib (Reg.operands R F) pre e)
    (htarget : (EffectPart.target, jt) ∈ outs) {args : Vector (Fin n) (Reg.operands R F).length}
    (hargs : operandsOk ρ (Reg.operands R F) args = true) (remap : remapOk ρ outs cs ρ' = true)
    (hjt : jt < n + 1) (hlive : names.all (fun g => maskLe (ctx.sigOf g).args ρ'.mask) = true)
    (hret : names.all (fun g => maskLe fn.sig.ret (ctx.sigOf g).ret) = true) :
    InstrLastInside M code blockCode (ReachedV M code fc π ctx fn) ρ e cs outs p ib
      (.letOp (.exec p pre e (Reg.operands R F)) args
        (.terminate (.switchBr ⟨jt, hjt⟩ (functionEdges π names (ρ'.args (n + 1)))))) :=
  InstrLastInside.execWith facts run hargs remap
    fun regs v t u _ houts hrip hat hready hcode hns => by
      obtain ⟨_, hjn, hj⟩ := houts _ htarget
      simp only [Block.eval, Terminator.eval] at hns ⊢
      split at hns
      · rename_i edge he
        have hm := mem_of_lookup_edge he
        obtain ⟨g, hg, eq⟩ := List.mem_map.mp hm
        obtain ⟨hkey, rfl⟩ := Prod.mk.inj eq
        refine ⟨hready, hcode, ?_, hat.args (List.all_eq_true.mp hlive g hg), rfl,
          List.all_eq_true.mp hret g hg⟩
        apply BitVec.eq_of_toNat_eq
        change (π.sym g).toNat = (((regs.push v)[jt]).get 64).toNat at hkey
        rw [Vector.getElem_push_lt hjn, hj, target_get, ← hrip] at hkey
        exact hkey.symm
      · exact False.elim (hns rfl)

/-- A checked call to a listed function, pushing its guarded continuation. -/
theorem InstrLastInside.callTargets {ρ ρ' : RegMap} {p ret : BitVec 64} {ib : List UInt8}
    {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {R : List Reg} {F : List StatusFlag}
    {cs : List Component} {outs : List (EffectPart × Nat)} {jt k : Nat} {names : List Sym}
    (facts : InstrFacts p pre e R F cs)
    (run : M.RunsEffect code blockCode p ib (Reg.operands R F) pre e)
    (htarget : (EffectPart.target, jt) ∈ outs) {args : Vector (Fin n) (Reg.operands R F).length}
    (hargs : operandsOk ρ (Reg.operands R F) args = true) (remap : remapOk ρ outs cs ρ' = true)
    (hjt : jt < n + 2) (hcont : π.blockAddr fc k = ret)
    (hlive : names.all (fun g => maskLe (ctx.sigOf g).args ρ'.mask) = true)
    (hret : names.all (fun g => maskLe (fn.live k) (ctx.sigOf g).ret) = true) :
    InstrLastInside M code blockCode (ReachedV M code fc π ctx fn) ρ e cs outs p ib
      (.letOp (.exec p pre e (Reg.operands R F)) args
        (.letOp (.const ⟨64, ret⟩) #v[]
          (.terminate (.switchCall ⟨jt, hjt⟩ (functionEdges π names (ρ'.args (n + 2)))
            { target := .local k, kept := #v[], arity := rfl, guard := some (Fin.last (n + 1)) })))) :=
  InstrLastInside.execWith facts run hargs remap
    fun regs v t u _ houts hrip hat hready hcode hns => by
      obtain ⟨_, hjn, hj⟩ := houts _ htarget
      simp only [Block.eval, Terminator.eval, dialect, OpOn.eval] at hns ⊢
      split at hns
      · rename_i edge he
        have hm := mem_of_lookup_edge he
        obtain ⟨g, hg, eq⟩ := List.mem_map.mp hm
        obtain ⟨hkey, rfl⟩ := Prod.mk.inj eq
        refine ⟨hready, hcode, ?_, (hat.push _).args (List.all_eq_true.mp hlive g hg), rfl,
          k, rfl, ?_, List.all_eq_true.mp hret g hg⟩
        · apply BitVec.eq_of_toNat_eq
          change (π.sym g).toNat = ((((regs.push v).push (⟨64, ret⟩ : Value))[jt]).get 64).toNat at hkey
          rw [Vector.getElem_push_lt (by omega), Vector.getElem_push_lt hjn, hj, target_get, ← hrip] at hkey
          exact hkey.symm
        · change some (((regs.push v).push (⟨64, ret⟩ : Value))[n + 1]) = _
          rw [Vector.getElem_push_eq, hcont]
      · exact False.elim (hns rfl)

/-- A call through a pointer whose target is function `g`, which the instruction's precondition
fixes (`GoesTo`: the pointer's value is known, found in the code or given), ends the block
as a call of `g` by name: the call instruction's `exec` operation, the machine's run of it, the
return address `ret` as a constant, and the IR's `call` of `g` with the registers, every register
`g`'s declared signature passes known, resuming at block `k` of the function, whose address `ret`
is and whose live registers `g`'s returns fix (`InstrTail.callFn`). `g`'s own signature applies,
not the ABI's (`callDyn`). -/
theorem InstrLastInside.callVia {ρ ρ' : RegMap} {p ret : BitVec 64} {ib : List UInt8}
    {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {R : List Reg} {F : List StatusFlag}
    {cs : List Component} {outs : List (EffectPart × Nat)} {g : Sym} {k : Nat}
    (facts : InstrFacts p (GoesTo pre e (π.sym g)) e R F cs)
    (run : M.RunsEffect code blockCode p ib (Reg.operands R F) (GoesTo pre e (π.sym g)) e)
    {args : Vector (Fin n) (Reg.operands R F).length}
    (hargs : operandsOk ρ (Reg.operands R F) args = true) (remap : remapOk ρ outs cs ρ' = true)
    (hcont : π.blockAddr fc k = ret) (hret : maskLe (fn.live k) (ctx.sigOf g).ret = true)
    (hlive : maskLe (ctx.sigOf g).args ρ'.mask = true) :
    InstrLastInside M code blockCode (ReachedV M code fc π ctx fn) ρ e cs outs p ib
      (.letOp (.exec p (GoesTo pre e (π.sym g)) e (Reg.operands R F)) args
        (.letOp (.const ⟨64, ret⟩) #v[]
          (.terminate (.call ⟨.fn g, ρ'.args (n + 2)⟩
            { target := .local k, kept := #v[], arity := rfl,
              guard := some (Fin.last (n + 1)) })))) :=
  InstrLastInside.exec facts run (fun _ h => h.2) hargs remap
    (InstrTail.callFn rfl hcont hret hlive)

/-- A jump through a pointer whose target is function `g`, which the instruction's precondition
fixes (`GoesTo`), ends the block as a tail call of `g` by name: the jump instruction's `exec`
operation, the machine's run of it, and the IR's jump to `g` with the registers, every register
`g`'s declared signature passes known, `g` returning every register the function's returns fix
(`InstrTail.tailFn`). -/
theorem InstrLastInside.jmpVia {ρ ρ' : RegMap} {p : BitVec 64} {ib : List UInt8}
    {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {R : List Reg} {F : List StatusFlag}
    {cs : List Component} {outs : List (EffectPart × Nat)} {g : Sym}
    (facts : InstrFacts p (GoesTo pre e (π.sym g)) e R F cs)
    (run : M.RunsEffect code blockCode p ib (Reg.operands R F) (GoesTo pre e (π.sym g)) e)
    {args : Vector (Fin n) (Reg.operands R F).length}
    (hargs : operandsOk ρ (Reg.operands R F) args = true) (remap : remapOk ρ outs cs ρ' = true)
    (hlive : maskLe (ctx.sigOf g).args ρ'.mask = true)
    (hret : maskLe fn.sig.ret (ctx.sigOf g).ret = true) :
    InstrLastInside M code blockCode (ReachedV M code fc π ctx fn) ρ e cs outs p ib
      (.letOp (.exec p (GoesTo pre e (π.sym g)) e (Reg.operands R F)) args
        (.terminate (.br ⟨.fn g, ρ'.args (n + 1)⟩))) :=
  InstrLastInside.exec facts run (fun _ h => h.2) hargs remap (InstrTail.tailFn rfl hlive hret)

/-- The last instruction ending the block with a return (`ret`): its `exec` operation, the
machine's run of it, and the block's `ret`, tagged with the instruction's next RIP (its `target`
output) and returning the registers, every register the function's signature returns known. -/
theorem InstrLastInside.ret {ρ ρ' : RegMap} {p : BitVec 64} {ib : List UInt8}
    {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {R : List Reg} {F : List StatusFlag}
    {cs : List Component} {outs : List (EffectPart × Nat)} {jt : Nat}
    (facts : InstrFacts p pre e R F cs)
    (run : M.RunsEffect code blockCode p ib (Reg.operands R F) pre e)
    (htarget : (EffectPart.target, jt) ∈ outs) {args : Vector (Fin n) (Reg.operands R F).length}
    (hargs : operandsOk ρ (Reg.operands R F) args = true) (remap : remapOk ρ outs cs ρ' = true)
    (hlive : maskLe fn.sig.ret ρ'.mask = true) (hjt : jt < n + 1) :
    InstrLastInside M code blockCode (ReachedV M code fc π ctx fn) ρ e cs outs p ib
      (.letOp (.exec p pre e (Reg.operands R F)) args
        (.terminate (.ret (ρ'.args (n + 1)) (some ⟨jt, hjt⟩)))) :=
  InstrLastInside.retWith facts run htarget hargs remap hjt fun _ _ hat hready hcode =>
    ⟨hready, hcode, rfl, hat.args hlive, rfl⟩

/-- The last instruction's `exec` operation followed by a branch on one of its outputs `o` (held by
the value `jc`, computed before the `exec`): the machine's run of the instruction goes to `taken`
or to `fall` as the operation `f` of `o` says, and the block to block `lt` or `lf` of the function
with the registers (a `rep` string instruction one iteration per step, a block with a back edge to
itself). -/
theorem InstrLastInside.execBr {ρ ρ' : RegMap} {p : BitVec 64} {ib : List UInt8}
    {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {R : List Reg} {F : List StatusFlag}
    {cs : List Component} {outs : List (EffectPart × Nat)} {o : EffectPart} {jc : Nat}
    {f : Vector Value 1 → Value}
    (facts : InstrFacts p pre e R F cs)
    (run : M.RunsEffect code blockCode p ib (Reg.operands R F) pre e)
    (hjo : (o, jc) ∈ outs) {taken fall : BitVec 64}
    (hrip : ∀ s, pre s → (e s).rip = if (f #v[o.value (e s) s]).truth then taken else fall)
    {args : Vector (Fin n) (Reg.operands R F).length}
    (hargs : operandsOk ρ (Reg.operands R F) args = true) (remap : remapOk ρ outs cs ρ' = true)
    (hjc : jc < n + 1) {lt lf : Nat} (htaken : π.blockAddr fc lt = taken)
    (hfall : π.blockAddr fc lf = fall) (htlive : maskLe (fn.live lt) ρ'.mask = true)
    (hflive : maskLe (fn.live lf) ρ'.mask = true) :
    InstrLastInside M code blockCode (ReachedV M code fc π ctx fn) ρ e cs outs p ib
      (.letOp (.exec p pre e (Reg.operands R F)) args
        (.letOp (.pure f) #v[⟨jc, hjc⟩]
          (.terminate (.condBr (Fin.last (n + 1)) ⟨.local lt, ρ'.args (n + 2)⟩
            ⟨.local lf, ρ'.args (n + 2)⟩)))) :=
  InstrLastInside.execBrWith facts run hjo hrip hargs remap hjc (InstrTail.br htaken htlive)
    (InstrTail.br hfall hflive)

/-- A direct jump into block `b` of the function ends the block: the machine's run of it (a
branch: no write, the flags kept), and block `b` with the registers. -/
theorem InstrLast.jmp {ρ : RegMap} {p : BitVec 64} {ib : List UInt8} {L : List Reg}
    {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {target : BitVec 64} [NeZero n]
    (run : M.RunsEffect code blockCode p ib L pre e) (hpre : ∀ t : X86.State σ, t.RIP = p → pre t)
    (hw : ∀ t, (e t).writes = []) (hf : ∀ t, (e t).flags = none)
    (hrip : ∀ t, (e t).rip = target) {b : Nat} (haddr : π.blockAddr fc b = target)
    (hlive : maskLe (fn.live b) ρ.mask = true) :
    InstrLast M code blockCode (ReachedV M code fc π ctx fn) ρ p ib
      (.terminate (.br ⟨.local b, ρ.args n⟩)) :=
  InstrLast.jmpWith run hpre hw hf hrip (InstrTail.br haddr hlive)

/-- A direct jump into function `g` by name ends the block (a tail call): the machine's run of it,
and `g` with the registers (`InstrTail.tailFn`). -/
theorem InstrLast.jmpFn {ρ : RegMap} {p : BitVec 64} {ib : List UInt8} {L : List Reg}
    {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {target : BitVec 64} [NeZero n]
    (run : M.RunsEffect code blockCode p ib L pre e) (hpre : ∀ t : X86.State σ, t.RIP = p → pre t)
    (hw : ∀ t, (e t).writes = []) (hf : ∀ t, (e t).flags = none)
    (hrip : ∀ t, (e t).rip = target) {g : Sym} (haddr : π.sym g = target)
    (hlive : maskLe (ctx.sigOf g).args ρ.mask = true)
    (hret : maskLe fn.sig.ret (ctx.sigOf g).ret = true) :
    InstrLast M code blockCode (ReachedV M code fc π ctx fn) ρ p ib
      (.terminate (.br ⟨.fn g, ρ.args n⟩)) :=
  InstrLast.jmpWith run hpre hw hf hrip (InstrTail.tailFn haddr hlive hret)

/-- A conditional branch ends the block: the condition of the flags it reads, the machine's run of
it (a branch to the taken target if the condition holds, else to the fall-through), and block `lt`
or `lf` of the function with the registers. -/
theorem InstrLast.jcc {ρ : RegMap} {p : BitVec 64} {ib : List UInt8} {L : List Reg}
    {pre : X86.State σ → Prop} {e : X86.State σ → Effect} {cc : BitVec 4} {taken fall : BitVec 64}
    (run : M.RunsEffect code blockCode p ib L pre e) (hpre : ∀ t : X86.State σ, t.RIP = p → pre t)
    (hw : ∀ t, (e t).writes = []) (hf : ∀ t, (e t).flags = none)
    (hrip : ∀ t, (e t).rip =
      if condHolds cc (StatusFlags.ofRFLAGS t.RFLAGS) then taken else fall)
    {cargs : Vector (Fin n) (condReads cc).length} (hc : operandsOk ρ (condReads cc) cargs = true)
    {lt lf : Nat} (htaken : π.blockAddr fc lt = taken) (hfall : π.blockAddr fc lf = fall)
    (htlive : maskLe (fn.live lt) ρ.mask = true) (hflive : maskLe (fn.live lf) ρ.mask = true) :
    InstrLast M code blockCode (ReachedV M code fc π ctx fn) ρ p ib
      (.letOp (.pure (condOp cc)) cargs
        (.terminate (.condBr (Fin.last n) ⟨.local lt, ρ.args (n + 1)⟩
          ⟨.local lf, ρ.args (n + 1)⟩))) :=
  InstrLast.jccWith run hpre hw hf hrip hc (InstrTail.br htaken htlive) (InstrTail.br hfall hflive)

end Rules

end X86Proofs.VM
