import X86Proofs.VM.Instrs
import X86Proofs.VM.Table

/-!
# A generated function's certificate, a block at a time

`FuncInstrs.block` asks, of every block `b` a function has, its `BlockInstrs`. A proof by cases on
`b` elaborates each case against the function's blocks, all in one declaration: its cost grows as
the square of the blocks (LiftTesting's S6Tail, `fn_401d40`, 133 blocks, past 200,000 heartbeats).
Here it is built a block at a time instead:

- `FuncInstrs.Blocks M code fc π ctx fn k certs`: blocks `k`, `k + 1`, … of `fn` are the
  instructions `certs`, in order, each in lockstep (`BlockInstrs`), and `fn` has no block past
  them. One step per block (`Blocks.cons`: the block's body, which the kernel finds by `rfl` on a
  numeral, and its certificate), or `Blocks.skip` for an absent body at an interior label. The
  generated chain ends in
  no block past the last (`Blocks.nil`); no proof splits on the blocks.
- `FuncInstrs.ofBlocks`: the certificate from them, a block's instructions the one listed at its
  index.

A generated function's blocks are a balanced table (`ir`'s `blocks b := (blockTable π).get? b`,
`VM/Table.lean`), so that the kernel finds block `k` in `log k` steps, and "no block past the last"
is `Table.get?_eq_none`, the table's bound computed once: the chain is linear in the blocks (a
`match` on numerals took a step per numeral before `k`, a square of the blocks in all).
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

/-! ## The blocks' certificates in order -/

section Blocks

variable {σ : Type} [PhysicalMemory σ] [MemoryLayout σ] [WriteGuard σ]

/-- Blocks `k`, `k + 1`, … of `fn` (placed at `π` with code `fc`, seeing the image through `ctx`)
are the instructions `certs`, in order, each in lockstep with the machine `M` (`BlockInstrs`), and
`fn` has no block past them. -/
inductive FuncInstrs.Blocks (M : InstrMachine σ) (code : CodeMap) (fc : FuncCode) (π : Placement)
    (ctx : FnCtx) (fn : Func σ) : Nat → List (InstrsOn σ Target Target.sig Reg.count) → Prop where
  /-- No block from `k` on. -/
  | nil {k : Nat} (none : ∀ b, k ≤ b → fn.blocks b = none) :
      FuncInstrs.Blocks M code fc π ctx fn k []
  /-- An absent interior block keeps its label. The list entry here is never used. -/
  | skip {k : Nat} {unused : InstrsOn σ Target Target.sig Reg.count}
      {rest : List (InstrsOn σ Target Target.sig Reg.count)} (absent : fn.blocks k = none)
      (next : FuncInstrs.Blocks M code fc π ctx fn (k + 1) rest) :
      FuncInstrs.Blocks M code fc π ctx fn k (unused :: rest)
  /-- Block `k` has body `body`, and its instructions `is` are in lockstep; the blocks after it are
  `rest`. -/
  | cons {k : Nat} {body : Body σ} {is : InstrsOn σ Target Target.sig Reg.count}
      {rest : List (InstrsOn σ Target Target.sig Reg.count)} (some : fn.blocks k = some body)
      (block : BlockInstrs M code fc π ctx fn k body is)
      (next : FuncInstrs.Blocks M code fc π ctx fn (k + 1) rest) :
      FuncInstrs.Blocks M code fc π ctx fn k (is :: rest)

variable {M : InstrMachine σ} {code : CodeMap} {fc : FuncCode} {π : Placement} {ctx : FnCtx}
  {fn : Func σ}

/-- Block `k + i`, if `fn` has it, is the `i`-th instructions listed from `k`, in lockstep. -/
theorem FuncInstrs.Blocks.block {k : Nat} {certs : List (InstrsOn σ Target Target.sig Reg.count)}
    (h : FuncInstrs.Blocks M code fc π ctx fn k certs)
    (dflt : InstrsOn σ Target Target.sig Reg.count) (i : Nat) (body : Body σ)
    (hb : fn.blocks (k + i) = some body) :
    BlockInstrs M code fc π ctx fn (k + i) body (certs.getD i dflt) := by
  induction h generalizing i with
  | nil none => rw [none _ (Nat.le_add_right _ _)] at hb; cases hb
  | skip absent _ ih =>
    cases i with
    | zero => rw [Nat.add_zero, absent] at hb; cases hb
    | succ i =>
      rw [← Nat.succ_add_eq_add_succ] at hb ⊢
      exact ih i hb
  | cons hsome block _ ih =>
    cases i with
    | zero => rw [Nat.add_zero, hsome] at hb; cases hb; exact block
    | succ i =>
      rw [← Nat.succ_add_eq_add_succ] at hb ⊢
      exact ih i hb

/-- A function's certificate from its blocks' instructions in order, from block 0 (the first,
`is`, the instructions of an index past them), and its entry's live registers. -/
def FuncInstrs.ofBlocks {is : InstrsOn σ Target Target.sig Reg.count}
    {rest : List (InstrsOn σ Target Target.sig Reg.count)}
    (blocks : FuncInstrs.Blocks M code fc π ctx fn 0 (is :: rest))
    (entryLive : maskLe (fn.live fn.entry) fn.sig.args = true) : FuncInstrs M code fc π ctx fn where
  instrs b := (is :: rest).getD b is
  block b body h := by
    have h' := blocks.block is b body (by rwa [Nat.zero_add])
    rwa [Nat.zero_add] at h'
  entryLive := entryLive

end Blocks

end X86Proofs.VM
