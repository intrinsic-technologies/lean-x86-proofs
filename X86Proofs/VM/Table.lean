import Lean

/-!
# Tables by position, of anything

`Table α` is `NatTable` (`VM/Func.lean`) for entries of any type: a balanced tree (a Braun tree),
entry `0` at the root, entry `2k + 1` the left subtree's entry `k`, entry `2k + 2` the right
subtree's. A generated function's blocks, their instruction counts and their live registers are
tables (`ir`'s `blocks`, `counts`, `live`; `tools/lift/vm_emit.py`), so that the kernel finds
block `k` in about `log₂ k` steps of `k % 2` and `k / 2` on literals, where a `match` on numerals
compares `k` with every numeral before it: a function's certificate, a block at a time
(`VM/Blocks.lean`), is then linear in its blocks, not quadratic.

- `Table.get? t k`: entry `k`, `none` past the table; `Table.getD t k d`: `d` there.
- `Table.bound t`: a number past every entry's position (the number of entries of a table
  `tools/lift` writes); `Table.get?_of_bound_le`: no entry from it on, so that "no block past the
  last" is one lemma, the bound computed once by the kernel.
- `Table.map`: a function of every entry (`get?_map`, `getD_map`): a frame module's atoms are its
  blocks' frames' (`frameAt_canonical`, `tools/lift/vm_frame.py`).
- `Table.ofList`: a list's table (`get?_ofList`).
- `Table.reduceGet?`, `Table.reduceGetD` (`simp`, and `x86_refine`'s sets): a literal table's
  entry at a literal position, read off its nodes (`(ir π).blocks 9` is `some (b9 π)` by
  `simp [ir]`, or `simp only [ir, Table.reduceGet?]`).
-/

namespace X86Proofs.VM

universe u

/-- A table by position, balanced (a Braun tree; module docstring). -/
inductive Table (α : Type u) where
  | nil
  | node (v : α) (l r : Table α)
  deriving Inhabited

namespace Table

variable {α : Type u}

/-- Entry `k` of the table, `none` past its end. -/
def get? : Table α → Nat → Option α
  | .nil, _ => none
  | .node v _ _, 0 => some v
  | .node _ l r, k + 1 => if k % 2 = 0 then l.get? (k / 2) else r.get? (k / 2)

/-- Entry `k` of the table, `d` past its end. -/
def getD (t : Table α) (k : Nat) (d : α) : α := (t.get? k).getD d

/-- A number past the position of every entry: `1` past the root, twice the left subtree's (its
entry `k` is entry `2k + 1`), one more than twice the right subtree's (`2k + 2`). -/
def bound : Table α → Nat
  | .nil => 0
  | .node _ l r => max 1 (max (2 * l.bound) (2 * r.bound + 1))

/-- No entry at or past the bound. -/
theorem get?_of_bound_le : ∀ {t : Table α} {k : Nat}, t.bound ≤ k → t.get? k = none
  | .nil, _, _ => rfl
  | .node _ l r, 0, h => absurd h (by simp [bound])
  | .node _ l r, k + 1, h => by
    simp only [bound] at h
    simp only [get?]
    split
    · exact get?_of_bound_le (t := l) (by omega)
    · exact get?_of_bound_le (t := r) (by omega)

/-- No entry from `N` on, for a table whose bound is at most `N` (decided once, by the kernel). -/
theorem get?_eq_none (t : Table α) (N : Nat) (hN : t.bound ≤ N) :
    ∀ k, N ≤ k → t.get? k = none :=
  fun _ hk => get?_of_bound_le (Nat.le_trans hN hk)

/-- The table of `f` of each entry, in place. -/
def map {β : Type u} (f : α → β) : Table α → Table β
  | .nil => .nil
  | .node v l r => .node (f v) (l.map f) (r.map f)

/-- Entry `k` of a mapped table is `f` of the entry. -/
theorem get?_map {β : Type u} (f : α → β) : ∀ (t : Table α) (k : Nat), (t.map f).get? k = (t.get? k).map f
  | .nil, _ => rfl
  | .node _ _ _, 0 => rfl
  | .node _ l r, k + 1 => by
    simp only [map, get?]
    split
    · exact get?_map f l (k / 2)
    · exact get?_map f r (k / 2)

/-- Entry `k` of a mapped table, `f d` past its end, is `f` of the entry, `d` past its end. -/
theorem getD_map {β : Type u} (f : α → β) (t : Table α) (k : Nat) (d : α) :
    (t.map f).getD k (f d) = f (t.getD k d) := by
  simp only [getD, get?_map]
  cases t.get? k <;> rfl

/-- The table with `v` before its entries: the root `v`, the old root and right subtree on the
left, the old left subtree on the right. -/
def cons (v : α) : Table α → Table α
  | .nil => .node v .nil .nil
  | .node w l r => .node v (cons w r) l

/-- The table of a list, in order. -/
def ofList (l : List α) : Table α := l.foldr cons .nil

/-- The first entry of `cons v t` is `v`. -/
@[simp] theorem get?_cons_zero (v : α) (t : Table α) : (cons v t).get? 0 = some v := by
  cases t <;> rfl

/-- The entries after the first of `cons v t` are `t`'s. -/
@[simp] theorem get?_cons_succ (v : α) (t : Table α) (k : Nat) :
    (cons v t).get? (k + 1) = t.get? k := by
  induction t generalizing v k with
  | nil => simp only [cons, get?, ite_self]
  | node w l r _ ihr =>
    show (if k % 2 = 0 then (cons w r).get? (k / 2) else l.get? (k / 2)) = (node w l r).get? k
    cases k with
    | zero => exact get?_cons_zero w r
    | succ m =>
      simp only [get?]
      rcases Nat.mod_two_eq_zero_or_one m with h | h
      · rw [ite_eq_right (show ¬(m + 1) % 2 = 0 by omega), ite_eq_left h,
          show (m + 1) / 2 = m / 2 by omega]
      · rw [ite_eq_left (show (m + 1) % 2 = 0 by omega), ite_eq_right (show ¬m % 2 = 0 by omega),
          show (m + 1) / 2 = m / 2 + 1 by omega, ihr]

/-- Entry `k` of a list's table is the list's element `k`. -/
theorem get?_ofList (l : List α) (k : Nat) : (ofList l).get? k = l[k]? := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons v l ih =>
    cases k with
    | zero => exact get?_cons_zero v _
    | succ k => exact (get?_cons_succ v _ k).trans (ih k)

/-! ### Reading a literal table -/

open Lean Meta

/-- Entry `k` of a table term, its nodes unfolded at their head (`whnfD`), about `log₂ k` of them:
`some none` past the table, `none` if a node is not a literal one. -/
partial def entry? (t : Expr) (k : Nat) : MetaM (Option (Option Expr)) := do
  let t ← whnfD t
  match_expr t with
  | Table.nil _ => return some none
  | Table.node _ v l r =>
    if k = 0 then return some (some v)
    else entry? (if (k - 1) % 2 = 0 then l else r) ((k - 1) / 2)
  | _ => return none

/-- `t.get? k` for a literal table and position (a numeral, or a reducible name of one, as a
generated block's `block_0x<addr>`): its entry, or `none` past it. -/
dsimproc [simp] reduceGet? (Table.get? _ _) := fun e => do
  let_expr Table.get? α t k := e | return .continue
  let some kv ← Nat.fromExpr? (← whnfR k) | return .continue
  let some r ← entry? t kv | return .continue
  let u ← getDecLevel α
  return .visit (match r with
    | some v => mkApp2 (mkConst ``Option.some [u]) α v
    | none => mkApp (mkConst ``Option.none [u]) α)

/-- `t.getD k d` for a literal table and position: its entry, or `d` past it (a generated frame's
atoms at a literal block, `frameAt b fr := (frameTable fr).getD b []`). -/
dsimproc [simp] reduceGetD (Table.getD _ _ _) := fun e => do
  let_expr Table.getD _ t k d := e | return .continue
  let some kv ← Nat.fromExpr? (← whnfR k) | return .continue
  let some r ← entry? t kv | return .continue
  return .visit (r.getD d)

end Table

end X86Proofs.VM
