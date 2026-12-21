/-!
# UIR values, types and results

* **Values** (`Val`): a `w`-bit word for any `w` (a truth value is a 1-bit word), a tuple (a
  struct; the unit is the empty tuple), an array (of values of one type, of any length, nested
  freely), a reference (`Ref`) to a place of the memory (`Uir/Mem.lean`).
* **Types** (`Ty`): what `Uir/Check.lean` assigns. Values carry no type; an operation applied to a
  value of the wrong kind is stuck.
* **Results** (`Res`): a value, a trap, or stuck. A **trap** is defined behaviour that ends the
  program: an index out of bounds, a division by zero, a failed assertion (a Rust panic, an
  `abort`). **Stuck** is undefined behaviour: an operation on a value of the wrong kind, a variable
  out of scope, a freed object used, a `free` of part of an object, a call by specification outside
  what it takes (an overlapping `memcpy`). The type checker is meant to leave only the last three:
  a dangling or forged reference, a free of a field, an element or a window, and a call outside a
  specification's precondition.
-/

namespace X86Proofs.Uir

/-! ### Results -/

/-- Why a program ended without returning. -/
inductive Trap where
  /-- An index or a range outside its array. -/
  | bounds
  /-- A division by zero, or a signed division that overflows. -/
  | arith
  /-- A store of a value whose shape is not the place's. -/
  | shape
  /-- The program's own: an assertion, a panic, `unreachable`, with its code. -/
  | user (code : Nat)
  deriving DecidableEq, Repr

/-- The result of evaluating: a value, a trap, or stuck. -/
inductive Res (α : Type) where
  | ok (a : α)
  | trap (t : Trap)
  | stuck
  deriving DecidableEq, BEq, Repr

namespace Res

variable {α β : Type}

/-- `f` of the value; a trap or stuck as it is. -/
@[inline] def bind : Res α → (α → Res β) → Res β
  | .ok a, f => f a
  | .trap t, _ => .trap t
  | .stuck, _ => .stuck

instance : Monad Res where
  pure := .ok
  bind := Res.bind

/-- `none` as stuck. -/
def ofOption : Option α → Res α
  | some a => .ok a
  | none => .stuck

/-- The value, if there is one. -/
def toOption : Res α → Option α
  | .ok a => some a
  | _ => none

/-- `.ok ()` if `c`, else the trap `t`. -/
def guard (c : Bool) (t : Trap) : Res Unit := if c then .ok () else .trap t

@[simp] theorem bind_ok (a : α) (f : α → Res β) : (Res.ok a).bind f = f a := rfl
@[simp] theorem bind_trap (t : Trap) (f : α → Res β) :
    (Res.trap t : Res α).bind f = .trap t := rfl
@[simp] theorem bind_stuck (f : α → Res β) : (Res.stuck : Res α).bind f = .stuck := rfl
@[simp] theorem pure_eq (a : α) : (pure a : Res α) = .ok a := rfl
@[simp] theorem bind_eq (x : Res α) (f : α → Res β) : x >>= f = x.bind f := rfl
@[simp] theorem toOption_ok (a : α) : (Res.ok a).toOption = some a := rfl
@[simp] theorem guard_true (t : Trap) : guard true t = .ok () := rfl
@[simp] theorem guard_false (t : Trap) : guard false t = .trap t := rfl

theorem toOption_eq_some {x : Res α} {a : α} : x.toOption = some a ↔ x = .ok a := by
  cases x <;> simp [toOption]

theorem bind_eq_ok {x : Res α} {f : α → Res β} {b : β} :
    x.bind f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind]

end Res

/-! ### Values -/

/-- A reference: a place of the memory, and whether it may be written through.

The place is the value at `path` inside object `obj`: each step of the path is a tuple's field or
an array's element. With a `window` `(off, len)` the place is an array there and the reference is
to its `len` elements from `off` (a slice); without, to the whole value. A program derives
references from the ones it is given or allocates (a field, an element, a narrower slice); it
cannot make one from a number, nor write one as a literal (`Val.refFree`). -/
structure Ref where
  obj : Nat
  path : List Nat := []
  window : Option (Nat × Nat) := none
  writable : Bool := true
  deriving DecidableEq, Repr

/-- A value. -/
inductive Val where
  /-- A `w`-bit word. -/
  | word (w : Nat) (v : BitVec w)
  /-- A tuple: a struct's fields, in order. -/
  | tuple (vs : List Val)
  /-- An array. -/
  | array (vs : List Val)
  | ref (r : Ref)
  deriving Repr, BEq

namespace Val

/-- The unit value. -/
abbrev unit : Val := .tuple []

/-- A truth value: a 1-bit word. -/
def bool (b : Bool) : Val := .word 1 (BitVec.ofBool b)

/-- The array of the `w`-bit words `xs`. -/
def words (w : Nat) (xs : List (BitVec w)) : Val := .array (xs.map (.word w))

/-- The array of the bytes `xs`. -/
abbrev bytes (xs : List (BitVec 8)) : Val := words 8 xs

/-- A 64-bit word of a number: an index, a length. -/
abbrev idx (n : Nat) : Val := .word 64 (BitVec.ofNat 64 n)

/-- A word's number; `none` for another kind of value. -/
def toNat? : Val → Option Nat
  | .word _ v => some v.toNat
  | _ => none

/-- An array's elements as numbers; `none` unless it is an array of words. -/
def toNats? : Val → Option (List Nat)
  | .array vs => vs.mapM toNat?
  | _ => none

/-- A word is true if it is not 0; a value of another kind is not. -/
def truth : Val → Bool
  | .word _ v => v.toNat != 0
  | _ => false

@[simp] theorem truth_bool (b : Bool) : (bool b).truth = b := by cases b <;> rfl

mutual
/-- Whether two values have the same shape: the same kind, widths and lengths throughout. A store
keeps its place's shape. -/
def sameShape : Val → Val → Bool
  | .word w _, .word w' _ => w == w'
  | .tuple vs, .tuple vs' => sameShapes vs vs'
  | .array vs, .array vs' => sameShapes vs vs'
  | .ref r, .ref r' => r.window.isSome == r'.window.isSome
  | _, _ => false
/-- `sameShape`, elementwise, of lists of one length. -/
def sameShapes : List Val → List Val → Bool
  | [], [] => true
  | v :: vs, v' :: vs' => sameShape v v' && sameShapes vs vs'
  | _, _ => false
end

mutual
/-- Whether a value holds no reference, at any depth: what a literal (`Expr.lit`) may be. A
program derives its references from the ones it is given or allocates; a literal one would be
forged. -/
def refFree : Val → Bool
  | .word _ _ => true
  | .tuple vs => refFrees vs
  | .array vs => refFrees vs
  | .ref _ => false
/-- `refFree`, of every value of a list. -/
def refFrees : List Val → Bool
  | [] => true
  | v :: vs => refFree v && refFrees vs
end

@[simp] theorem refFree_word (w : Nat) (x : BitVec w) : (word w x).refFree = true := rfl
@[simp] theorem refFree_tuple (vs : List Val) : (tuple vs).refFree = refFrees vs := rfl
@[simp] theorem refFree_array (vs : List Val) : (array vs).refFree = refFrees vs := rfl
@[simp] theorem refFree_ref (r : Ref) : (ref r).refFree = false := rfl
@[simp] theorem refFrees_nil : refFrees [] = true := rfl
@[simp] theorem refFrees_cons (v : Val) (vs : List Val) :
    refFrees (v :: vs) = (v.refFree && refFrees vs) := rfl
@[simp] theorem refFree_bool (b : Bool) : (bool b).refFree = true := rfl

@[simp] theorem refFrees_map_word (w : Nat) (xs : List (BitVec w)) :
    refFrees (xs.map (word w)) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- An array of words holds no reference, whatever its words (a table of a symbolic list). -/
@[simp] theorem refFree_words (w : Nat) (xs : List (BitVec w)) : (words w xs).refFree = true :=
  refFrees_map_word w xs

/-- The value at `path` inside `v`: each step a tuple's field (stuck if there is none) or an
array's element (a trap if out of bounds). -/
def getPath : Val → List Nat → Res Val
  | v, [] => .ok v
  | .tuple vs, i :: path =>
      match vs[i]? with
      | some x => x.getPath path
      | none => .stuck
  | .array vs, i :: path =>
      match vs[i]? with
      | some x => x.getPath path
      | none => .trap .bounds
  | _, _ :: _ => .stuck

/-- `v` with the value at `path` replaced by `f` of it. -/
def modifyPath (f : Val → Res Val) : Val → List Nat → Res Val
  | v, [] => f v
  | .tuple vs, i :: path =>
      match vs[i]? with
      | some x => (modifyPath f x path).bind fun x' => .ok (.tuple (vs.set i x'))
      | none => .stuck
  | .array vs, i :: path =>
      match vs[i]? with
      | some x => (modifyPath f x path).bind fun x' => .ok (.array (vs.set i x'))
      | none => .trap .bounds
  | _, _ :: _ => .stuck

@[simp] theorem getPath_nil (v : Val) : v.getPath [] = .ok v := by cases v <;> rfl
@[simp] theorem modifyPath_nil (f : Val → Res Val) (v : Val) : modifyPath f v [] = f v := by
  cases v <;> rfl

end Val

/-! ### Types -/

/-- A type. Arrays of every length have one type: lengths are checked when the program runs. -/
inductive Ty where
  | word (w : Nat)
  | tuple (ts : List Ty)
  | array (t : Ty)
  /-- A reference to a value of type `t`. -/
  | ref (t : Ty) (writable : Bool)
  /-- A reference to a run of an array's elements, each of type `t`. -/
  | slice (t : Ty) (writable : Bool)
  /-- The type of an expression that has no value: a trap. -/
  | never
  deriving Repr, BEq

namespace Ty

abbrev unit : Ty := .tuple []
abbrev bool : Ty := .word 1
abbrev u8 : Ty := .word 8
abbrev u32 : Ty := .word 32
abbrev u64 : Ty := .word 64

end Ty

end X86Proofs.Uir
