import X86Proofs.Uir.Value

/-!
# UIR expressions

A pure expression (`Expr`) has a value from the values of its variables alone: it neither reads
nor writes the memory. `Expr.eval` is its meaning, by structural recursion: a value, a trap, or
stuck (`Res`).

* **Words**, of any width: wrapping arithmetic, division and remainder (unsigned and signed; a
  trap on a zero divisor), bitwise operations, shifts and rotations by a word, comparisons
  (unsigned and signed), overflow tests, add with carry and subtract with borrow, the double-width
  product, leading and trailing zeros, population count, byte reversal, resizing, sign extension,
  bit ranges, concatenation, and the bytes of a word and the word of some bytes in either order.
* **Tuples and arrays**: built (`nil`, `cons`), a field, a length, an element read or replaced
  (a trap out of bounds), a range, two appended, an element repeated, an array of a function of
  the index (`tab`).
* **References**: a field's, an element's, a narrower slice's, a slice's length, a read-only one.
* **Constants** (`lit`): values that hold no reference. A literal that holds one is stuck, so
  the only references a program has are those it is given, allocates, or derives from these.
* **Control**: a conditional that evaluates one branch (`ite`), a selection that evaluates both
  (`select`), `bind`, a trap, and a loop that runs a number of times known when it starts (`rep`).
  A loop that may stop early is a loop of blocks (`Uir/Lang.lean`).
-/

namespace X86Proofs.Uir

/-! ### Operations on words -/

/-- The `k` bytes of the number `n`, the least significant first. -/
def leBytes (n : Nat) : Nat → List (BitVec 8)
  | 0 => []
  | k + 1 => BitVec.ofNat 8 n :: leBytes (n / 256) k

/-- The number whose bytes, the least significant first, are `bs`. -/
def ofLeBytes : List (BitVec 8) → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * ofLeBytes bs

/-- The bytes of the elements of an array of bytes. -/
def asBytes : List Val → Option (List (BitVec 8))
  | [] => some []
  | .word 8 b :: vs => (asBytes vs).map (b :: ·)
  | _ => none

/-- Whether the integer `i` is not a `w`-bit signed number. -/
def signedOverflow (w : Nat) (i : Int) : Bool := (BitVec.ofInt w i).toInt != i

/-- Two words of one width to a word of that width. -/
inductive Arith where
  | add | sub | mul | and | or | xor
  deriving DecidableEq, Repr

/-- Division and remainder. A zero divisor traps, as does the signed quotient that overflows (the
least number by −1). -/
inductive Div where
  | udiv | urem | sdiv | srem
  deriving DecidableEq, Repr

/-- A word shifted or rotated by a word of any width, read as a number: a shift by the width or
more gives 0 (`ashr`: the sign), a rotation is by the number modulo the width. -/
inductive Shift where
  | shl | lshr | ashr | rotl | rotr
  deriving DecidableEq, Repr

/-- Comparisons of two words of one width, giving a 1-bit word. -/
inductive Cmp where
  | eq | ne | ult | ule | slt | sle
  deriving DecidableEq, Repr

/-- Whether the exact result of an operation on two words of one width is not a word of that
width, unsigned or signed; a 1-bit word. -/
inductive Ovf where
  | uadd | usub | umul | sadd | ssub | smul
  deriving DecidableEq, Repr

def Arith.eval {w : Nat} (a b : BitVec w) : Arith → BitVec w
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b

def Div.eval {w : Nat} (a b : BitVec w) (op : Div) : Res (BitVec w) :=
  if b = 0 then .trap .arith
  else match op with
    | .udiv => .ok (a / b)
    | .urem => .ok (a % b)
    | .sdiv => if signedOverflow w (a.toInt / b.toInt) then .trap .arith else .ok (a.sdiv b)
    | .srem => if signedOverflow w (a.toInt / b.toInt) then .trap .arith else .ok (a.srem b)

def Shift.eval {w : Nat} (a : BitVec w) (k : Nat) : Shift → BitVec w
  | .shl => a <<< k
  | .lshr => a >>> k
  | .ashr => a.sshiftRight k
  | .rotl => a.rotateLeft k
  | .rotr => a.rotateRight k

def Cmp.eval {w : Nat} (a b : BitVec w) : Cmp → Bool
  | .eq => a == b
  | .ne => a != b
  | .ult => a.ult b
  | .ule => a.ule b
  | .slt => a.slt b
  | .sle => a.sle b

def Ovf.eval {w : Nat} (a b : BitVec w) : Ovf → Bool
  | .uadd => decide (2 ^ w ≤ a.toNat + b.toNat)
  | .usub => decide (a.toNat < b.toNat)
  | .umul => decide (2 ^ w ≤ a.toNat * b.toNat)
  | .sadd => signedOverflow w (a.toInt + b.toInt)
  | .ssub => signedOverflow w (a.toInt - b.toInt)
  | .smul => signedOverflow w (a.toInt * b.toInt)

/-- The number of zero bits above the highest set bit of `v`; `w` for 0. -/
def countLeadingZeros {w : Nat} (v : BitVec w) : Nat :=
  if v.toNat = 0 then w else w - 1 - v.toNat.log2

/-- The number of zero bits below the lowest set bit of `v`; `w` for 0. -/
def countTrailingZeros {w : Nat} (v : BitVec w) : Nat := ((List.range w).find? v.getLsbD).getD w

/-- The number of set bits of `v`. -/
def countOnes {w : Nat} (v : BitVec w) : Nat := (List.range w).countP v.getLsbD

/-! ### Primitive operations -/

/-- Operations on one value. -/
inductive Un where
  /-- Bitwise complement. -/
  | not
  | neg
  /-- Leading zeros, trailing zeros, set bits: a word of the operand's width. -/
  | clz | ctz | popcount
  /-- The bytes of a word reversed; the width a multiple of 8. -/
  | bswap
  /-- To `w` bits: the low bits, or zero-extended. -/
  | resize (w : Nat)
  /-- To `w` bits: the low bits, or sign-extended. -/
  | sext (w : Nat)
  /-- The `w` bits from bit `lo` up. -/
  | extract (lo w : Nat)
  /-- A word's bytes as an array, the most significant first if `bigEndian`; the width a multiple
  of 8. -/
  | toBytes (bigEndian : Bool)
  /-- The word, of `8 * k` bits, of an array of `k` bytes; a trap for another length. -/
  | ofBytes (bigEndian : Bool) (k : Nat)
  /-- Field `k` of a tuple. -/
  | proj (k : Nat)
  /-- An array's length, a 64-bit word. -/
  | len
  /-- The reference to field `k` of the tuple a reference is to. -/
  | refField (k : Nat)
  /-- A slice's length, a 64-bit word. -/
  | refLen
  /-- The same reference, not to be written through. -/
  | readonly

/-- Operations on two values. -/
inductive Bin where
  | arith (op : Arith)
  | div (op : Div)
  | shift (op : Shift)
  | cmp (op : Cmp)
  | ovf (op : Ovf)
  /-- The exact product of two words of one width `w`, unsigned or signed: the tuple of its low
  and its high `w` bits. -/
  | mulWide (signed : Bool)
  /-- The word of the first operand's bits above the second's. -/
  | concat
  /-- A value put before a tuple's fields or an array's elements. -/
  | cons
  /-- Element `i` (a word, read as a number) of an array; a trap out of bounds. -/
  | get
  /-- Two arrays, one after the other. -/
  | append
  /-- The array of `n` (a word) copies of a value. -/
  | replicate
  /-- The reference to element `i` of the array (or of the slice) a reference is to. Out of a
  slice's bounds is a trap; of an array's, a trap when the reference is used. -/
  | refIndex

/-- Operations on three values. -/
inductive Tern where
  /-- `a + b + carry`, the carry a 1-bit word: the tuple of the sum's low bits and its carry out
  (a 1-bit word). -/
  | addCarry
  /-- `a - b - borrow`: the tuple of the difference's low bits and its borrow out. -/
  | subBorrow
  /-- The second operand if the first, a word, is not 0, else the third. Both are evaluated: a
  selection without a branch. -/
  | select
  /-- An array with element `i` replaced; a trap out of bounds. -/
  | set
  /-- The `len` elements of an array from `off`; a trap out of bounds. -/
  | slice
  /-- The reference to the `len` elements from `off` of the array (or of the slice) a reference is
  to. Out of a slice's bounds is a trap; of an array's, a trap when the reference is used. -/
  | refSlice

def Un.eval : Un → Val → Res Val
  | .not, .word w v => .ok (.word w (~~~ v))
  | .neg, .word w v => .ok (.word w (-v))
  | .clz, .word w v => .ok (.word w (BitVec.ofNat w (countLeadingZeros v)))
  | .ctz, .word w v => .ok (.word w (BitVec.ofNat w (countTrailingZeros v)))
  | .popcount, .word w v => .ok (.word w (BitVec.ofNat w (countOnes v)))
  | .bswap, .word w v =>
      if w % 8 = 0 then .ok (.word w (BitVec.ofNat w (ofLeBytes (leBytes v.toNat (w / 8)).reverse)))
      else .stuck
  | .resize w', .word _ v => .ok (.word w' (v.setWidth w'))
  | .sext w', .word _ v => .ok (.word w' (v.signExtend w'))
  | .extract lo w', .word _ v => .ok (.word w' ((v >>> lo).setWidth w'))
  | .toBytes bigEndian, .word w v =>
      if w % 8 = 0 then
        let bs := leBytes v.toNat (w / 8)
        .ok (.bytes (if bigEndian then bs.reverse else bs))
      else .stuck
  | .ofBytes bigEndian k, .array vs =>
      match asBytes vs with
      | some bs =>
          if bs.length = k then
            .ok (.word (8 * k) (BitVec.ofNat _ (ofLeBytes (if bigEndian then bs.reverse else bs))))
          else .trap .bounds
      | none => .stuck
  | .proj k, .tuple vs => .ofOption vs[k]?
  | .len, .array vs => .ok (.idx vs.length)
  | .refField k, .ref r =>
      if r.window.isNone then .ok (.ref { r with path := r.path ++ [k] }) else .stuck
  | .refLen, .ref r =>
      match r.window with
      | some (_, n) => .ok (.idx n)
      | none => .stuck
  | .readonly, .ref r => .ok (.ref { r with writable := false })
  | _, _ => .stuck

def Bin.eval : Bin → Val → Val → Res Val
  | .arith op, .word w a, .word w' b =>
      if h : w' = w then .ok (.word w (op.eval a (h ▸ b))) else .stuck
  | .div op, .word w a, .word w' b =>
      if h : w' = w then (op.eval a (h ▸ b)).bind fun r => .ok (.word w r) else .stuck
  | .shift op, .word w a, .word _ k => .ok (.word w (op.eval a k.toNat))
  | .cmp op, .word w a, .word w' b =>
      if h : w' = w then .ok (.bool (op.eval a (h ▸ b))) else .stuck
  | .ovf op, .word w a, .word w' b =>
      if h : w' = w then .ok (.bool (op.eval a (h ▸ b))) else .stuck
  | .mulWide signed, .word w a, .word w' b =>
      if w' = w then
        if signed then
          let p := a.toInt * b.toInt
          .ok (.tuple [.word w (BitVec.ofInt w p), .word w (BitVec.ofInt w (p >>> w))])
        else
          let p := a.toNat * b.toNat
          .ok (.tuple [.word w (BitVec.ofNat w p), .word w (BitVec.ofNat w (p >>> w))])
      else .stuck
  | .concat, .word w a, .word w' b => .ok (.word (w + w') (a ++ b))
  | .cons, x, .tuple vs => .ok (.tuple (x :: vs))
  | .cons, x, .array vs => .ok (.array (x :: vs))
  | .get, .array vs, .word _ i =>
      match vs[i.toNat]? with
      | some x => .ok x
      | none => .trap .bounds
  | .append, .array vs, .array vs' => .ok (.array (vs ++ vs'))
  | .replicate, .word _ n, x => .ok (.array (List.replicate n.toNat x))
  | .refIndex, .ref r, .word _ i =>
      match r.window with
      | some (off, len) =>
          if i.toNat < len then
            .ok (.ref { r with path := r.path ++ [off + i.toNat], window := none })
          else .trap .bounds
      | none => .ok (.ref { r with path := r.path ++ [i.toNat] })
  | _, _, _ => .stuck

def Tern.eval : Tern → Val → Val → Val → Res Val
  | .addCarry, .word w a, .word w' b, .word 1 c =>
      if w' = w then
        let s := a.toNat + b.toNat + c.toNat
        .ok (.tuple [.word w (BitVec.ofNat w s), .bool (decide (2 ^ w ≤ s))])
      else .stuck
  | .subBorrow, .word w a, .word w' b, .word 1 c =>
      if w' = w then
        .ok (.tuple [.word w (BitVec.ofInt w (a.toNat - b.toNat - c.toNat : Int)),
          .bool (decide (a.toNat < b.toNat + c.toNat))])
      else .stuck
  | .select, .word _ c, t, e => .ok (if c.toNat != 0 then t else e)
  | .set, .array vs, .word _ i, x =>
      if i.toNat < vs.length then .ok (.array (vs.set i.toNat x)) else .trap .bounds
  | .slice, .array vs, .word _ off, .word _ len =>
      if off.toNat + len.toNat ≤ vs.length then
        .ok (.array ((vs.drop off.toNat).take len.toNat))
      else .trap .bounds
  | .refSlice, .ref r, .word _ off, .word _ len =>
      match r.window with
      | some (o, l) =>
          if off.toNat + len.toNat ≤ l then
            .ok (.ref { r with window := some (o + off.toNat, len.toNat) })
          else .trap .bounds
      | none => .ok (.ref { r with window := some (off.toNat, len.toNat) })
  | _, _, _, _ => .stuck

/-! ### Expressions -/

/-- A pure expression. Variables are de Bruijn indices into the environment: `var 0` is the value
bound last. (`Uir/Build.lean` writes expressions with Lean's own binders.) -/
inductive Expr where
  | var (i : Nat)
  /-- A constant: a word, a table; a value that holds no reference (`Val.refFree`). A literal that
  holds one is stuck: a program derives its references from the ones it is given or allocates. -/
  | lit (v : Val)
  /-- The empty array of elements of type `t`. -/
  | nil (t : Ty)
  | un (op : Un) (a : Expr)
  | bin (op : Bin) (a b : Expr)
  | tern (op : Tern) (a b c : Expr)
  /-- `t` if the word `c` is not 0, else `e`; only the chosen one is evaluated. -/
  | ite (c t e : Expr)
  /-- `body` with `v`'s value bound as `var 0`. -/
  | bind (v body : Expr)
  /-- The trap `t`. -/
  | trap (t : Trap)
  /-- `body` applied `n` times (`n` a word, evaluated once), from `init`: at step `i` (from 0),
  with `var 0` the index (a 64-bit word) and `var 1` the accumulator, it gives the next
  accumulator. -/
  | rep (n init body : Expr)
  /-- The array of `body`'s values with `var 0` the index (a 64-bit word), for the indices below
  `n` (a word). -/
  | tab (n body : Expr)

/-- `f (n - 1) (… (f 1 (f 0 init)))`; a trap or stuck when a step is. -/
def iterate {α : Type} : Nat → (Nat → α → Res α) → α → Res α
  | 0, _, acc => .ok acc
  | n + 1, f, acc => (iterate n f acc).bind (f n)

/-- `[f 0, …, f (n - 1)]`; a trap or stuck when an element is. -/
def tabulate {α : Type} : Nat → (Nat → Res α) → Res (List α)
  | 0, _ => .ok []
  | n + 1, f => (tabulate n f).bind fun xs => (f n).bind fun x => .ok (xs ++ [x])

/-- A word's number; stuck for another kind of value. -/
def Val.count : Val → Res Nat
  | .word _ v => .ok v.toNat
  | _ => .stuck

/-- Whether a word is not 0; stuck for another kind of value. -/
def Val.cond : Val → Res Bool
  | .word _ v => .ok (v.toNat != 0)
  | _ => .stuck

/-- An expression's value in an environment. -/
def Expr.eval (env : List Val) : Expr → Res Val
  | .var i => .ofOption env[i]?
  | .lit v => if v.refFree then .ok v else .stuck
  | .nil _ => .ok (.array [])
  | .un op a => (a.eval env).bind op.eval
  | .bin op a b => (a.eval env).bind fun x => (b.eval env).bind fun y => op.eval x y
  | .tern op a b c =>
      (a.eval env).bind fun x => (b.eval env).bind fun y => (c.eval env).bind fun z =>
        op.eval x y z
  | .ite c t e =>
      (c.eval env).bind fun c => c.cond.bind fun c => if c then t.eval env else e.eval env
  | .bind v body => (v.eval env).bind fun x => body.eval (x :: env)
  | .trap t => .trap t
  | .rep n init body =>
      (n.eval env).bind fun n => n.count.bind fun n => (init.eval env).bind fun acc =>
        iterate n (fun i acc => body.eval (.idx i :: acc :: env)) acc
  | .tab n body =>
      (n.eval env).bind fun n => n.count.bind fun n =>
        (tabulate n fun i => body.eval (.idx i :: env)).bind fun xs => .ok (.array xs)

/-! ### The operations on values of the right kind

`Un.eval`, `Bin.eval` and `Tern.eval` are each one match on the operation and its operands. These
are their cases, for `simp` to evaluate an expression on symbolic values without unfolding the
match. -/

section Cases

variable {w : Nat} (a b : BitVec w)

@[simp] theorem Un.eval_not : Un.not.eval (.word w a) = .ok (.word w (~~~ a)) := rfl
@[simp] theorem Un.eval_neg : Un.neg.eval (.word w a) = .ok (.word w (-a)) := rfl
@[simp] theorem Un.eval_resize (w' : Nat) :
    (Un.resize w').eval (.word w a) = .ok (.word w' (a.setWidth w')) := rfl
@[simp] theorem Un.eval_sext (w' : Nat) :
    (Un.sext w').eval (.word w a) = .ok (.word w' (a.signExtend w')) := rfl
@[simp] theorem Un.eval_extract (lo w' : Nat) :
    (Un.extract lo w').eval (.word w a) = .ok (.word w' ((a >>> lo).setWidth w')) := rfl
@[simp] theorem Un.eval_proj (k : Nat) (vs : List Val) :
    (Un.proj k).eval (.tuple vs) = .ofOption vs[k]? := rfl
@[simp] theorem Un.eval_len (vs : List Val) : Un.len.eval (.array vs) = .ok (.idx vs.length) := rfl
@[simp] theorem Un.eval_refLen (r : Ref) (off n : Nat) (h : r.window = some (off, n)) :
    Un.refLen.eval (.ref r) = .ok (.idx n) := by simp [Un.eval, h]

@[simp] theorem Bin.eval_arith (op : Arith) :
    (Bin.arith op).eval (.word w a) (.word w b) = .ok (.word w (op.eval a b)) := by
  simp [Bin.eval]
@[simp] theorem Bin.eval_div (op : Div) :
    (Bin.div op).eval (.word w a) (.word w b) = (op.eval a b).bind fun r => .ok (.word w r) := by
  simp [Bin.eval]
@[simp] theorem Bin.eval_shift (op : Shift) {w' : Nat} (k : BitVec w') :
    (Bin.shift op).eval (.word w a) (.word w' k) = .ok (.word w (op.eval a k.toNat)) := rfl
@[simp] theorem Bin.eval_cmp (op : Cmp) :
    (Bin.cmp op).eval (.word w a) (.word w b) = .ok (.bool (op.eval a b)) := by
  simp [Bin.eval]
@[simp] theorem Bin.eval_ovf (op : Ovf) :
    (Bin.ovf op).eval (.word w a) (.word w b) = .ok (.bool (op.eval a b)) := by
  simp [Bin.eval]
@[simp] theorem Bin.eval_mulWide :
    (Bin.mulWide false).eval (.word w a) (.word w b) = .ok (.tuple
      [.word w (BitVec.ofNat w (a.toNat * b.toNat)),
        .word w (BitVec.ofNat w ((a.toNat * b.toNat) >>> w))]) := by
  simp [Bin.eval]
@[simp] theorem Bin.eval_concat {w' : Nat} (c : BitVec w') :
    Bin.concat.eval (.word w a) (.word w' c) = .ok (.word (w + w') (a ++ c)) := rfl
@[simp] theorem Bin.eval_cons_tuple (x : Val) (vs : List Val) :
    Bin.cons.eval x (.tuple vs) = .ok (.tuple (x :: vs)) := by cases x <;> rfl
@[simp] theorem Bin.eval_cons_array (x : Val) (vs : List Val) :
    Bin.cons.eval x (.array vs) = .ok (.array (x :: vs)) := by cases x <;> rfl
/-- An element in bounds. -/
theorem Bin.eval_get {vs : List Val} {x : Val} (h : vs[a.toNat]? = some x) :
    Bin.get.eval (.array vs) (.word w a) = .ok x := by simp [Bin.eval, h]
/-- An element of an array of words. -/
@[simp] theorem Bin.eval_get_words {w' : Nat} (xs : List (BitVec w')) :
    Bin.get.eval (.words w' xs) (.word w a)
      = if h : a.toNat < xs.length then .ok (.word w' xs[a.toNat]) else .trap .bounds := by
  by_cases h : a.toNat < xs.length <;> simp [Bin.eval, Val.words, h]
@[simp] theorem Bin.eval_append (vs vs' : List Val) :
    Bin.append.eval (.array vs) (.array vs') = .ok (.array (vs ++ vs')) := rfl

@[simp] theorem Tern.eval_addCarry (c : BitVec 1) :
    Tern.addCarry.eval (.word w a) (.word w b) (.word 1 c) = .ok (.tuple
      [.word w (BitVec.ofNat w (a.toNat + b.toNat + c.toNat)),
        .bool (decide (2 ^ w ≤ a.toNat + b.toNat + c.toNat))]) := by
  simp [Tern.eval]
@[simp] theorem Tern.eval_subBorrow (c : BitVec 1) :
    Tern.subBorrow.eval (.word w a) (.word w b) (.word 1 c) = .ok (.tuple
      [.word w (BitVec.ofInt w (a.toNat - b.toNat - c.toNat : Int)),
        .bool (decide (a.toNat < b.toNat + c.toNat))]) := by
  simp [Tern.eval]
@[simp] theorem Tern.eval_select (t e : Val) :
    Tern.select.eval (.word w a) t e = .ok (if a.toNat != 0 then t else e) := by
  cases t <;> cases e <;> rfl
/-- An element replaced in an array of words. -/
@[simp] theorem Tern.eval_set_words {w' : Nat} (xs : List (BitVec w')) (x : BitVec w') :
    Tern.set.eval (.words w' xs) (.word w a) (.word w' x)
      = if a.toNat < xs.length then .ok (.words w' (xs.set a.toNat x)) else .trap .bounds := by
  by_cases h : a.toNat < xs.length <;> simp [Tern.eval, Val.words, h, List.map_set]

@[simp] theorem Un.eval_len_words (xs : List (BitVec w)) :
    Un.len.eval (.words w xs) = .ok (.idx xs.length) := by simp [Val.words]

@[simp] theorem Val.count_word : (Val.word w a).count = .ok a.toNat := rfl
@[simp] theorem Val.cond_word : (Val.word w a).cond = .ok (a.toNat != 0) := rfl
@[simp] theorem Val.cond_bool (c : Bool) : (Val.bool c).cond = .ok c := by cases c <;> rfl

end Cases

end X86Proofs.Uir
