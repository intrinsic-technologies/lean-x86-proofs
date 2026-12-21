import X86Proofs.Uir.Lang

/-!
# UIR's type checker

Values carry no type, and an operation on a value of the wrong kind is stuck. The checker assigns
types (`Ty`) so that it is known before a program runs, or is proved, that this does not happen:
`Expr.check` gives an expression's type from its variables', `Op.check` an operation's from its
operands', and `checkProgram` checks every block of a program given each label's argument types
and the type its function returns.

A program that checks, run on arguments and a memory of its types, returns, traps or runs on; it
is stuck only where types say nothing: a freed object used, a reference the program did not derive,
a `free` of part of an object (a field's, an element's or a window's reference: `Mem.free` frees
whole objects, and a type does not say whether a reference is to one), and a call by specification
outside what the specification takes, which its type does not say either (`Libc.memcpy`'s and
`Libc.memset`'s: a count past a place, `memcpy`'s two places overlapping).
(The checker is a function; that statement is not proved here.)

Arrays of every length have one type, so a wrong length is never a type error: it is a trap
(`Trap.bounds`, `Trap.shape`).
-/

namespace X86Proofs.Uir

open X86Proofs.CFG

mutual
/-- A constant's type; `none` for a reference, an empty array (`Expr.nil` gives its type) and an
array of elements of several types. -/
def Val.type? : Val → Option Ty
  | .word w _ => some (.word w)
  | .tuple vs => (Val.types? vs).map .tuple
  | .array [] => none
  | .array (v :: vs) =>
      match v.type?, Val.types? vs with
      | some t, some ts => if ts.all (· == t) then some (.array t) else none
      | _, _ => none
  | .ref _ => none
/-- The types of a list of constants. -/
def Val.types? : List Val → Option (List Ty)
  | [] => some []
  | v :: vs =>
      match v.type?, Val.types? vs with
      | some t, some ts => some (t :: ts)
      | _, _ => none
end

/-- The type of both branches of a conditional: the same, or the other's when one never has a
value. -/
def Ty.join : Ty → Ty → Option Ty
  | .never, t => some t
  | t, .never => some t
  | t, t' => if t == t' then some t else none

def Un.check : Un → Ty → Option Ty
  | .not, .word w | .neg, .word w | .clz, .word w | .ctz, .word w | .popcount, .word w =>
      some (.word w)
  | .bswap, .word w => if w % 8 = 0 then some (.word w) else none
  | .resize w, .word _ | .sext w, .word _ | .extract _ w, .word _ => some (.word w)
  | .toBytes _, .word w => if w % 8 = 0 then some (.array .u8) else none
  | .ofBytes _ k, .array (.word 8) => some (.word (8 * k))
  | .proj k, .tuple ts => ts[k]?
  | .len, .array _ => some .u64
  | .refField k, .ref (.tuple ts) writable => (ts[k]?).map (.ref · writable)
  | .refLen, .slice _ _ => some .u64
  | .readonly, .ref t _ => some (.ref t false)
  | .readonly, .slice t _ => some (.slice t false)
  | _, _ => none

def Bin.check : Bin → Ty → Ty → Option Ty
  | .arith _, .word w, .word w' | .div _, .word w, .word w' =>
      if w = w' then some (.word w) else none
  | .shift _, .word w, .word _ => some (.word w)
  | .cmp _, .word w, .word w' | .ovf _, .word w, .word w' => if w = w' then some .bool else none
  | .mulWide _, .word w, .word w' => if w = w' then some (.tuple [.word w, .word w]) else none
  | .concat, .word w, .word w' => some (.word (w + w'))
  | .cons, t, .tuple ts => some (.tuple (t :: ts))
  | .cons, t, .array t' => if t == t' then some (.array t) else none
  | .get, .array t, .word _ => some t
  | .append, .array t, .array t' => if t == t' then some (.array t) else none
  | .replicate, .word _, t => some (.array t)
  | .refIndex, .ref (.array t) writable, .word _ => some (.ref t writable)
  | .refIndex, .slice t writable, .word _ => some (.ref t writable)
  | _, _, _ => none

def Tern.check : Tern → Ty → Ty → Ty → Option Ty
  | .addCarry, .word w, .word w', .word 1 | .subBorrow, .word w, .word w', .word 1 =>
      if w = w' then some (.tuple [.word w, .bool]) else none
  | .select, .word _, t, t' => if t == t' then some t else none
  | .set, .array t, .word _, t' => if t == t' then some (.array t) else none
  | .slice, .array t, .word _, .word _ => some (.array t)
  | .refSlice, .ref (.array t) writable, .word _, .word _ => some (.slice t writable)
  | .refSlice, .slice t writable, .word _, .word _ => some (.slice t writable)
  | _, _, _, _ => none

/-- An expression's type, its variables of the types `env`. -/
def Expr.check (env : List Ty) : Expr → Option Ty
  | .var i => env[i]?
  | .lit v => v.type?
  | .nil t => some (.array t)
  | .un op a => (a.check env).bind op.check
  | .bin op a b => (a.check env).bind fun x => (b.check env).bind fun y => op.check x y
  | .tern op a b c =>
      (a.check env).bind fun x => (b.check env).bind fun y => (c.check env).bind fun z =>
        op.check x y z
  | .ite c t e =>
      match c.check env with
      | some (.word _) => (t.check env).bind fun x => (e.check env).bind fun y => x.join y
      | _ => none
  | .bind v body => (v.check env).bind fun x => body.check (x :: env)
  | .trap _ => some .never
  | .rep n init body =>
      match n.check env with
      | some (.word _) =>
          (init.check env).bind fun acc => (body.check (.u64 :: acc :: env)).bind fun acc' =>
            if acc' == acc then some acc else none
      | _ => none
  | .tab n body =>
      match n.check env with
      | some (.word _) => (body.check (.u64 :: env)).map .array
      | _ => none

/-- An operation's type, from its operands'. -/
def Op.check : {n : Nat} → Op n → Vector Ty n → Option Ty
  | _, .pure e, ts => e.check ts.toList
  | _, .load, ts =>
      match ts[0] with
      | .ref t _ => some t
      | .slice t _ => some (.array t)
      | _ => none
  | _, .store, ts =>
      match ts[0] with
      | .ref t true => if ts[1] == t then some .unit else none
      | .slice t true => if ts[1] == .array t then some .unit else none
      | _ => none
  | _, .alloc, ts => some (.ref ts[0] true)
  | _, .free, ts =>
      match ts[0] with
      | .ref _ true => some .unit
      | _ => none
  | _, .spec f, ts => f.check ts

section Program

variable {Label : Type} {signature : Label → Nat}

/-- What a program's labels are typed with: each block's argument types, and the type the
block's function returns. A function is the blocks that jump to one another; a call's
continuation is a block of the caller, whose first argument has the callee's return type. -/
structure Types (Label : Type) (signature : Label → Nat) where
  arguments : (label : Label) → Vector Ty (signature label)
  result : Label → Ty

/-- The types of the values `operands` of a scope. -/
def selectTypes {n arity : Nat} (scope : Vector Ty n) (operands : Vector (Fin n) arity) :
    List Ty :=
  operands.toList.map fun i => scope[i]

/-- An edge passes its target's argument types, inside a function returning `result`. -/
def checkEdge (types : Types Label signature) (result : Ty) {n : Nat} (scope : Vector Ty n)
    (edge : Edge Label signature n) : Bool :=
  selectTypes scope edge.arguments == (types.arguments edge.target).toList
    && types.result edge.target == result

def checkTerminator (types : Types Label signature) (result : Ty) {n : Nat}
    (scope : Vector Ty n) : Terminator Label signature 1 n → Bool
  | .br edge => checkEdge types result scope edge
  | .condBr condition onTrue onFalse =>
      (match scope[condition] with
        | .word _ => true
        | _ => false)
      && checkEdge types result scope onTrue && checkEdge types result scope onFalse
  -- a jump table's jump, for lifted code: not in the UIR language, whose dialect has no `equal`,
  -- so that a `switch` would be stuck
  | .switch _ _ | .switchBr _ _ | .switchCall _ _ _ => false
  | .call callee cont =>
      selectTypes scope callee.arguments == (types.arguments callee.target).toList
        && types.result callee.target :: selectTypes scope cont.kept
          == (types.arguments cont.target).toList
        && types.result cont.target == result && cont.guard.isNone
  | .ret values tag => scope[values[0]] == result && tag.isNone

/-- A block's body checks, with a scope of the types `scope`, inside a function returning
`result`. -/
def checkBlock (types : Types Label signature) (result : Ty) {n : Nat} :
    Block Op Label signature 1 n → Vector Ty n → Bool
  | .letOp op operands next, scope =>
      match op.check ⟨(selectTypes scope operands).toArray, by simp [selectTypes]⟩ with
      | some t => checkBlock types result next (scope.push t)
      | none => false
  | .terminate terminator, scope => checkTerminator types result scope terminator

/-- Every block of `labels` checks. -/
def checkProgram (program : Program Label signature) (types : Types Label signature)
    (labels : List Label) : Bool :=
  labels.all fun label =>
    checkBlock types (types.result label) (program.blocks label) (types.arguments label)

end Program

end X86Proofs.Uir
