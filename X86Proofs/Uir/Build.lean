import X86Proofs.Uir.Lang

/-!
# Writing UIR expressions with Lean's binders

`Term` is an expression awaiting the number of variables in scope where it is used, so that a
variable is a Lean variable and its de Bruijn index is computed: `Term.let_ v fun x => …`,
`Term.rep n init fun i acc => …`. `Term.fn2 fun x y => …` is the expression of an operation with
two operands (`fn0` to `fn6`), to give to `Op.pure`.
-/

namespace X86Proofs.Uir

/-- An expression, given the number of variables in scope. -/
abbrev Term := Nat → Expr

namespace Term

/-- The variable bound when `d` variables were in scope. -/
def bound (d : Nat) : Term := fun d' => .var (d' - d - 1)

/-- Operand `i` of an operation with `n` operands. -/
def arg (n i : Nat) : Term := fun d => .var (d - n + i)

/-- The expression of an operation with `n` operands. -/
def close (n : Nat) (t : Term) : Expr := t n

def lit (v : Val) : Term := fun _ => .lit v
def un (op : Un) (a : Term) : Term := fun d => .un op (a d)
def bin (op : Bin) (a b : Term) : Term := fun d => .bin op (a d) (b d)
def tern (op : Tern) (a b c : Term) : Term := fun d => .tern op (a d) (b d) (c d)

/-! ### Words -/

/-- The `w`-bit word of the number `v`. -/
def word (w : Nat) (v : Nat) : Term := lit (.word w (BitVec.ofNat w v))
abbrev u8 := word 8
abbrev u32 := word 32
abbrev u64 := word 64
/-- The truth values. -/
def tt : Term := word 1 1
def ff : Term := word 1 0
/-- The array of the `w`-bit words `vs`: a table. -/
def table (w : Nat) (vs : List (BitVec w)) : Term := lit (.words w vs)

instance : Add Term := ⟨bin (.arith .add)⟩
instance : Sub Term := ⟨bin (.arith .sub)⟩
instance : Mul Term := ⟨bin (.arith .mul)⟩
instance : AndOp Term := ⟨bin (.arith .and)⟩
instance : OrOp Term := ⟨bin (.arith .or)⟩
instance : XorOp Term := ⟨bin (.arith .xor)⟩
instance : Complement Term := ⟨un .not⟩
instance : Neg Term := ⟨un .neg⟩

@[simp] theorem add_apply (a b : Term) (d : Nat) :
    (a + b) d = .bin (.arith .add) (a d) (b d) := rfl
@[simp] theorem sub_apply (a b : Term) (d : Nat) :
    (a - b) d = .bin (.arith .sub) (a d) (b d) := rfl
@[simp] theorem mul_apply (a b : Term) (d : Nat) :
    (a * b) d = .bin (.arith .mul) (a d) (b d) := rfl
@[simp] theorem and_apply (a b : Term) (d : Nat) :
    (a &&& b) d = .bin (.arith .and) (a d) (b d) := rfl
@[simp] theorem or_apply (a b : Term) (d : Nat) :
    (a ||| b) d = .bin (.arith .or) (a d) (b d) := rfl
@[simp] theorem xor_apply (a b : Term) (d : Nat) :
    (a ^^^ b) d = .bin (.arith .xor) (a d) (b d) := rfl
@[simp] theorem not_apply (a : Term) (d : Nat) : (~~~ a) d = .un .not (a d) := rfl
@[simp] theorem neg_apply (a : Term) (d : Nat) : (-a) d = .un .neg (a d) := rfl

def udiv := bin (.div .udiv)
def urem := bin (.div .urem)
def sdiv := bin (.div .sdiv)
def srem := bin (.div .srem)
def shl := bin (.shift .shl)
def lshr := bin (.shift .lshr)
def ashr := bin (.shift .ashr)
def rotl := bin (.shift .rotl)
def rotr := bin (.shift .rotr)
def eq := bin (.cmp .eq)
def ne := bin (.cmp .ne)
def ult := bin (.cmp .ult)
def ule := bin (.cmp .ule)
def slt := bin (.cmp .slt)
def sle := bin (.cmp .sle)
def ovf (op : Ovf) := bin (.ovf op)
def mulWide := bin (.mulWide false)
def smulWide := bin (.mulWide true)
def concat := bin .concat
def clz := un .clz
def ctz := un .ctz
def popcount := un .popcount
def bswap := un .bswap
def resize (w : Nat) := un (.resize w)
def sext (w : Nat) := un (.sext w)
def extract (lo w : Nat) := un (.extract lo w)
def toBytes (bigEndian : Bool) := un (.toBytes bigEndian)
def ofBytes (bigEndian : Bool) (k : Nat) := un (.ofBytes bigEndian k)
def addCarry := tern .addCarry
def subBorrow := tern .subBorrow
def select := tern .select

/-! ### Tuples and arrays -/

def proj (k : Nat) := un (.proj k)
def cons := bin .cons
/-- The tuple of `xs`. -/
def tuple (xs : List Term) : Term := xs.foldr cons (lit (.tuple []))
/-- The array of `xs`, elements of type `t`. -/
def array (t : Ty) (xs : List Term) : Term := xs.foldr cons (fun _ => .nil t)
def len := un .len
def get := bin .get
def set := tern .set
def slice := tern .slice
def append := bin .append
def replicate := bin .replicate

/-! ### References -/

def refField (k : Nat) := un (.refField k)
def refLen := un .refLen
def readonly := un .readonly
def refIndex := bin .refIndex
def refSlice := tern .refSlice

/-! ### Control -/

def ite (c t e : Term) : Term := fun d => .ite (c d) (t d) (e d)
def trap (t : Trap) : Term := fun _ => .trap t
/-- `x` if `c`, else the trap `t`. -/
def assert (c : Term) (t : Trap) (x : Term) : Term := ite c x (trap t)

/-- `body x` with `x` the value of `v` (`Expr.bind`). Write it `let_`: under `open Term`, a bare
`bind` is also the monad's `Bind.bind` (exported from the prelude), and Lean elaborates each
alternative of an ambiguous name, its arguments with it, so that `bind`s nested `n` deep cost
`2 ^ n` elaborations. -/
def let_ (v : Term) (body : Term → Term) : Term :=
  fun d => .bind (v d) (body (bound d) (d + 1))

/-- `let_` under another name, for the programs written with it; slow nested under
`open Term` (see `let_`). Its body is `let_`'s, not `let_` itself, so that unfolding it
(`simp only [Term.bind]`) gives the `Expr.bind` expression directly. -/
def bind (v : Term) (body : Term → Term) : Term :=
  fun d => .bind (v d) (body (bound d) (d + 1))

/-- `body i acc` applied `n` times from `init`. -/
def rep (n : Term) (init : Term) (body : Term → Term → Term) : Term :=
  fun d => .rep (n d) (init d) (body (bound (d + 1)) (bound d) (d + 2))

/-- The array of `body i` for `i` below `n`. -/
def tab (n : Term) (body : Term → Term) : Term :=
  fun d => .tab (n d) (body (bound d) (d + 1))

end Term

/-! ### The expression of an operation, from a function of its operands -/

namespace Expr

def fn0 (t : Term) : Expr := Term.close 0 t
def fn1 (f : Term → Term) : Expr := Term.close 1 (f (Term.arg 1 0))
def fn2 (f : Term → Term → Term) : Expr := Term.close 2 (f (Term.arg 2 0) (Term.arg 2 1))
def fn3 (f : Term → Term → Term → Term) : Expr :=
  Term.close 3 (f (Term.arg 3 0) (Term.arg 3 1) (Term.arg 3 2))
def fn4 (f : Term → Term → Term → Term → Term) : Expr :=
  Term.close 4 (f (Term.arg 4 0) (Term.arg 4 1) (Term.arg 4 2) (Term.arg 4 3))
def fn5 (f : Term → Term → Term → Term → Term → Term) : Expr :=
  Term.close 5 (f (Term.arg 5 0) (Term.arg 5 1) (Term.arg 5 2) (Term.arg 5 3) (Term.arg 5 4))
def fn6 (f : Term → Term → Term → Term → Term → Term → Term) : Expr :=
  Term.close 6
    (f (Term.arg 6 0) (Term.arg 6 1) (Term.arg 6 2) (Term.arg 6 3) (Term.arg 6 4) (Term.arg 6 5))

end Expr

end X86Proofs.Uir
