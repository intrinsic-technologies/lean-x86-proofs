import X86Proofs.CFG.Eval
import X86Proofs.Uir.Refine.Lemma

/-!
# The UIR evaluator: a block's transfer on symbolic values

`UirEval.runBlock lhs discharge`, for `lhs = program.runBlock Uir.dialect ⟨label, args, mem⟩` with
a literal program and label, returns the transfer `t` the block makes and a proof of `lhs = t`.
`args` and `mem` are symbolic: words over the layout's parameters, references, a memory that is a
literal list of objects (`Mem.ofList [o₀, …]`, `⟨some o₀ :: … :: rest⟩`).

It is a recursive function on the block and on each expression, not `simp`. It computes each value
itself and applies the lemma of `Uir/Lemma/Eval.lean` that states it, with every argument given by
name (`app`): nothing is unified, no term is traversed to be rewritten, and the proof is as large
as the evaluation is long. The kernel checks it when the theorem is added.

**Values** are kept in a normal form (`canonVal`):

| Form | What |
|---|---|
| `Val.word w x` | a word; a literal `x` is a numeral (`5#64`), and every operation on literals is folded (by `BitVec`'s own operation, the kernel checking the numeral by evaluation) |
| `Val.tuple [v, …]`, `Val.array [v, …]` | a literal list of values |
| `Val.words w xs`, `Val.words w (window xs off len)` | an array of words of a length that is not a literal: a list variable, a part of one, with the proof that it is inside (`State.bounds`), or one the block updated (`xs.set k v`: a store at a run-time index, `Tern.set`; `xs ++ ys`) |
| `Val.ref ⟨obj, [path], window, writable⟩` | a reference, its fields literal (a window's numbers may be terms) |

**Side conditions** (an index in bounds, a slice inside its array, a divisor that is not 0: where
the operation would trap) are decided if closed, else given to `discharge`, which proves them from
the layout's facts; one it does not prove is an error naming it. They are never assumed.

**What is evaluated by the kernel alone** (`Eq.refl`, the value computed here): reads and writes of
a literal memory at a literal path, the reference operations, a block's operand selection, its
terminator. Each is a few reductions on the spine of a literal, never on a word's term.

A word's bytes (`Un.toBytes`) are the literal array of `(a >>> 8 i).setWidth 8` (`extract`'s form);
`Un.bswap` is `bswapSpec`. A store through a slice is of a literal array at a literal range
(`Mem.write_obj_window`); one at an element of an array of words, at any index in bounds, makes it
`xs.set k v` (`Mem.write_words_elem`); one of all of an array of words of a run-time length (whole,
or through a slice of all of it, which a read also reads as the whole list) makes it the stored
list, of the place's length (`Mem.write_words_all`, `Mem.write_words_window_all`: a copy, a fill).
A fill `Val.words w (List.replicate n x)` stays a list, expanded to its elements where it is stored
to a literal place (`expandWords`). A function given by its specification (`Op.spec`) is run by its
term (the section "Specifications", below).

Not handled (an error says which): `Expr.rep` and `Expr.tab` with a count that is not a literal,
`Expr.trap` reached, a literal that holds a reference (stuck), a conditional on a symbolic
condition one of whose branches does not evaluate, signed division, a store through a slice of
part of an array whose length is not a literal, `alloc` in a memory with a symbolic tail, a
specification's term of another head than the section "Specifications" lists.
-/

namespace X86Proofs.UirEval

open Lean Meta X86Proofs X86Proofs.CFG
open X86Proofs.Uir hiding Expr

/-- Traces of the evaluator: each operation of a block with its value. -/
initialize registerTraceClass `uir_eval

/-- Check each step's proof against its statement as it is built (slow: for debugging the
evaluator). -/
register_option uir_eval.check : Bool := {
  defValue := false
  descr := "check each step of the UIR evaluator's proof as it is built"
}

/-- The evaluator's configuration: how a side condition is proved from the context. -/
structure Config where
  discharge : Expr → MetaM (Option Expr)

/-- The evaluator's state. -/
structure State where
  /-- A window `window xs off len` ↦ a proof of `off + len ≤ xs.length`. -/
  bounds : Std.HashMap Expr Expr := {}
  /-- A table (a constant list of words) ↦ its elements. -/
  tables : Std.HashMap Expr (Array Expr) := {}
  /-- An operation at a width ↦ the function with its instance (`binApp`). -/
  fns : Std.HashMap Expr Expr := {}
  /-- The side conditions proved, for the report. -/
  sides : Nat := 0
  /-- Lemma applications built. -/
  steps : Nat := 0

abbrev M := ReaderT Config (StateRefT State MetaM)

/-! ### Building terms -/

/-- The constant `c` applied to its leading arguments, each given by its binder's name: no
unification, no elaboration. -/
def app (c : Name) (named : Array (Name × Expr)) : M Expr := do
  let info ← getConstInfo c
  let mut ty := info.type
  let mut args := #[]
  for _ in [0:named.size] do
    let .forallE n _ b _ := ty
      | throwError "uir_eval: `{c}` takes fewer than {named.size} arguments"
    let some (_, v) := named.find? (·.1 == n)
      | throwError "uir_eval: `{c}` has no value for its argument `{n}` among {named.map (·.1)}"
    args := args.push v
    ty := b
  modify fun s => { s with steps := s.steps + 1 }
  return mkAppN (mkConst c (info.levelParams.map fun _ => Level.zero)) args

def valTy : Expr := mkConst ``Val
def natTy : Expr := mkConst ``Nat
def resVal : Expr := mkApp (mkConst ``Res) valTy

/-- `Eq.refl a` for `a : α`, `α : Type`. -/
def refl (α a : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) α a

def mkOk (v : Expr) : Expr := mkApp2 (mkConst ``Res.ok) valTy v

/-- `lhs = .ok v` by the kernel's evaluation of `lhs`. -/
def okRefl (lhs v : Expr) : Expr :=
  mkApp2 (mkConst ``id [Level.zero]) (mkApp3 (mkConst ``Eq [Level.one]) resVal lhs (mkOk v))
    (refl resVal (mkOk v))

/-- `lhs = rhs` (of type `α`, a `Type`) by the kernel's evaluation. -/
def eqRefl (α lhs rhs : Expr) : Expr :=
  mkApp2 (mkConst ``id [Level.zero]) (mkApp3 (mkConst ``Eq [Level.one]) α lhs rhs) (refl α rhs)

def natLit? (e : Expr) : Option Nat := e.nat? <|> e.rawNatLit?

def bitVec (w : Expr) : Expr := mkApp (mkConst ``BitVec) w

/-- The numeral `n#w`. -/
def mkBvLit (w n : Nat) : Expr :=
  mkApp3 (mkConst ``OfNat.ofNat [Level.zero]) (bitVec (mkNatLit w)) (mkRawNatLit n)
    (mkApp2 (mkConst ``BitVec.instOfNat) (mkNatLit w) (mkRawNatLit n))

/-- `0 : BitVec w`. -/
def bvZero (w : Expr) : Expr :=
  mkApp3 (mkConst ``OfNat.ofNat [Level.zero]) (bitVec w) (mkRawNatLit 0)
    (mkApp2 (mkConst ``BitVec.instOfNat) w (mkRawNatLit 0))

/-- A bit-vector numeral's value: `n#w` or `BitVec.ofNat w n`. -/
def bvLit? (e : Expr) : Option Nat :=
  match_expr e with
  | OfNat.ofNat ty n _ => if ty.isAppOfArity ``BitVec 1 then n.rawNatLit? else none
  | BitVec.ofNat _ n => natLit? n
  | _ => none

def mkWord (w x : Expr) : Expr := mkApp2 (mkConst ``Val.word) w x
def mkBool (c : Expr) : Expr :=
  mkWord (mkNatLit 1) (mkApp (mkConst ``BitVec.ofBool) c)
def mkIdx (i : Nat) : Expr := mkWord (mkNatLit 64) (mkBvLit 64 i)
def mkValList (vs : Array Expr) : Expr :=
  vs.foldr (fun v l => mkApp3 (mkConst ``List.cons [Level.zero]) valTy v l)
    (mkApp (mkConst ``List.nil [Level.zero]) valTy)
def mkNatList (vs : Array Expr) : Expr :=
  vs.foldr (fun v l => mkApp3 (mkConst ``List.cons [Level.zero]) natTy v l)
    (mkApp (mkConst ``List.nil [Level.zero]) natTy)
def mkArray (vs : Array Expr) : Expr := mkApp (mkConst ``Val.array) (mkValList vs)
def mkTuple (vs : Array Expr) : Expr := mkApp (mkConst ``Val.tuple) (mkValList vs)
def mkWords (w xs : Expr) : Expr := mkApp2 (mkConst ``Val.words) w xs
def mkWindow (w xs off len : Expr) : Expr :=
  mkApp4 (mkConst ``window) (bitVec w) xs off len
def boolLit (b : Bool) : Expr := mkConst (if b then ``Bool.true else ``Bool.false)
def boolLit? (e : Expr) : Option Bool :=
  if e.isConstOf ``Bool.true then some true else if e.isConstOf ``Bool.false then some false
  else none

/-- A reference's parts. -/
structure RefParts where
  obj : Expr
  path : Array Expr
  /-- `none`, or the window's offset and length. -/
  window : Option (Expr × Expr)
  writable : Expr

def natPair : Expr := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) natTy natTy

def mkRef (r : RefParts) : Expr :=
  let win := match r.window with
    | none => mkApp (mkConst ``Option.none [Level.zero]) natPair
    | some (o, l) => mkApp2 (mkConst ``Option.some [Level.zero]) natPair
        (mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) natTy natTy o l)
  mkApp (mkConst ``Val.ref) (mkApp4 (mkConst ``Ref.mk) r.obj (mkNatList r.path) win r.writable)

/-- The elements of a list whose spine is a literal after `whnfR` of each cell. -/
partial def listElems? (l : Expr) (acc : Array Expr := #[]) : MetaM (Option (Array Expr)) := do
  let l ← whnfR l
  match_expr l with
  | List.nil _ => return some acc
  | List.cons _ a t => listElems? t (acc.push a)
  | _ => return none

/-- A natural number term as a numeral where it evaluates to one. -/
def normNat (e : Expr) : MetaM Expr := do
  if let some n := natLit? e then return mkNatLit n
  if e.hasFVar || e.hasMVar then return e
  match ← (evalNat e).run with
  | some n => return mkNatLit n
  | none =>
    let e' ← withDefault (whnf e)
    return match natLit? e' with
      | some n => mkNatLit n
      | none => e

/-! ### Values in normal form -/

/-- `x.toNat` of a closed bit vector `x : BitVec w`, by Lean's evaluation of the compiled code. -/
unsafe def closedToNatUnsafe (w x : Expr) : MetaM Nat :=
  evalExpr Nat (mkConst ``Nat) (mkApp2 (mkConst ``BitVec.toNat) w x)

@[implemented_by closedToNatUnsafe]
opaque closedToNat (w x : Expr) : MetaM Nat

/-- The number of a closed word that is not a numeral (a table's `BitVec.ofInt 16 (-75)`,
`setWidth 16 (62 : BitVec 32)`), so that it is written as one: the kernel checks the numeral
against the term by evaluation where it is used. -/
def closedWord? (w x : Expr) : MetaM (Option Nat) := do
  if x.hasFVar || x.hasMVar || x.hasLooseBVars || (bvLit? x).isSome then return none
  let some wv := natLit? w | return none
  try return some ((← closedToNat w x) % 2 ^ wv) catch _ => return none

/-- A value in the evaluator's normal form (the module's table), definitionally equal to `v`. -/
partial def canonVal (v : Expr) : MetaM Expr := do
  let v ← whnfR v
  match_expr v with
  | Val.word w x =>
    let w ← normNat w
    match natLit? w, bvLit? x with
    | some wv, some n => return mkWord w (mkBvLit wv (n % 2 ^ wv))
    | some wv, none =>
      match ← closedWord? w x with
      | some n => return mkWord w (mkBvLit wv n)
      | none => return mkWord w x
    | _, _ => return mkWord w x
  | Val.bool b => return mkBool b
  | Val.tuple l =>
    let some xs ← listElems? l | return v
    return mkTuple (← xs.mapM canonVal)
  | Val.array l =>
    if let some xs ← listElems? l then return mkArray (← xs.mapM canonVal)
    -- `xs.map (.word w)`: an array of words
    match_expr l with
    | List.map _ _ f xs =>
      if f.isAppOfArity ``Val.word 1 then canonVal (mkWords f.appArg! xs) else return v
    | _ => return v
  | Val.words w xs =>
    let w ← normNat w
    match ← listElems? xs with
    | some elems => return mkArray (← elems.mapM fun x => canonVal (mkWord w x))
    | none => return mkWords w xs
  | Val.ref r =>
    let r ← whnfR r
    let_expr Ref.mk obj path win wr := r | return v
    let some path ← listElems? path | return v
    let win ← whnfR win
    let window ← match_expr win with
      | Option.some _ p =>
        let p ← whnfR p
        let_expr Prod.mk _ _ o l := p | return v
        pure (some (← normNat o, ← normNat l))
      | _ => pure none
    return mkRef { obj := ← normNat obj, path := ← path.mapM normNat, window, writable := ← whnfR wr }
  | _ => return v

def word? (v : Expr) : Option (Expr × Expr) :=
  if v.isAppOfArity ``Val.word 2 then some (v.appFn!.appArg!, v.appArg!) else none

def arrayLit? (v : Expr) : Option (Array Expr) :=
  if v.isAppOfArity ``Val.array 1 then Eval.listElements? v.appArg! else none

def tupleLit? (v : Expr) : Option (Array Expr) :=
  if v.isAppOfArity ``Val.tuple 1 then Eval.listElements? v.appArg! else none

/-- An array of words: its width and its list. -/
def words? (v : Expr) : Option (Expr × Expr) :=
  if v.isAppOfArity ``Val.words 2 then some (v.appFn!.appArg!, v.appArg!) else none

/-- A window `window xs off len`: the list, the offset, the length. -/
def window? (xs : Expr) : Option (Expr × Expr × Expr) :=
  if xs.isAppOfArity ``window 4 then some (xs.getArg! 1, xs.getArg! 2, xs.getArg! 3) else none

def ref? (v : Expr) : Option RefParts := do
  guard (v.isAppOfArity ``Val.ref 1)
  let r := v.appArg!
  guard (r.isAppOfArity ``Ref.mk 4)
  let path ← Eval.listElements? (r.getArg! 1)
  let win := r.getArg! 2
  let window ← if win.isAppOfArity ``Option.some 2 then
      let p := win.appArg!
      if p.isAppOfArity ``Prod.mk 4 then some (some (p.appFn!.appArg!, p.appArg!)) else none
    else if win.isAppOfArity ``Option.none 1 then some none else none
  return { obj := r.getArg! 0, path, window, writable := r.getArg! 3 }

/-- Whether a value's shape is literal throughout: `Val.sameShape` evaluates on it. -/
partial def shapeLiteral (v : Expr) : Bool :=
  if (word? v).isSome then true
  else if let some xs := arrayLit? v then xs.all shapeLiteral
  else if let some xs := tupleLit? v then xs.all shapeLiteral
  else (ref? v).isSome

/-! ### Side conditions and numbers -/

def fail {α : Type} (msg : MessageData) : M α := throwError "uir_eval: {msg}"

/-- A proof of the side condition `p`: decided if closed, else from the context (`discharge`). -/
def side (p : Expr) (what : String) : M Expr := do
  modify fun s => { s with sides := s.sides + 1 }
  let decided : Option Bool ← do
    if p.hasFVar || p.hasMVar then pure none
    else
      try
        let r ← withDefault (whnf (← mkDecide p))
        pure (if r.isConstOf ``Bool.true then some true
          else if r.isConstOf ``Bool.false then some false else none)
      catch _ => pure none
  match decided with
  | some true => return ← mkDecideProof p
  | some false => fail m!"the UIR traps: {what} fails{indentExpr p}"
  | none => pure ()
  match ← (← read).discharge p with
  | some h => return h
  | none => fail m!"{what} is not proved from the layout's facts (the UIR traps where it fails){indentExpr p}"

def mkNatAdd (a b : Expr) : Expr :=
  mkApp6 (mkConst ``HAdd.hAdd [Level.zero, Level.zero, Level.zero]) natTy natTy natTy
    (mkApp2 (mkConst ``instHAdd [Level.zero]) natTy (mkConst ``instAddNat)) a b
def mkNatLe (a b : Expr) : Expr := mkApp4 (mkConst ``LE.le [Level.zero]) natTy (mkConst ``instLENat) a b
def mkNatLt (a b : Expr) : Expr := mkApp4 (mkConst ``LT.lt [Level.zero]) natTy (mkConst ``instLTNat) a b
def mkLength (α xs : Expr) : Expr := mkApp2 (mkConst ``List.length [Level.zero]) α xs

/-- `a + b` with literals folded, and a proof of `a + b = it`. -/
def natAdd (a b : Expr) : Expr × Expr :=
  let sum := mkNatAdd a b
  match natLit? a, natLit? b with
  | some 0, _ => (b, mkApp (mkConst ``Nat.zero_add) b)
  | _, some 0 => (a, mkApp (mkConst ``Nat.add_zero) a)
  | some x, some y => (mkNatLit (x + y), eqRefl natTy sum (mkNatLit (x + y)))
  | _, some y =>
    if a.isAppOfArity ``HAdd.hAdd 6 then
      match natLit? a.appArg! with
      | some x =>
        let s := a.appFn!.appArg!
        (mkNatAdd s (mkNatLit (x + y)),
          mkApp2 (mkConst ``id [Level.zero])
            (mkApp3 (mkConst ``Eq [Level.one]) natTy sum (mkNatAdd s (mkNatLit (x + y))))
            (mkApp3 (mkConst ``Nat.add_assoc) s a.appArg! b))
      | none => (sum, refl natTy sum)
    else (sum, refl natTy sum)
  | _, _ => (sum, refl natTy sum)

/-- A word's number `k`, and a proof of `x.toNat = k`: a numeral for a numeral. -/
def toNatOf (w x : Expr) : Expr × Expr :=
  let t := mkApp2 (mkConst ``BitVec.toNat) w x
  match bvLit? x with
  | some n => (mkNatLit n, eqRefl natTy t (mkNatLit n))
  | none => (t, refl natTy t)

/-- The elements of a table: a constant list of words. -/
def tableElems? (xs : Expr) : M (Option (Array Expr)) := do
  if let some es := (← get).tables[xs]? then return some es
  if xs.hasFVar || xs.hasMVar then return none
  let rec go (l : Expr) (acc : Array Expr) (fuel : Nat) : MetaM (Option (Array Expr)) := do
    match fuel with
    | 0 => return none
    | fuel + 1 =>
      let l ← withDefault (whnf l)
      match_expr l with
      | List.nil _ => return some acc
      | List.cons _ a t => go t (acc.push a) fuel
      | _ => return none
  let some es ← go xs #[] 100000 | return none
  -- a closed element that is not a numeral, as one (the kernel checks it by evaluation)
  let ty ← whnfR (← inferType xs)
  let es ← if ty.isAppOfArity ``List 1 && ty.appArg!.isAppOfArity ``BitVec 1 then
      let w := ty.appArg!.appArg!
      es.mapM fun e => do
        match ← closedWord? w e, natLit? w with
        | some n, some wv => pure (mkBvLit wv n)
        | _, _ => pure e
    else pure es
  modify fun s => { s with tables := s.tables.insert xs es }
  return some es

/-- The proof that the window `xs` (a `window` term) is inside its list. -/
def boundOf (xs : Expr) : M Expr := do
  match (← get).bounds[xs]? with
  | some h => return h
  | none => fail m!"no bound is known for the window{indentExpr xs}"

def setBound (xs h : Expr) : M Unit := modify fun s => { s with bounds := s.bounds.insert xs h }

/-! ### Operations -/

/-- With a step's proof `p : lhs = .ok (.word w x)` and `x` an operation on numerals with value
`n`: the numeral and `lhs = .ok (.word w n#w)`. -/
def folded (w : Expr) (wv : Nat) (x : Expr) (n : Nat) (lhs p : Expr) : M (Expr × Expr) := do
  let lit := mkBvLit wv (n % 2 ^ wv)
  let h := eqRefl (bitVec w) x lit
  return (mkWord w lit, ← app ``ok_word_congr #[(`w, w), (`r, lhs), (`x, x), (`y, lit), (`p, p), (`h, h)])

/-- A literal word's number: a numeral, or `BitVec.ofBool` of a literal (a comparison's value). -/
def litNum? (x : Expr) : Option Nat :=
  match bvLit? x with
  | some n => some n
  | none =>
    if x.isAppOfArity ``BitVec.ofBool 1 then (boolLit? x.appArg!).map fun b => if b then 1 else 0
    else none

/-- `p : lhs = .ok v'` as a proof of `lhs = .ok v`, `v'` and `v` the same value by evaluation (a
step on literals, its value computed here). -/
def castOk (lhs v p : Expr) : Expr :=
  mkApp2 (mkConst ``id [Level.zero]) (mkApp3 (mkConst ``Eq [Level.one]) resVal lhs (mkOk v)) p

/-- The word `n` of `w` bits. -/
def bvOf (w n : Nat) : BitVec w := BitVec.ofNat w n

/-- An overflow test by its constructor's name. -/
def ovfOf? : Name → Option Ovf
  | ``Ovf.uadd => some .uadd
  | ``Ovf.usub => some .usub
  | ``Ovf.umul => some .umul
  | ``Ovf.sadd => some .sadd
  | ``Ovf.ssub => some .ssub
  | ``Ovf.smul => some .smul
  | _ => none

/-- The bytes `bytesOfWord a k` (`Un.toBytes`'s), written out: byte `i` is `(a >>> 8 i).setWidth 8`,
a numeral for a numeral. -/
def bytesOf (w a : Expr) (k : Nat) : M (Array Expr) := do
  let mut out := #[]
  for i in [0:k] do
    match bvLit? a with
    | some n => out := out.push (mkWord (mkNatLit 8) (mkBvLit 8 ((n >>> (8 * i)) % 256)))
    | none =>
      let sh ← mkAppM ``HShiftRight.hShiftRight #[a, mkNatLit (8 * i)]
      out := out.push (mkWord (mkNatLit 8) (mkApp3 (mkConst ``BitVec.setWidth) w (mkNatLit 8) sh))
  return out

/-- The value of a unary operation, and a proof of `op.eval x = .ok v`. -/
def evalUn (op x : Expr) : M (Expr × Expr) := do
  let lhs := mkApp2 (mkConst ``Un.eval) op x
  let byRefl (v : Expr) : M (Expr × Expr) := return (v, okRefl lhs v)
  let opName := op.getAppFn.constName?.getD .anonymous
  match opName with
  | ``Un.not | ``Un.neg =>
    let some (w, a) := word? x | fail m!"`{op}` of a value that is not a word{indentExpr x}"
    let (lem, f) := if opName == ``Un.not then (``Un.eval_not, ``Complement.complement)
      else (``Un.eval_neg, ``Neg.neg)
    let r ← mkAppM f #[a]
    let p ← app lem #[(`w, w), (`a, a)]
    match natLit? w, bvLit? a with
    | some wv, some n =>
      folded w wv r (if opName == ``Un.not then 2 ^ wv - 1 - n else 2 ^ wv - n) lhs p
    | _, _ => return (mkWord w r, p)
  | ``Un.resize =>
    let some (w, a) := word? x | fail m!"`resize` of a value that is not a word{indentExpr x}"
    let w' := op.appArg!
    let p ← app ``Un.eval_resize #[(`w, w), (`a, a), (`w', w')]
    let r := mkApp3 (mkConst ``BitVec.setWidth) w w' a
    match natLit? w', bvLit? a with
    | some wv, some n => folded w' wv r n lhs p
    | _, _ =>
      if w == w' then
        let h := mkApp2 (mkConst ``BitVec.setWidth_eq) w a
        return (mkWord w a,
          ← app ``ok_word_congr #[(`w, w), (`r, lhs), (`x, r), (`y, a), (`p, p), (`h, h)])
      return (mkWord w' r, p)
  | ``Un.sext =>
    let some (w, a) := word? x | fail m!"`sext` of a value that is not a word{indentExpr x}"
    let w' := op.appArg!
    let r := mkApp3 (mkConst ``BitVec.signExtend) w w' a
    let p ← app ``Un.eval_sext #[(`w, w), (`a, a), (`w', w')]
    match natLit? w, natLit? w', bvLit? a with
    | some wv, some wv', some n => folded w' wv' r ((bvOf wv n).signExtend wv').toNat lhs p
    | _, _, _ => return (mkWord w' r, p)
  | ``Un.extract =>
    let some (w, a) := word? x | fail m!"`extract` of a value that is not a word{indentExpr x}"
    let (lo, w') := (op.appFn!.appArg!, op.appArg!)
    let sh ← mkAppM ``HShiftRight.hShiftRight #[a, lo]
    let r := mkApp3 (mkConst ``BitVec.setWidth) w w' sh
    let p ← app ``Un.eval_extract #[(`w, w), (`a, a), (`lo, lo), (`w', w')]
    match natLit? w', natLit? lo, bvLit? a with
    | some wv', some lov, some n => folded w' wv' r (n >>> lov) lhs p
    | _, _, _ => return (mkWord w' r, p)
  | ``Un.bswap =>
    let some (w, a) := word? x | fail m!"`bswap` of a value that is not a word{indentExpr x}"
    let some wv := natLit? w | fail m!"`bswap` of a word whose width is not a literal"
    unless wv % 8 == 0 do fail m!"`bswap` of a word of {wv} bits (stuck)"
    let r := mkApp2 (mkConst ``X86Proofs.bswapSpec) w a
    let p ← app ``Un.eval_bswap #[(`w, w), (`a, a), (`hw, refl natTy (mkNatLit 0))]
    match bvLit? a with
    | some n => folded w wv r (bswapSpec (bvOf wv n)).toNat lhs p
    | none => return (mkWord w r, p)
  | ``Un.toBytes =>
    let some (w, a) := word? x | fail m!"`toBytes` of a value that is not a word{indentExpr x}"
    let some wv := natLit? w | fail m!"`toBytes` of a word whose width is not a literal"
    unless wv % 8 == 0 do fail m!"`toBytes` of a word of {wv} bits (stuck)"
    let be := op.appArg!
    let some bev := boolLit? be | fail m!"`toBytes` of an order that is not a literal"
    let bs ← bytesOf w a (wv / 8)
    let bs := if bev then bs.reverse else bs
    let vs := mkValList bs
    let p ← app ``Un.eval_toBytes #[(`w, w), (`k, mkNatLit (wv / 8)), (`be, be), (`a, a), (`vs, vs),
      (`hw, refl natTy w), (`h, refl (mkApp (mkConst ``List [Level.zero]) valTy) vs)]
    return (mkArray bs, p)
  | ``Un.ofBytes =>
    let (be, k) := (op.appFn!.appArg!, op.appArg!)
    let some kv := natLit? k | fail m!"`ofBytes` of a count that is not a literal"
    let some bev := boolLit? be | fail m!"`ofBytes` of an order that is not a literal"
    let W := mkNatLit (8 * kv)
    let hw := eqRefl natTy (mkNatLit (8 * kv)) W
    let x' := match arrayLit? x with
      | some vs =>
        match vs.mapM fun v => (word? v).map (·.2) with
        | some bs => mkWords (mkNatLit 8) (bs.foldr (fun b l =>
            mkApp3 (mkConst ``List.cons [Level.zero]) (bitVec (mkNatLit 8)) b l)
            (mkApp (mkConst ``List.nil [Level.zero]) (bitVec (mkNatLit 8))))
        | none => x
      | none => x
    let some (w, bs) := words? x' | fail m!"`ofBytes` of a value that is not an array of bytes{indentExpr x}"
    unless natLit? w == some 8 do fail m!"`ofBytes` of an array of words of {w} bits"
    if let some (xs, off, len) := window? bs then
      if natLit? len == some kv then
        let hb ← boundOf bs
        if bev then
          return (mkWord W (mkApp2 (mkConst ``X86Proofs.bswapSpec) W (mkApp3 (mkConst ``leWord) W xs off)),
            ← app ``Un.eval_ofBytes_window_be #[(`k, k), (`w, W), (`bs, xs), (`off, off), (`hw, hw), (`hb, hb)])
        return (mkWord W (mkApp3 (mkConst ``leWord) W xs off),
          ← app ``Un.eval_ofBytes_window #[(`k, k), (`w, W), (`bs, xs), (`off, off), (`hw, hw), (`hb, hb)])
    let lenE := mkLength (bitVec (mkNatLit 8)) bs
    let h ← match arrayLit? x with
      | some vs =>
        unless vs.size == kv do fail m!"the UIR traps: `ofBytes {kv}` of {vs.size} bytes"
        pure (eqRefl natTy lenE k)
      | none => side (← mkEq lenE k) "the length of `ofBytes`'s array"
    let p ← app ``Un.eval_ofBytes_words #[(`be, be), (`k, k), (`w, W), (`bs, bs), (`hw, hw), (`h, h)]
    let r := mkApp3 (mkConst ``wordOfBytes) be W bs
    -- literal bytes: the word's numeral
    if let some vs := arrayLit? x then
      if let some ns := vs.mapM (fun v => (word? v).bind fun (_, b) => bvLit? b) then
        let ns := if bev then ns.reverse else ns
        return ← folded W (8 * kv) r (ns.foldr (fun b acc => b + 256 * acc) 0) lhs p
    return (mkWord W r, p)
  | ``Un.proj =>
    let some vs := tupleLit? x | fail m!"`proj` of a value that is not a literal tuple{indentExpr x}"
    let some kv := natLit? op.appArg! | fail m!"`proj` of a field that is not a literal"
    let some v := vs[kv]? | fail m!"`proj {kv}` of a tuple of {vs.size} fields (stuck)"
    byRefl v
  | ``Un.len =>
    if let some vs := arrayLit? x then return ← byRefl (mkIdx vs.size)
    let some (w, xs) := words? x | fail m!"`len` of a value that is not an array{indentExpr x}"
    if let some (xs0, off, len) := window? xs then
      let hb ← boundOf xs
      let r := match natLit? len with
        | some n => mkBvLit 64 n
        | none => mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) len
      return (mkWord (mkNatLit 64) r,
        ← app ``Un.eval_len_window #[(`w, w), (`xs, xs0), (`off, off), (`len, len), (`hb, hb)])
    return (mkWord (mkNatLit 64) (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkLength (bitVec w) xs)),
      ← app ``Un.eval_len_words' #[(`w, w), (`xs, xs)])
  | ``Un.refField =>
    let some r := ref? x | fail m!"`refField` of a value that is not a literal reference{indentExpr x}"
    unless r.window.isNone do fail m!"`refField` of a slice (stuck)"
    byRefl (mkRef { r with path := r.path.push (← normNat op.appArg!) })
  | ``Un.refLen =>
    let some r := ref? x | fail m!"`refLen` of a value that is not a literal reference{indentExpr x}"
    let some (_, n) := r.window | fail m!"`refLen` of a reference that is not a slice (stuck)"
    let r := match natLit? n with
      | some n => mkBvLit 64 n
      | none => mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) n
    byRefl (mkWord (mkNatLit 64) r)
  | ``Un.readonly =>
    let some r := ref? x | fail m!"`readonly` of a value that is not a literal reference{indentExpr x}"
    byRefl (mkRef { r with writable := boolLit false })
  | ``Un.clz | ``Un.ctz | ``Un.popcount =>
    let some (w, a) := word? x | fail m!"`{op}` of a value that is not a word{indentExpr x}"
    let f := if opName == ``Un.clz then ``countLeadingZeros
      else if opName == ``Un.ctz then ``countTrailingZeros else ``countOnes
    if let (some wv, some n) := (natLit? w, bvLit? a) then
      let c := if opName == ``Un.clz then countLeadingZeros (bvOf wv n)
        else if opName == ``Un.ctz then countTrailingZeros (bvOf wv n) else countOnes (bvOf wv n)
      return ← byRefl (mkWord w (mkBvLit wv (c % 2 ^ wv)))
    byRefl (mkWord w (mkApp2 (mkConst ``BitVec.ofNat) w (mkApp2 (mkConst f) w a)))
  | _ => fail m!"the operation `{op}` is not handled"

/-- The lemma, the function and the function on numbers of an arithmetic operation. -/
def arithOf (op : Name) : Option (Name × Name × (Nat → Nat → Nat → Nat)) :=
  match op with
  | ``Arith.add => some (``Bin.eval_add, ``HAdd.hAdd, fun _ a b => a + b)
  | ``Arith.sub => some (``Bin.eval_sub, ``HSub.hSub, fun w a b => a + 2 ^ w - b)
  | ``Arith.mul => some (``Bin.eval_mul, ``HMul.hMul, fun _ a b => a * b)
  | ``Arith.and => some (``Bin.eval_and, ``HAnd.hAnd, fun _ a b => a &&& b)
  | ``Arith.or => some (``Bin.eval_or, ``HOr.hOr, fun _ a b => a ||| b)
  | ``Arith.xor => some (``Bin.eval_xor, ``HXor.hXor, fun _ a b => a ^^^ b)
  | _ => none

/-- `f a b` for a homogeneous operation `f` on words of `w` bits (`HAdd.hAdd`, …): the function
with its instance is built once per operation and width. -/
def binApp (f : Name) (w a b : Expr) : M Expr := do
  let key := mkApp (mkConst f) w
  if let some g := (← get).fns[key]? then return mkApp2 g a b
  let r ← mkAppM f #[a, b]
  let g := r.appFn!.appFn!
  modify fun s => { s with fns := s.fns.insert key g }
  return mkApp2 g a b

/-- The value of a binary operation, and a proof of `op.eval x y = .ok v`. -/
def evalBin (op x y : Expr) : M (Expr × Expr) := do
  let lhs := mkApp3 (mkConst ``Bin.eval) op x y
  let byRefl (v : Expr) : M (Expr × Expr) := return (v, okRefl lhs v)
  let opName := op.getAppFn.constName?.getD .anonymous
  let twoWords : M (Expr × Expr × Expr) := do
    let some (w, a) := word? x | fail m!"`{op}` of a value that is not a word{indentExpr x}"
    let some (w', b) := word? y | fail m!"`{op}` of a value that is not a word{indentExpr y}"
    unless w == w' do fail m!"`{op}` of words of {w} and {w'} bits (stuck)"
    return (w, a, b)
  match opName with
  | ``Bin.arith =>
    let (w, a, b) ← twoWords
    let some (lem, f, fn) := arithOf (op.appArg!.constName?.getD .anonymous)
      | fail m!"the operation `{op}` is not handled"
    let r ← binApp f w a b
    let p ← app lem #[(`w, w), (`a, a), (`b, b)]
    match natLit? w, bvLit? a, bvLit? b with
    | some wv, some na, some nb => folded w wv r (fn wv na nb) lhs p
    | _, _, _ =>
      -- `(x ∧ y) ⊕ (¬x ∧ z)`: its parts have no bit in common, and it is written as their sum,
      -- the form in which a compiler merges it into the additions around it (`Align.chain` then
      -- opens it as a sum; against a compiler's exclusive or, `Align.bitwise` reads it back)
      if f == ``HXor.hXor && a.isAppOfArity ``HAnd.hAnd 6 && b.isAppOfArity ``HAnd.hAnd 6 then
        let (x, y) := (a.appFn!.appArg!, a.appArg!)
        let (x', z) := (b.appFn!.appArg!, b.appArg!)
        if x'.isAppOfArity ``Complement.complement 3 && x'.appArg! == x then
          let r' ← binApp ``HAdd.hAdd w a b
          let h ← app ``xor_and_not_eq_add #[(`w, w), (`x, x), (`y, y), (`z, z)]
          return (mkWord w r', ← app ``ok_word_congr
            #[(`w, w), (`r, lhs), (`x, r), (`y, r'), (`p, p), (`h, h)])
      return (mkWord w r, p)
  | ``Bin.div =>
    let (w, a, b) ← twoWords
    let (lem, f) ← match op.appArg!.constName? with
      | some ``Div.udiv => pure (``Bin.eval_udiv, ``HDiv.hDiv)
      | some ``Div.urem => pure (``Bin.eval_urem, ``HMod.hMod)
      | _ => fail m!"signed division `{op}` is not handled"
    let zero := bvZero w
    let h ← side (← mkAppM ``Ne #[b, zero]) "a divisor other than 0"
    let r ← mkAppM f #[a, b]
    let p ← app lem #[(`w, w), (`a, a), (`b, b), (`h, h)]
    match natLit? w, bvLit? a, bvLit? b with
    | some wv, some na, some nb => folded w wv r (if f == ``HDiv.hDiv then na / nb else na % nb) lhs p
    | _, _, _ => return (mkWord w r, p)
  | ``Bin.shift =>
    let some (w, a) := word? x | fail m!"`{op}` of a value that is not a word{indentExpr x}"
    let some (w', k) := word? y | fail m!"`{op}` by a value that is not a word{indentExpr y}"
    let (n, h) := toNatOf w' k
    let sh := op.appArg!.constName?.getD .anonymous
    let (lem, r) ← match sh with
      | ``Shift.shl => pure (``Bin.eval_shl, ← mkAppM ``HShiftLeft.hShiftLeft #[a, n])
      | ``Shift.lshr => pure (``Bin.eval_lshr, ← mkAppM ``HShiftRight.hShiftRight #[a, n])
      | ``Shift.ashr => pure (``Bin.eval_ashr, mkApp3 (mkConst ``BitVec.sshiftRight) w a n)
      | ``Shift.rotl => pure (``Bin.eval_rotl, mkApp3 (mkConst ``BitVec.rotateLeft) w a n)
      | ``Shift.rotr => pure (``Bin.eval_rotr, mkApp3 (mkConst ``BitVec.rotateRight) w a n)
      | _ => fail m!"the operation `{op}` is not handled"
    let p ← app lem #[(`w, w), (`a, a), (`w', w'), (`k, k), (`n, n), (`h, h)]
    match natLit? w, bvLit? a, natLit? n with
    | some wv, some na, some nn =>
      if sh == ``Shift.shl then return ← folded w wv r (na <<< nn) lhs p
      if sh == ``Shift.lshr then return ← folded w wv r (na >>> nn) lhs p
      if sh == ``Shift.ashr then return ← folded w wv r ((bvOf wv na).sshiftRight nn).toNat lhs p
      if sh == ``Shift.rotl then return ← folded w wv r ((bvOf wv na).rotateLeft nn).toNat lhs p
      if sh == ``Shift.rotr then return ← folded w wv r ((bvOf wv na).rotateRight nn).toNat lhs p
      return (mkWord w r, p)
    | _, _, _ => return (mkWord w r, p)
  | ``Bin.cmp =>
    let (w, a, b) ← twoWords
    let cmp := op.appArg!
    let cn := cmp.constName?.getD .anonymous
    let c ← match cn with
      | ``Cmp.eq => mkAppM ``BEq.beq #[a, b]
      | ``Cmp.ne => mkAppM ``bne #[a, b]
      | ``Cmp.ult => pure (mkApp3 (mkConst ``BitVec.ult) w a b)
      | ``Cmp.ule => pure (mkApp3 (mkConst ``BitVec.ule) w a b)
      | ``Cmp.slt => pure (mkApp3 (mkConst ``BitVec.slt) w a b)
      | ``Cmp.sle => pure (mkApp3 (mkConst ``BitVec.sle) w a b)
      | _ => fail m!"the operation `{op}` is not handled"
    let c := match bvLit? a, bvLit? b with
      | some na, some nb =>
        match cn with
        | ``Cmp.eq => boolLit (na == nb)
        | ``Cmp.ne => boolLit (na != nb)
        | ``Cmp.ult => boolLit (na < nb)
        | ``Cmp.ule => boolLit (na ≤ nb)
        | _ => match natLit? w with
          | some wv =>
            if cn == ``Cmp.slt then boolLit ((bvOf wv na).slt (bvOf wv nb))
            else if cn == ``Cmp.sle then boolLit ((bvOf wv na).sle (bvOf wv nb)) else c
          | none => c
      | _, _ => c
    let boolTy := mkConst ``Bool
    let h := eqRefl boolTy (mkApp4 (mkConst ``Cmp.eval) w a b cmp) c
    return (mkBool c, ← app ``Bin.eval_cmp' #[(`w, w), (`a, a), (`b, b), (`op, cmp), (`c, c), (`h, h)])
  | ``Bin.ovf =>
    let (w, a, b) ← twoWords
    let p ← app ``Bin.eval_ovf #[(`w, w), (`a, a), (`b, b), (`op, op.appArg!)]
    if let (some wv, some na, some nb, some o) :=
        (natLit? w, bvLit? a, bvLit? b, ovfOf? (op.appArg!.constName?.getD .anonymous)) then
      let v := mkBool (boolLit (o.eval (bvOf wv na) (bvOf wv nb)))
      return (v, castOk lhs v p)
    return (mkBool (mkApp4 (mkConst ``Ovf.eval) w a b op.appArg!), p)
  | ``Bin.concat =>
    let some (w, a) := word? x | fail m!"`concat` of a value that is not a word{indentExpr x}"
    let some (w', c) := word? y | fail m!"`concat` of a value that is not a word{indentExpr y}"
    let W ← normNat (mkNatAdd w w')
    let r ← mkAppM ``HAppend.hAppend #[a, c]
    let p ← app ``Bin.eval_concat #[(`w, w), (`a, a), (`w', w'), (`c, c)]
    match natLit? W, natLit? w', bvLit? a, bvLit? c with
    | some Wv, some wv', some na, some nc => folded W Wv r ((na <<< wv') ||| nc) lhs p
    | _, _, _, _ => return (mkWord W r, p)
  | ``Bin.cons =>
    if let some vs := tupleLit? y then
      return (mkTuple (#[x] ++ vs), ← app ``Bin.eval_cons_tuple #[(`x, x), (`vs, y.appArg!)])
    if let some vs := arrayLit? y then
      return (mkArray (#[x] ++ vs), ← app ``Bin.eval_cons_array #[(`x, x), (`vs, y.appArg!)])
    fail m!"`cons` onto a value that is not a literal tuple or array{indentExpr y}"
  | ``Bin.get =>
    let some (wi, i) := word? y | fail m!"`get` at a value that is not a word{indentExpr y}"
    let (k, hk) := toNatOf wi i
    if let some vs := arrayLit? x then
      let some kv := natLit? k
        | fail m!"`get` of a literal array at an index that is not a literal{indentExpr i}"
      let some v := vs[kv]? | fail m!"the UIR traps: `get` at {kv} of an array of {vs.size}"
      let h := refl (mkApp (mkConst ``Option [Level.zero]) valTy)
        (mkApp2 (mkConst ``Option.some [Level.zero]) valTy v)
      return (v, ← app ``Bin.eval_get_lit #[(`w, wi), (`i, i), (`vs, x.appArg!), (`x, v), (`h, h)])
    let some (w, xs) := words? x | fail m!"`get` of a value that is not an array{indentExpr x}"
    let zero := bvZero w
    let getD (k : Expr) : Expr := mkApp4 (mkConst ``List.getD [Level.zero]) (bitVec w) xs k zero
    if let some (xs0, off, len) := window? xs then
      let hb ← boundOf xs
      let (c, hc) := natAdd off (mkApp2 (mkConst ``BitVec.toNat) wi i)
      let (c, hc) := match natLit? k with
        | some _ => natAdd off k
        | none => (c, hc)
      let h ← side (mkNatLt (mkApp2 (mkConst ``BitVec.toNat) wi i) len) "an index inside its array"
      return (mkWord w (mkApp4 (mkConst ``List.getD [Level.zero]) (bitVec w) xs0 c zero),
        ← app ``Bin.eval_get_window #[(`w, wi), (`w', w), (`i, i), (`xs, xs0), (`off, off),
          (`len, len), (`k, c), (`hb, hb), (`hk, hc), (`h, h)])
    if let some kv := natLit? k then
      if let some es ← tableElems? xs then
        let some e := es[kv]? | fail m!"the UIR traps: `get` at {kv} of a table of {es.size}"
        let h := refl (mkApp (mkConst ``Option [Level.zero]) (bitVec w))
          (mkApp2 (mkConst ``Option.some [Level.zero]) (bitVec w) e)
        return (mkWord w e,
          ← app ``Bin.eval_get_words_lit #[(`w, wi), (`w', w), (`i, i), (`xs, xs), (`x, e), (`h, h)])
    let h ← side (mkNatLt k (mkLength (bitVec w) xs)) "an index inside its array"
    return (mkWord w (getD k),
      ← app ``Bin.eval_get_words' #[(`w, wi), (`w', w), (`i, i), (`xs, xs), (`k, k), (`hk, hk), (`h, h)])
  | ``Bin.append =>
    if let (some vs, some vs') := (arrayLit? x, arrayLit? y) then
      return ← byRefl (mkArray (vs ++ vs'))
    -- arrays of words of one width, one of them not literal: their lists joined
    let wordsOf (v : Expr) : Option (Expr × Expr) := match words? v with
      | some r => some r
      | none => do
        let vs ← arrayLit? v
        let ws ← vs.mapM word?
        let (w, _) ← ws[0]?
        guard (ws.all (·.1 == w))
        return (w, ws.foldr (fun (_, b) l => mkApp3 (mkConst ``List.cons [Level.zero]) (bitVec w) b l)
          (mkApp (mkConst ``List.nil [Level.zero]) (bitVec w)))
    let some (w, xs) := wordsOf x | fail m!"`append` of a value that is not an array of words{indentExpr x}"
    let some (w', ys) := wordsOf y | fail m!"`append` of a value that is not an array of words{indentExpr y}"
    unless w == w' do fail m!"`append` of arrays of words of {w} and {w'} bits"
    let zs ← mkAppM ``HAppend.hAppend #[xs, ys]
    return (mkWords w zs, ← app ``Bin.eval_append_words #[(`w, w), (`xs, xs), (`ys, ys)])
  | ``Bin.replicate =>
    let some (_, n) := word? x | fail m!"`replicate` of a count that is not a word{indentExpr x}"
    let some nv := bvLit? n | fail m!"`replicate` of a count that is not a literal{indentExpr n}"
    byRefl (mkArray (Array.replicate nv y))
  | ``Bin.refIndex =>
    let some r := ref? x | fail m!"`refIndex` of a value that is not a literal reference{indentExpr x}"
    let some (wi, i) := word? y | fail m!"`refIndex` at a value that is not a word{indentExpr y}"
    let (k, hk) := toNatOf wi i
    let listNat := mkApp (mkConst ``List [Level.zero]) natTy
    match r.window with
    | some (o, l) =>
      let h ← side (mkNatLt (mkApp2 (mkConst ``BitVec.toNat) wi i) l) "an index inside its slice"
      let (c, hc) := natAdd o (mkApp2 (mkConst ``BitVec.toNat) wi i)
      let (c, hc) := match natLit? k with
        | some _ => natAdd o k
        | none => (c, hc)
      let path' := mkNatList (r.path.push c)
      let hp := eqRefl listNat (← mkAppM ``HAppend.hAppend #[mkNatList r.path, mkNatList #[c]]) path'
      return (mkRef { r with path := r.path.push c, window := none },
        ← app ``Bin.eval_refIndex_window #[(`w1, wi), (`obj, r.obj), (`path, mkNatList r.path),
          (`path', path'), (`o, o), (`l, l), (`wr, r.writable), (`i, i), (`k, c), (`h, h), (`hk, hc),
          (`hp, hp)])
    | none =>
      let path' := mkNatList (r.path.push k)
      let hp := eqRefl listNat (← mkAppM ``HAppend.hAppend #[mkNatList r.path, mkNatList #[k]]) path'
      return (mkRef { r with path := r.path.push k },
        ← app ``Bin.eval_refIndex_whole #[(`w1, wi), (`obj, r.obj), (`path, mkNatList r.path),
          (`path', path'), (`wr, r.writable), (`i, i), (`k, k), (`hk, hk), (`hp, hp)])
  | ``Bin.mulWide =>
    let (w, a, b) ← twoWords
    unless boolLit? op.appArg! == some false do fail m!"the signed `mulWide` is not handled"
    let p ← mkAppM ``HMul.hMul #[mkApp2 (mkConst ``BitVec.toNat) w a, mkApp2 (mkConst ``BitVec.toNat) w b]
    let hi ← mkAppM ``HShiftRight.hShiftRight #[p, w]
    let pf ← app ``Bin.eval_mulWide #[(`w, w), (`a, a), (`b, b)]
    if let (some wv, some na, some nb) := (natLit? w, bvLit? a, bvLit? b) then
      let v := mkTuple #[mkWord w (mkBvLit wv ((na * nb) % 2 ^ wv)),
        mkWord w (mkBvLit wv (((na * nb) >>> wv) % 2 ^ wv))]
      return (v, castOk lhs v pf)
    return (mkTuple #[mkWord w (mkApp2 (mkConst ``BitVec.ofNat) w p), mkWord w (mkApp2 (mkConst ``BitVec.ofNat) w hi)], pf)
  | _ => fail m!"the operation `{op}` is not handled"

/-- The value of a ternary operation, and a proof of `op.eval x y z = .ok v`. -/
def evalTern (op x y z : Expr) : M (Expr × Expr) := do
  let lhs := mkApp4 (mkConst ``Tern.eval) op x y z
  let byRefl (v : Expr) : M (Expr × Expr) := return (v, okRefl lhs v)
  let opName := op.getAppFn.constName?.getD .anonymous
  match opName with
  | ``Tern.select =>
    let some (wc, c) := word? x | fail m!"`select` on a value that is not a word{indentExpr x}"
    -- a literal condition: the value selected
    if let some n := litNum? c then
      let v := if n != 0 then y else z
      let p ← app ``Tern.eval_select #[(`w, wc), (`a, c), (`t, y), (`e, z)]
      return (v, castOk lhs v p)
    match word? y, word? z with
    | some (w, a), some (w', b) =>
      unless w == w' do fail m!"`select` between words of {w} and {w'} bits is not handled"
      let cond ← mkEq (← mkAppM ``bne #[mkApp2 (mkConst ``BitVec.toNat) wc c, mkNatLit 0]) (boolLit true)
      let r ← mkAppM ``ite #[cond, a, b]
      return (mkWord w r, ← app ``Tern.eval_select_word #[(`w, w), (`wc, wc), (`c, c), (`x, a), (`y, b)])
    | _, _ => fail m!"`select` between values that are not words is not handled"
  | ``Tern.set =>
    if let (some (w, xs), some (wi, i), some (w', v)) := (words? x, word? y, word? z) then
      if (window? xs).isNone then
        unless w == w' do fail m!"`set` of a word of {w'} bits in an array of words of {w} bits"
        let (k, hk) := toNatOf wi i
        let h ← side (mkNatLt k (mkLength (bitVec w) xs)) "an index inside its array"
        let xs' := mkApp4 (mkConst ``List.set [Level.zero]) (bitVec w) xs k v
        return (mkWords w xs', ← app ``Tern.eval_set_words' #[(`w, wi), (`w', w), (`i, i), (`xs, xs),
          (`k, k), (`x, v), (`hk, hk), (`h, h)])
    let some vs := arrayLit? x | fail m!"`set` of a value that is not a literal array{indentExpr x}"
    let some (wi, i) := word? y | fail m!"`set` at a value that is not a word{indentExpr y}"
    let some kv := bvLit? i | fail m!"`set` at an index that is not a literal{indentExpr i}"
    unless kv < vs.size do fail m!"the UIR traps: `set` at {kv} of an array of {vs.size}"
    let vs' := mkValList (vs.set! kv z)
    let listVal := mkApp (mkConst ``List [Level.zero]) valTy
    let lt := mkNatLt (mkApp2 (mkConst ``BitVec.toNat) wi i) (mkLength valTy x.appArg!)
    let h := eqRefl (mkConst ``Bool) (← mkDecide lt) (boolLit true)
    let hs := eqRefl listVal
      (mkApp4 (mkConst ``List.set [Level.zero]) valTy x.appArg! (mkApp2 (mkConst ``BitVec.toNat) wi i) z) vs'
    return (mkApp (mkConst ``Val.array) vs',
      ← app ``Tern.eval_set_lit #[(`w, wi), (`i, i), (`vs, x.appArg!), (`vs', vs'), (`x, z), (`h, h), (`hs, hs)])
  | ``Tern.slice =>
    let some (w1, off) := word? y | fail m!"`slice` from a value that is not a word{indentExpr y}"
    let some (w2, len) := word? z | fail m!"`slice` of a length that is not a word{indentExpr z}"
    let (o, ho) := toNatOf w1 off
    let (l, hl) := toNatOf w2 len
    if let some vs := arrayLit? x then
      let (some ov, some lv) := (natLit? o, natLit? l)
        | fail m!"`slice` of a literal array at a range that is not literal"
      unless ov + lv ≤ vs.size do fail m!"the UIR traps: `slice` {ov}+{lv} of an array of {vs.size}"
      return ← byRefl (mkArray (vs.extract ov (ov + lv)))
    let some (w, xs) := words? x | fail m!"`slice` of a value that is not an array{indentExpr x}"
    if let some (xs0, a, n) := window? xs then
      let hb ← boundOf xs
      let offN := mkApp2 (mkConst ``BitVec.toNat) w1 off
      let h ← side (mkNatLe (mkNatAdd offN l) n) "a range inside its array"
      let (c, hc) := match natLit? o with
        | some _ => natAdd a o
        | none => natAdd a offN
      let v := mkWindow w xs0 c l
      let lenE := mkLength (bitVec w) xs0
      setBound v (← app ``window_bound #[(`a, a), (`n, n), (`b, offN), (`m, l), (`c, c), (`L, lenE),
        (`hb, hb), (`h, h), (`hc, hc)])
      return (mkWords w v, ← app ``Tern.eval_slice_window #[(`w, w), (`w1, w1), (`w2, w2), (`xs, xs0),
        (`off, off), (`len, len), (`a, a), (`n, n), (`c, c), (`l, l), (`hb, hb), (`hl, hl), (`h, h),
        (`hc, hc)])
    let h ← side (mkNatLe (mkNatAdd o l) (mkLength (bitVec w) xs)) "a range inside its array"
    let v := mkWindow w xs o l
    setBound v h
    return (mkWords w v, ← app ``Tern.eval_slice_words #[(`w, w), (`w1, w1), (`w2, w2), (`xs, xs),
      (`off, off), (`len, len), (`o, o), (`l, l), (`ho, ho), (`hl, hl), (`h, h)])
  | ``Tern.refSlice =>
    let some r := ref? x | fail m!"`refSlice` of a value that is not a literal reference{indentExpr x}"
    let some (w1, off) := word? y | fail m!"`refSlice` from a value that is not a word{indentExpr y}"
    let some (w2, len) := word? z | fail m!"`refSlice` of a length that is not a word{indentExpr z}"
    let (l', hl) := toNatOf w2 len
    let offN := mkApp2 (mkConst ``BitVec.toNat) w1 off
    match r.window with
    | some (o, l) =>
      let h ← side (mkNatLe (mkNatAdd offN l') l) "a range inside its slice"
      let (o', ho) := match bvLit? off with
        | some n => natAdd o (mkNatLit n)
        | none => natAdd o offN
      return (mkRef { r with window := some (o', l') },
        ← app ``Tern.eval_refSlice_window #[(`w1, w1), (`w2, w2), (`obj, r.obj), (`path, mkNatList r.path),
          (`o, o), (`l, l), (`wr, r.writable), (`off, off), (`len, len), (`o', o'), (`l', l'),
          (`hl, hl), (`h, h), (`ho, ho)])
    | none =>
      let (o', ho) := toNatOf w1 off
      return (mkRef { r with window := some (o', l') },
        ← app ``Tern.eval_refSlice_whole #[(`w1, w1), (`w2, w2), (`obj, r.obj), (`path, mkNatList r.path),
          (`wr, r.writable), (`off, off), (`len, len), (`o', o'), (`l', l'), (`ho, ho), (`hl, hl)])
  | ``Tern.addCarry | ``Tern.subBorrow =>
    let some (w, a) := word? x | fail m!"`{op}` of a value that is not a word{indentExpr x}"
    let some (_, b) := word? y | fail m!"`{op}` of a value that is not a word{indentExpr y}"
    let some (_, c) := word? z | fail m!"`{op}` of a value that is not a word{indentExpr z}"
    let lem := if opName == ``Tern.addCarry then ``Tern.eval_addCarry else ``Tern.eval_subBorrow
    let p ← app lem #[(`w, w), (`a, a), (`b, b), (`c, c)]
    if let (some wv, some na, some nb, some nc) := (natLit? w, bvLit? a, bvLit? b, litNum? c) then
      let (lo, flag) := if opName == ``Tern.addCarry then
          ((na + nb + nc) % 2 ^ wv, decide (2 ^ wv ≤ na + nb + nc))
        else ((na + 2 ^ wv * (nb + nc + 1) - nb - nc) % 2 ^ wv, decide (na < nb + nc))
      let v := mkTuple #[mkWord w (mkBvLit wv lo), mkBool (boolLit flag)]
      return (v, castOk lhs v p)
    -- the value is read off the lemma's statement
    let some (_, _, rhs) := (← inferType p).eq? | fail m!"`{op}`"
    return (← canonVal rhs.appArg!, p)
  | _ => fail m!"the operation `{op}` is not handled"

/-! ### Expressions -/

/-- Check a step, under `uir_eval.check`. -/
def checkStep (what : String) (lhs v p : Expr) : M Unit := do
  if uir_eval.check.get (← getOptions) then
    let ty ← mkEq lhs (mkOk v)
    let pty ← inferType p
    unless ← withDefault (isDefEq pty ty) do
      throwError "uir_eval (check): {what}: the proof's type{indentExpr pty}\nis not{indentExpr ty}"

/-- A UIR syntax term (an expression, an operation, a block) with its head a constructor. -/
def headCtor (e : Expr) : MetaM Expr := do
  let e ← withDefault (whnf e)
  return e

/-- A proof of `v.refFree = true`, `v` a literal's value in normal form (`Expr.eval_lit`'s side
condition): `Val.refFree_words` for an array of words, else `Eq.refl true`, the kernel evaluating
`Val.refFree` (decided here first). A literal that holds a reference is stuck. -/
def refFreeProof (v : Expr) : M Expr := do
  if v.isAppOfArity ``Val.words 2 then
    return mkApp2 (mkConst ``Val.refFree_words) v.appFn!.appArg! v.appArg!
  unless v.isAppOfArity ``Val.word 2 || v.isAppOfArity ``Val.bool 1 do
    let stuck := m!"a literal that holds a reference (stuck: a program derives its references)"
    match boolLit? (← withDefault (whnf (mkApp (mkConst ``Val.refFree) v))) with
    | some true => pure ()
    | some false => fail m!"{stuck}{indentExpr v}"
    | none => fail m!"a literal not known to hold no reference (`Val.refFree`){indentExpr v}"
  return refl (mkConst ``Bool) (boolLit true)

/-- The value of the expression `e` in the environment `env` (`envE`, its term), and a proof of
`e.eval envE = .ok v`. -/
partial def evalExpr (envE : Expr) (env : List Expr) (e : Expr) : M (Expr × Expr) := do
  let e ← headCtor e
  let lhs := mkApp2 (mkConst ``Uir.Expr.eval) envE e
  let r ← match_expr e with
  | Uir.Expr.var i =>
    let i ← normNat i
    let some iv := natLit? i | fail m!"a variable whose index is not a literal{indentExpr i}"
    let some v := env[iv]? | fail m!"variable {iv} is out of scope (stuck)"
    let h := refl (mkApp (mkConst ``Option [Level.zero]) valTy)
      (mkApp2 (mkConst ``Option.some [Level.zero]) valTy v)
    pure (v, ← app ``Uir.Expr.eval_var #[(`env, envE), (`i, i), (`v, v), (`h, h)])
  | Uir.Expr.lit v =>
    let v' ← canonVal v
    let hv ← refFreeProof v'
    pure (v', ← app ``Uir.Expr.eval_lit
      #[(`env, envE), (`v, v), (`v', v'), (`h, eqRefl valTy v v'), (`hv, hv)])
  | Uir.Expr.nil t => pure (mkArray #[], ← app ``Uir.Expr.eval_nil #[(`env, envE), (`t, t)])
  | Uir.Expr.un op a =>
    let op ← headCtor op
    let (x, pa) ← evalExpr envE env a
    let (v, h) ← evalUn op x
    pure (v, ← app ``Uir.Expr.eval_un #[(`env, envE), (`op, op), (`a, a), (`x, x), (`v, v), (`ha, pa), (`h, h)])
  | Uir.Expr.bin op a b =>
    let op ← headCtor op
    let op ← if op.getAppNumArgs == 1 then pure (mkApp op.appFn! (← headCtor op.appArg!)) else pure op
    let (x, pa) ← evalExpr envE env a
    let (y, pb) ← evalExpr envE env b
    let (v, h) ← evalBin op x y
    pure (v, ← app ``Uir.Expr.eval_bin #[(`env, envE), (`op, op), (`a, a), (`b, b), (`x, x), (`y, y),
      (`v, v), (`ha, pa), (`hb, pb), (`h, h)])
  | Uir.Expr.tern op a b c =>
    let op ← headCtor op
    let (x, pa) ← evalExpr envE env a
    let (y, pb) ← evalExpr envE env b
    let (z, pc) ← evalExpr envE env c
    let (v, h) ← evalTern op x y z
    pure (v, ← app ``Uir.Expr.eval_tern #[(`env, envE), (`op, op), (`a, a), (`b, b), (`c, c), (`x, x),
      (`y, y), (`z, z), (`v, v), (`ha, pa), (`hb, pb), (`hc, pc), (`h, h)])
  | Uir.Expr.ite c t f =>
    let (cv, pc) ← evalExpr envE env c
    let some (wc, cx) := word? cv | fail m!"a condition that is not a word{indentExpr cv}"
    let resBool := mkApp (mkConst ``Res) (mkConst ``Bool)
    let condLhs := mkApp (mkConst ``Val.cond) cv
    let okBool (b : Expr) := mkApp2 (mkConst ``Res.ok) (mkConst ``Bool) b
    -- the condition's truth: a literal, or a term
    let (b, hb) ← do
      if cx.isAppOfArity ``BitVec.ofBool 1 then
        pure (cx.appArg!, mkApp (mkConst ``Val.cond_ofBool) cx.appArg!)
      else match bvLit? cx with
        | some n =>
          let b := boolLit (n != 0)
          pure (b, mkApp2 (mkConst ``id [Level.zero])
            (mkApp3 (mkConst ``Eq [Level.one]) resBool condLhs (okBool b)) (refl resBool (okBool b)))
        | none =>
          let b ← mkAppM ``bne #[mkApp2 (mkConst ``BitVec.toNat) wc cx, mkNatLit 0]
          pure (b, refl resBool (okBool b))
    match boolLit? b with
    | some true =>
      let (v, pt) ← evalExpr envE env t
      pure (v, ← app ``Uir.Expr.eval_ite_true #[(`env, envE), (`c, c), (`t, t), (`e, f), (`cv, cv), (`v, v),
        (`hc, pc), (`hb, hb), (`ht, pt)])
    | some false =>
      let (v, pf) ← evalExpr envE env f
      pure (v, ← app ``Uir.Expr.eval_ite_false #[(`env, envE), (`c, c), (`t, t), (`e, f), (`cv, cv), (`v, v),
        (`hc, pc), (`hb, hb), (`he, pf)])
    | none =>
      let (v, pt) ← evalExpr envE env t
      let (v', pf) ← evalExpr envE env f
      let p ← app ``Uir.Expr.eval_ite_both #[(`env, envE), (`c, c), (`t, t), (`e, f), (`cv, cv), (`v, v),
        (`v', v'), (`b, b), (`hc, pc), (`hb, hb), (`ht, pt), (`he, pf)]
      let cond ← mkEq b (boolLit true)
      match word? v, word? v' with
      | some (w, a), some (w', a') =>
        if w == w' then
          let r ← mkAppM ``ite #[cond, a, a']
          let h ← app ``ite_word #[(`w, w), (`b, b), (`x, a), (`y, a')]
          let q ← mkEqTrans p (← mkCongrArg (mkApp (mkConst ``Res.ok) valTy) h)
          pure (mkWord w r, q)
        else pure (← mkAppM ``ite #[cond, v, v'], p)
      | _, _ => pure (← mkAppM ``ite #[cond, v, v'], p)
  | Uir.Expr.bind v body =>
    let (x, pv) ← evalExpr envE env v
    let envE' := mkApp3 (mkConst ``List.cons [Level.zero]) valTy x envE
    let (y, pb) ← evalExpr envE' (x :: env) body
    pure (y, ← app ``Uir.Expr.eval_bind #[(`env, envE), (`v, v), (`body, body), (`x, x), (`y, y),
      (`hv, pv), (`hb, pb)])
  | Uir.Expr.trap t => fail m!"the UIR traps here (`Expr.trap {t}`)"
  | Uir.Expr.rep n init body =>
    let (nv, pn) ← evalExpr envE env n
    let some (wn, nx) := word? nv | fail m!"a loop's count that is not a word{indentExpr nv}"
    let some k := bvLit? nx
      | fail m!"`rep` with a count that is not a literal is not handled (write the loop as blocks){indentExpr nx}"
    let resNat := mkApp (mkConst ``Res) natTy
    let hk := mkApp2 (mkConst ``id [Level.zero])
      (mkApp3 (mkConst ``Eq [Level.one]) resNat (mkApp (mkConst ``Val.count) nv)
        (mkApp2 (mkConst ``Res.ok) natTy (mkNatLit k)))
      (refl resNat (mkApp2 (mkConst ``Res.ok) natTy (mkNatLit k)))
    let _ := wn
    let (a, pi) ← evalExpr envE env init
    -- `fun i acc => body.eval (.idx i :: acc :: env)`
    let f := mkLambda `i .default natTy <| mkLambda `acc .default valTy <|
      mkApp2 (mkConst ``Uir.Expr.eval)
        (mkApp3 (mkConst ``List.cons [Level.zero]) valTy (mkApp (mkConst ``Val.idx) (mkBVar 1))
          (mkApp3 (mkConst ``List.cons [Level.zero]) valTy (mkBVar 0) envE)) body
    let mut acc := a
    let mut pit := mkApp2 (mkConst ``iterate_zero) valTy f |>.app a
    for j in [0:k] do
      let iv := mkIdx j
      let envE' := mkApp3 (mkConst ``List.cons [Level.zero]) valTy iv
        (mkApp3 (mkConst ``List.cons [Level.zero]) valTy acc envE)
      let (c, ps) ← evalExpr envE' (iv :: acc :: env) body
      pit ← app ``iterate_step #[(`α, valTy), (`f, f), (`k, mkNatLit j), (`a, a), (`b, acc), (`c, c),
        (`h, pit), (`hs, ps)]
      acc := c
    pure (acc, ← app ``Uir.Expr.eval_rep #[(`env, envE), (`n, n), (`init, init), (`body, body), (`nv, nv),
      (`a, a), (`r, acc), (`k, mkNatLit k), (`hn, pn), (`hk, hk), (`hi, pi), (`hit, pit)])
  | Uir.Expr.tab n body =>
    let (nv, pn) ← evalExpr envE env n
    let some (_, nx) := word? nv | fail m!"an array's count that is not a word{indentExpr nv}"
    let some k := bvLit? nx
      | fail m!"`tab` with a count that is not a literal is not handled{indentExpr nx}"
    let resNat := mkApp (mkConst ``Res) natTy
    let hk := mkApp2 (mkConst ``id [Level.zero])
      (mkApp3 (mkConst ``Eq [Level.one]) resNat (mkApp (mkConst ``Val.count) nv)
        (mkApp2 (mkConst ``Res.ok) natTy (mkNatLit k)))
      (refl resNat (mkApp2 (mkConst ``Res.ok) natTy (mkNatLit k)))
    let f := mkLambda `i .default natTy <|
      mkApp2 (mkConst ``Uir.Expr.eval)
        (mkApp3 (mkConst ``List.cons [Level.zero]) valTy (mkApp (mkConst ``Val.idx) (mkBVar 0)) envE) body
    let listVal := mkApp (mkConst ``List [Level.zero]) valTy
    let mut xs : Array Expr := #[]
    let mut pt := mkApp2 (mkConst ``tabulate_zero) valTy f
    for j in [0:k] do
      let iv := mkIdx j
      let envE' := mkApp3 (mkConst ``List.cons [Level.zero]) valTy iv envE
      let (x, px) ← evalExpr envE' (iv :: env) body
      let ys := xs.push x
      let hy := eqRefl listVal (← mkAppM ``HAppend.hAppend #[mkValList xs, mkValList #[x]]) (mkValList ys)
      pt ← app ``tabulate_step #[(`α, valTy), (`f, f), (`k, mkNatLit j), (`xs, mkValList xs),
        (`ys, mkValList ys), (`x, x), (`h, pt), (`hx, px), (`hy, hy)]
      xs := ys
    pure (mkArray xs, ← app ``Uir.Expr.eval_tab #[(`env, envE), (`n, n), (`body, body), (`nv, nv),
      (`k, mkNatLit k), (`xs, mkValList xs), (`hn, pn), (`hk, hk), (`ht, pt)])
  | _ => fail m!"not an expression's constructor{indentExpr e}"
  checkStep "an expression" lhs r.1 r.2
  return r

/-! ### Memory -/

/-- A memory: a literal list of objects (each `some v` or `none`, as terms) with its tail, if it
has one; or a term that is not a list (`whole`: a memory given by a definition, kept folded in the
transfer where the block does not touch it, unfolded by `literalMem` where it does). -/
structure MemParts where
  objs : Array Expr
  tail : Option Expr
  whole : Option Expr := none

def optVal : Expr := mkApp (mkConst ``Option [Level.zero]) valTy

def mkObjs (m : MemParts) : Expr :=
  m.objs.foldr (fun v l => mkApp3 (mkConst ``List.cons [Level.zero]) optVal v l)
    (m.tail.getD (mkApp (mkConst ``List.nil [Level.zero]) optVal))

def mkMem (m : MemParts) : Expr := m.whole.getD (mkApp (mkConst ``Mem.mk) (mkObjs m))

def mkSome (v : Expr) : Expr := mkApp2 (mkConst ``Option.some [Level.zero]) valTy v

/-- A memory term as a literal list of objects, their values in normal form. -/
partial def memParts (m : Expr) : MetaM MemParts := do
  let m ← whnfR m
  match_expr m with
  | Mem.ofList l =>
    let some vs ← listElems? l | throwError "uir_eval: the memory is not a literal list of objects{indentExpr m}"
    return { objs := ← vs.mapM fun v => return mkSome (← canonVal v), tail := none }
  | Mem.mk l =>
    let rec go (l : Expr) (acc : Array Expr) : MetaM MemParts := do
      let l ← whnfR l
      match_expr l with
      | List.nil _ => return { objs := acc, tail := none }
      | List.cons _ a t =>
        let a ← whnfR a
        let a ← match_expr a with
          | Option.some _ v => pure (mkSome (← canonVal v))
          | _ => pure a
        go t (acc.push a)
      | _ => return { objs := acc, tail := some l }
    go l #[]
  | _ => return { objs := #[], tail := none, whole := some m }

/-- `e` unfolded at its head until its head is one of `stops` (or nothing unfolds): a layout's
field at a literal label, read as `uir_refine` reads it. -/
partial def headUntil (stops : List Name) (e : Expr) : MetaM Expr := withDefault do
  let e ← whnfCore e
  if let .const n _ := e.getAppFn then
    if stops.contains n then return e
  match ← unfoldDefinition? e with
  | some e' => headUntil stops e'
  | none => return e

/-- A memory that is not a literal list of objects (`whole`: a definition of the user's, `memory h
bs`, or a layout's field) as one, its definitions unfolded at their head: where an operation reads,
writes, allocates or frees (`evalRead`, `evalWrite`, `alloc`, `free`). A memory the block does not
touch stays as it was given, folded, in the transfer. -/
def literalMem (m : MemParts) : MetaM MemParts := do
  let some w := m.whole | return m
  let m' ← memParts (← headUntil [``Mem.ofList, ``Mem.mk] w)
  return if m'.whole.isNone then m' else m

/-- The value at a literal path inside a literal value. -/
def getPath? (v : Expr) (path : Array Expr) : Option Expr := Id.run do
  let mut v := v
  for i in path do
    let some k := natLit? i | return none
    let some vs := (arrayLit? v <|> tupleLit? v) | return none
    let some x := vs[k]? | return none
    v := x
  return some v

/-- A literal value with the value at a literal path replaced. -/
partial def setPath? (v : Expr) (path : List Expr) (new : Expr) : Option Expr :=
  match path with
  | [] => some new
  | i :: rest => do
    let k ← natLit? i
    let (vs, tuple) ← (arrayLit? v).map (·, false) <|> (tupleLit? v).map (·, true)
    let x ← vs[k]?
    let x' ← setPath? x rest new
    let vs' := vs.set! k x'
    return if tuple then mkTuple vs' else mkArray vs'

/-- Object `o`'s value in a literal memory, and the proof of `objs[o]? = some (some root)`. -/
def objAt (m : MemParts) (o : Expr) : M (Nat × Expr × Expr) := do
  if let some w := m.whole then
    fail m!"a reference into a memory that is not a literal list of objects (`Mem.ofList [..]`){indentExpr w}"
  let some ov := natLit? o | fail m!"a reference to an object whose number is not a literal{indentExpr o}"
  let some cell := m.objs[ov]? | fail m!"a reference to object {ov}, which the layout's memory does not list"
  unless cell.isAppOfArity ``Option.some 2 do fail m!"a reference to object {ov}, which is freed (stuck)"
  let optOpt := mkApp (mkConst ``Option [Level.zero]) optVal
  let some' := mkApp2 (mkConst ``Option.some [Level.zero]) optVal cell
  let lhs ← mkAppM ``getElem? #[mkObjs m, o]
  return (ov, cell.appArg!, eqRefl optOpt lhs some')

/-- Whether `len` is the length of the list `xs` of `w`-bit words, as a term (`xs.length`, the
length a layout gives a slice of all of an array). -/
def allOf? (w xs len : Expr) : Bool :=
  len.isAppOfArity ``List.length 2 && len.appArg! == xs &&
    (len.getArg! 0 == bitVec w || (len.getArg! 0).isAppOfArity ``BitVec 1)

/-- The words of a value that is an array of `w`-bit words: `Val.words w ys`, or a literal array of
words of that width (their list). -/
def wordsOf? (w v : Expr) : Option Expr :=
  if let some (w', ys) := words? v then
    if w' == w then some ys else none
  else if let some vs := arrayLit? v then
    let xs := vs.filterMap fun x => match word? x with
      | some (w', a) => if w' == w then some a else none
      | none => none
    if xs.size == vs.size then
      some (xs.foldr (fun a l => mkApp3 (mkConst ``List.cons [Level.zero]) (bitVec w) a l)
        (mkApp (mkConst ``List.nil [Level.zero]) (bitVec w)))
    else none
  else none

/-- An array of words `Val.words w (List.replicate n x)` (a fill) of a literal count as the literal
array of its elements, definitionally equal: what a store to a literal place needs. Any other value
as it is. -/
def expandWords (v : Expr) : MetaM Expr := do
  let some (w, xs) := words? v | return v
  let xs ← whnfR xs
  unless xs.isAppOfArity ``List.replicate 3 do return v
  let n ← normNat (xs.getArg! 1)
  let some k := natLit? n | return v
  unless k ≤ 4096 do return v
  let x ← canonVal (mkWord w (xs.getArg! 2))
  return mkArray (Array.replicate k x)

/-- What a load through `r` reads, and the proof of `m.read r = .ok v`. -/
def evalRead (m : MemParts) (rv : Expr) : M (Expr × Expr) := do
  let some r := ref? rv | fail m!"a load through a value that is not a literal reference{indentExpr rv}"
  let m ← literalMem m
  let (_, root, ho) ← objAt m r.obj
  let objs := mkObjs m
  let lhs := mkApp2 (mkConst ``Mem.read) (mkMem m) rv.appArg!
  match r.window with
  | none =>
    if let some v := getPath? root r.path then
      let hp := okRefl (mkApp2 (mkConst ``Val.getPath) root (mkNatList r.path)) v
      return (v, ← app ``Mem.read_obj #[(`objs, objs), (`o, r.obj), (`path, mkNatList r.path),
        (`wr, r.writable), (`root, root), (`v, v), (`ho, ho), (`hp, hp)])
    if let (some (w, xs), #[k]) := (words? root, r.path) then
      if (window? xs).isNone then
        let h ← side (mkNatLt k (mkLength (bitVec w) xs)) "an element inside its array"
        let zero := bvZero w
        return (mkWord w (mkApp4 (mkConst ``List.getD [Level.zero]) (bitVec w) xs k zero),
          ← app ``Mem.read_words_elem #[(`objs, objs), (`o, r.obj), (`w, w), (`xs, xs), (`k, k),
            (`wr, r.writable), (`ho, ho), (`h, h)])
    fail m!"a load at the path {r.path} of an object that is not literal there{indentExpr root}"
  | some (off, len) =>
    if let (some (w, xs), #[]) := (words? root, r.path) then
      -- a slice of all of it (`window := some (0, xs.length)`, a slice argument): the array
      if natLit? off == some 0 && allOf? w xs len then
        return (mkWords w xs, ← app ``Mem.read_words_window_all #[(`objs, objs), (`o, r.obj),
          (`w, w), (`xs, xs), (`len, len), (`wr, r.writable), (`ho, ho),
          (`h, refl natTy len)])
      if (window? xs).isNone then
        let h ← side (mkNatLe (mkNatAdd off len) (mkLength (bitVec w) xs)) "a slice inside its array"
        let v := mkWindow w xs off len
        setBound v h
        return (mkWords w v, ← app ``Mem.read_words_window #[(`objs, objs), (`o, r.obj), (`w, w),
          (`xs, xs), (`off, off), (`len, len), (`wr, r.writable), (`ho, ho), (`h, h)])
    if let some place := getPath? root r.path then
      if let (some vs, some ov, some lv) := (arrayLit? place, natLit? off, natLit? len) then
        unless ov + lv ≤ vs.size do fail m!"the UIR traps: a slice {ov}+{lv} of an array of {vs.size}"
        let v := mkArray (vs.extract ov (ov + lv))
        return (v, okRefl lhs v)
    fail m!"a load through a slice of an object that is neither an array of words nor literal{indentExpr root}"

/-- The memory after a store of `v` through `r`, and the proof of `m.write r v = .ok m'`. -/
def evalWrite (m : MemParts) (rv v : Expr) : M (MemParts × Expr) := do
  let some r := ref? rv | fail m!"a store through a value that is not a literal reference{indentExpr rv}"
  unless boolLit? r.writable == some true do
    fail m!"a store through a reference that is not writable (stuck){indentExpr rv}"
  let m ← literalMem m
  let (ov, root, ho) ← objAt m r.obj
  let listOpt := mkApp (mkConst ``List [Level.zero]) optVal
  -- an element of an array of words, at an index that need not be a literal
  if let (none, some (w, xs), #[k], some (w', x)) := (r.window, words? root, r.path, word? v) then
    if (window? xs).isNone && w == w' then
      let h ← side (mkNatLt k (mkLength (bitVec w) xs)) "an element inside its array"
      let root' := mkWords w (mkApp4 (mkConst ``List.set [Level.zero]) (bitVec w) xs k x)
      let m' := { m with objs := m.objs.set! ov (mkSome root') }
      let hs := eqRefl listOpt
        (mkApp4 (mkConst ``List.set [Level.zero]) optVal (mkObjs m) r.obj (mkSome root')) (mkObjs m')
      return (m', ← app ``Mem.write_words_elem #[(`objs, mkObjs m), (`objs', mkObjs m'), (`o, r.obj),
        (`w, w), (`xs, xs), (`k, k), (`x, x), (`ho, ho), (`h, h), (`hs, hs)])
  -- all of an array of words that is not literal (a copy, a fill of a run-time length): the
  -- object is the stored array, of the same length
  if let (some (w, xs), #[]) := (words? root, r.path) then
    if let some ys := wordsOf? w v then
      let whole := match r.window with
        | none => some none
        | some (off, len) => if natLit? off == some 0 && allOf? w xs len then some (some len) else none
      if let some win := whole then
        let h ← side (← mkEq (mkLength (bitVec w) ys) (mkLength (bitVec w) xs))
          "an array stored of the length of its place"
        let root' := mkWords w ys
        let m' := { m with objs := m.objs.set! ov (mkSome root') }
        let hs := eqRefl listOpt
          (mkApp4 (mkConst ``List.set [Level.zero]) optVal (mkObjs m) r.obj (mkSome root'))
          (mkObjs m')
        match win with
        | none =>
          return (m', ← app ``Mem.write_words_all #[(`objs, mkObjs m), (`objs', mkObjs m'),
            (`o, r.obj), (`w, w), (`xs, xs), (`ys, ys), (`ho, ho), (`h, h), (`hs, hs)])
        | some len =>
          return (m', ← app ``Mem.write_words_window_all #[(`objs, mkObjs m), (`objs', mkObjs m'),
            (`o, r.obj), (`w, w), (`xs, xs), (`ys, ys), (`len, len), (`ho, ho),
            (`hlen, refl natTy len), (`h, h), (`hs, hs)])
  -- a literal place: a fill of a literal count stored as the literal array of its elements
  let v ← expandWords v
  -- a slice of a literal array, at a literal range: the elements replaced
  if let some (off, len) := r.window then
    let some place := getPath? root r.path
      | fail m!"a store through a slice of an object that is not literal there{indentExpr root}"
    let (some vs, some ws, some ov', some lv) := (arrayLit? place, arrayLit? v, natLit? off, natLit? len)
      | fail m!"a store through a slice is handled only of a literal array at a literal range, of a literal array{indentExpr rv}"
    unless ov' + lv ≤ vs.size do fail m!"the UIR traps: a store to a slice {ov'}+{lv} of an array of {vs.size}"
    unless ws.size == lv && (vs.extract ov' (ov' + lv)).all shapeLiteral && ws.all shapeLiteral do
      fail m!"a store to a slice of a value of another shape (or one whose shape is not literal){indentExpr v}"
    let some root' := setPath? root r.path.toList
        (mkArray (vs.extract 0 ov' ++ ws ++ vs.extract (ov' + lv) vs.size))
      | fail m!"a store at the path {r.path}"
    let m' := { m with objs := m.objs.set! ov (mkSome root') }
    let winE := mkApp2 (mkConst ``Option.some [Level.zero]) natPair
      (mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) natTy natTy off len)
    let f := mkLambda `x .default valTy (mkApp3 (mkConst ``Mem.windowSet) v (mkBVar 0) winE)
    let hp := okRefl (mkApp3 (mkConst ``Val.modifyPath) f root (mkNatList r.path)) root'
    let hs := eqRefl listOpt
      (mkApp4 (mkConst ``List.set [Level.zero]) optVal (mkObjs m) r.obj (mkSome root')) (mkObjs m')
    return (m', ← app ``Mem.write_obj_window #[(`objs, mkObjs m), (`objs', mkObjs m'), (`o, r.obj),
      (`path, mkNatList r.path), (`win, winE), (`root, root), (`root', root'), (`v, v), (`ho, ho),
      (`hp, hp), (`hs, hs)])
  let some old := getPath? root r.path
    | fail m!"a store at the path {r.path} of an object that is not literal there{indentExpr root}"
  unless shapeLiteral old && shapeLiteral v do
    fail m!"a store of a value whose shape is not literal is not handled{indentExpr v}\nover{indentExpr old}"
  let some root' := setPath? root r.path.toList v | fail m!"a store at the path {r.path}"
  let m' := { m with objs := m.objs.set! ov (mkSome root') }
  let f := mkLambda `x .default valTy
    (mkApp3 (mkConst ``Mem.windowSet) v (mkBVar 0) (mkApp (mkConst ``Option.none [Level.zero]) natPair))
  let hp := okRefl (mkApp3 (mkConst ``Val.modifyPath) f root (mkNatList r.path)) root'
  let hs := eqRefl listOpt
    (mkApp4 (mkConst ``List.set [Level.zero]) optVal (mkObjs m) r.obj (mkSome root')) (mkObjs m')
  return (m', ← app ``Mem.write_obj #[(`objs, mkObjs m), (`objs', mkObjs m'), (`o, r.obj),
    (`path, mkNatList r.path), (`root, root), (`root', root'), (`v, v), (`ho, ho), (`hp, hp), (`hs, hs)])

/-! ### Blocks -/

/-- A block's types: the label type, the signature, the number of results. -/
structure Types where
  label : Expr
  signature : Expr
  results : Expr

def mkScope (vs : Array Expr) : MetaM Expr :=
  Eval.mkVectorLiteral valTy (mkNatLit vs.size) vs

/-- The values a literal vector of operands selects. -/
def selectOf (scope : Array Expr) (operands : Expr) : M (Array Expr) := do
  let some idxs ← Eval.vectorElements? operands | fail m!"operands that are not literal{indentExpr operands}"
  idxs.mapM fun i => do
    let some k ← Eval.indexValue? i | fail m!"an operand that is not literal{indentExpr i}"
    let some v := scope[k]? | fail m!"operand {k} is out of scope"
    return v

/-- The location an edge jumps to. -/
def edgeLoc (T : Types) (scope : Array Expr) (mE edge : Expr) : M Expr := do
  let edge ← withDefault (whnf edge)
  let_expr Edge.mk _ _ _ target arguments := edge | fail m!"not an edge{indentExpr edge}"
  let args ← selectOf scope arguments
  let target ← withDefault (whnf target)
  let argsE ← Eval.mkVectorLiteral valTy (mkNatLit args.size) args
  return mkAppN (mkConst ``Location.mk) #[valTy, mkConst ``Mem, T.label, T.signature, target, argsE, mE]

/-! ### Specifications

A function given by its specification (`Op.spec f`, `Uir/Lang.lean`) is run by running its term:
`f.run args m` reduced at its head (`specWhnf`: at default transparency, the specification's own
definitions and matches unfolded, the steps the evaluator takes itself not) to one of

| Head | Step |
|---|---|
| `Res.ok a` | its value |
| `Res.bind x k` | `x` run to `.ok a`, then `k a` (`Res.bind_ok_eq`) |
| `Mem.read m r`, `Mem.write m r v` | the memory's own (`evalRead`, `evalWrite`), `r` a literal reference |
| `blockExec body scope m` | the block (`evalBlock`): a specification given by a block (`Spec.ofBody`) |
| `if c then x else y` | `c` decided where it is closed, else proved, or its negation, from the context (`discharge`): a check of the specification's (a length, whether two places overlap) |

A trap or stuck reached is an error, as is any other head. The values are put in the normal form
(`canonVal`) where they are read and stored. -/

/-- The heads a specification's term is reduced to and not past (the table above). -/
def specStops : List Name :=
  [``Res.bind, ``Mem.read, ``Mem.write, ``Mem.alloc, ``Mem.free, ``blockExec, ``Op.exec,
    ``Uir.Expr.eval]

/-- `e` at its head, at default transparency, the heads of `specStops` not unfolded anywhere, and a
conditional (`ite`, `dite`) not unfolded at the head (inside a match's discriminants it is: a
pattern on a numeral is compiled to one). -/
partial def specWhnf (e : Expr) : MetaM Expr :=
  withDefault <| withCanUnfoldPred
    (fun cfg info => if specStops.contains info.name then pure false else canUnfoldDefault cfg info)
    (go e)
where
  go (e : Expr) : MetaM Expr := do
    let e ← whnfCore e
    if let .const n _ := e.getAppFn then
      if specStops.contains n || n == ``ite || n == ``dite then return e
    match ← unfoldDefinition? e with
    | some e' => go e'
    | none => return e

/-- A proof of `p` or of `¬p` (`true`, `false`), decided where its decision evaluates, else proved
from the context (`discharge`); `none` if neither. -/
def decideOrProve (p : Expr) : M (Option (Bool × Expr)) := do
  modify fun s => { s with sides := s.sides + 1 }
  let decided : Option Bool ← do
    if p.hasMVar then pure none
    else
      try
        let r ← withDefault (whnf (← mkDecide p))
        pure (if r.isConstOf ``Bool.true then some true
          else if r.isConstOf ``Bool.false then some false else none)
      catch _ => pure none
  match decided with
  | some true => return some (true, ← mkDecideProof p)
  | some false => return some (false, ← mkDecideProof (mkNot p))
  | none => pure ()
  if let some h ← (← read).discharge p then return some (true, h)
  if let some h ← (← read).discharge (mkNot p) then return some (false, h)
  return none

mutual

/-- A term `e : Res α` of a specification run (the module's table): its value `a` and a proof of
`e = .ok a`. -/
partial def evalRes (e : Expr) : M (Expr × Expr) := do
  let e' ← specWhnf e
  let ty ← whnfR (← inferType e')
  let_expr Res α := ty | fail m!"a specification's term that is not a result{indentExpr e'}"
  match_expr e' with
  | Res.ok _ a =>
    return (a, eqRefl ty e (mkApp2 (mkConst ``Res.ok) α a))
  | Res.bind α' β x k =>
    let (a, hx) ← evalRes x
    let (b, hk) ← evalRes (mkApp k a).headBeta
    let r := mkApp2 (mkConst ``Res.ok) β b
    return (b, ← app ``Res.bind_ok_eq #[(`α, α'), (`β, β), (`x, x), (`f, k), (`a, a), (`r, r),
      (`hx, hx), (`hf, hk)])
  | Mem.read mT r =>
    let mp ← memParts mT
    let rv ← canonVal (mkApp (mkConst ``Val.ref) r)
    evalRead mp rv
  | Mem.write mT r v =>
    let mp ← memParts mT
    let rv ← canonVal (mkApp (mkConst ``Val.ref) r)
    let (mp', h) ← evalWrite mp rv (← canonVal v)
    return (mkMem mp', h)
  | blockExec label sig results _ body scope mT =>
    let some vals ← Eval.vectorElements? scope
      | fail m!"a block run on values that are not a literal vector{indentExpr scope}"
    let vals ← vals.mapM fun v => (canonVal v : MetaM Expr)
    evalBlock { label, signature := sig, results } body vals (← memParts mT)
  | ite _ c inst x y =>
    match ← decideOrProve c with
    | some (true, hc) =>
      let (a, h) ← evalRes x
      return (a, ← app ``Res.ite_pos #[(`α, α), (`c, c), (`inst, inst), (`x, x), (`y, y),
        (`r, mkApp2 (mkConst ``Res.ok) α a), (`hc, hc), (`h, h)])
    | some (false, hc) =>
      let (a, h) ← evalRes y
      return (a, ← app ``Res.ite_neg #[(`α, α), (`c, c), (`inst, inst), (`x, x), (`y, y),
        (`r, mkApp2 (mkConst ``Res.ok) α a), (`hc, hc), (`h, h)])
    | none => fail m!"a specification's check is neither decided nor proved from the layout's facts, nor its negation{indentExpr c}"
  | Res.trap _ t => fail m!"the UIR traps in a specification: {t}"
  | Res.stuck _ => fail m!"a specification is stuck (its arguments are not of the kinds it takes, or a check of its fails){indentExpr e}"
  | _ => fail m!"a specification's term the evaluator does not run (a head other than `Res.ok`, `Res.bind`, `Mem.read`, `Mem.write`, `blockExec`, `ite`){indentExpr e'}"

/-- The function `f` given by its specification on the arguments `argsE` in the memory `m` (the
module's table): its value, the memory after, and a proof of
`f.run argsE (mkMem m) = .ok (v, mkMem m')`. -/
partial def evalSpec (f argsE : Expr) (n : Expr) (m : MemParts) : M (Expr × MemParts × Expr) := do
  let runE := mkApp4 (mkConst ``Spec.run) n f argsE (mkMem m)
  let (pair, p) ← evalRes runE
  let pair ← whnfR pair
  let_expr Prod.mk _ _ v mT := pair
    | fail m!"a specification whose value is not a pair of a value and a memory{indentExpr pair}"
  return (← canonVal v, ← memParts mT, p)

/-- The transfer of the block `block` from the values `scope` and the memory `m`, and a proof of
`blockExec block scope m = .ok transfer`. -/
partial def evalBlock (T : Types) (block : Expr) (scope : Array Expr) (m : MemParts) :
    M (Expr × Expr) := do
  let block ← headCtor block
  let scopeE ← mkScope scope
  let mE := mkMem m
  let transferTy := mkAppN (mkConst ``Transfer) #[valTy, mkConst ``Mem, T.label, T.signature, T.results]
  match_expr block with
  | Block.letOp _ _ _ _ n arity op operands next =>
    let op ← headCtor op
    let args ← selectOf scope operands
    let argsE ← Eval.mkVectorLiteral valTy (mkNatLit args.size) args
    let valuesTy := mkApp2 (mkConst ``Vector [Level.zero]) valTy arity
    let hsel := eqRefl valuesTy (← mkAppM ``Values.select #[scopeE, operands]) argsE
    let opName := op.getAppFn.constName?.getD .anonymous
    let execLhs ← mkAppM ``Op.exec #[op, argsE, mE]
    let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) valTy (mkConst ``Mem)
    let resPair := mkApp (mkConst ``Res) pairTy
    let mkPair (v mE' : Expr) := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) valTy (mkConst ``Mem) v mE'
    let (v, m', h) ← match opName with
      | ``Op.pure =>
        let e := op.appArg!
        let envE := mkValList args
        let (v, pe) ← evalExpr envE args.toList e
        let listVal := mkApp (mkConst ``List [Level.zero]) valTy
        let henv := eqRefl listVal (← mkAppM ``Vector.toList #[argsE]) envE
        pure (v, m, ← app ``Op.exec_pure' #[(`n, op.appFn!.appArg!), (`e, e), (`args, argsE), (`env, envE),
          (`v, v), (`m, mE), (`henv, henv), (`h, pe)])
      | ``Op.load =>
        let some rv := args[0]? | fail m!"a load with no operand"
        let (v, pr) ← evalRead m rv
        unless rv.isAppOfArity ``Val.ref 1 do fail m!"a load through a value that is not a reference"
        let ha := refl (mkApp2 (mkConst ``Vector [Level.zero]) valTy (mkNatLit 1)) argsE
        pure (v, m, ← app ``Op.exec_load' #[(`args, argsE), (`r, rv.appArg!), (`m, mE), (`v, v),
          (`ha, ha), (`h, pr)])
      | ``Op.store =>
        let (some rv, some x) := (args[0]?, args[1]?) | fail m!"a store with fewer than two operands"
        let (m', pw) ← evalWrite m rv x
        let ha := refl (mkApp2 (mkConst ``Vector [Level.zero]) valTy (mkNatLit 2)) argsE
        pure (mkTuple #[], m', ← app ``Op.exec_store' #[(`args, argsE), (`r, rv.appArg!), (`m, mE),
          (`m', mkMem m'), (`v, x), (`ha, ha), (`h, pw)])
      | ``Op.alloc =>
        let some x := args[0]? | fail m!"an alloc with no operand"
        let m ← literalMem m
        unless m.tail.isNone && m.whole.isNone do
          fail m!"`alloc` in a memory with a symbolic tail is not handled"
        let r := mkRef { obj := mkNatLit m.objs.size, path := #[], window := none, writable := boolLit true }
        let m' := { m with objs := m.objs.push (mkSome x) }
        let rhs := mkApp2 (mkConst ``Res.ok) pairTy (mkPair r (mkMem m'))
        pure (r, m', mkApp2 (mkConst ``id [Level.zero])
          (mkApp3 (mkConst ``Eq [Level.one]) resPair execLhs rhs) (refl resPair rhs))
      | ``Op.free =>
        let some rv := args[0]? | fail m!"a free with no operand"
        let some r := ref? rv | fail m!"a free of a value that is not a literal reference{indentExpr rv}"
        let m ← literalMem m
        let (ov, _, _) ← objAt m r.obj
        unless boolLit? r.writable == some true && r.path.isEmpty && r.window.isNone do
          fail m!"a free through a reference that is not to a whole writable object (stuck)"
        let m' := { m with objs := m.objs.set! ov (mkApp (mkConst ``Option.none [Level.zero]) valTy) }
        let rhs := mkApp2 (mkConst ``Res.ok) pairTy (mkPair (mkTuple #[]) (mkMem m'))
        pure (mkTuple #[], m', mkApp2 (mkConst ``id [Level.zero])
          (mkApp3 (mkConst ``Eq [Level.one]) resPair execLhs rhs) (refl resPair rhs))
      | ``Op.spec =>
        let f := op.appArg!
        let (v, m', pf) ← evalSpec f argsE arity m
        let r := mkApp2 (mkConst ``Res.ok) pairTy (mkPair v (mkMem m'))
        pure (v, m', ← app ``Op.exec_spec' #[(`k, arity), (`f, f), (`args, argsE), (`m, mE),
          (`r, r), (`h, pf)])
      | _ => fail m!"not an operation{indentExpr op}"
    trace[uir_eval] "{op.getAppFn} ↦ {v}"
    let scope' := scope.push v
    let scopeE' ← mkScope scope'
    let valuesTy' := mkApp2 (mkConst ``Vector [Level.zero]) valTy (mkNatLit scope'.size)
    let hpush := eqRefl valuesTy' (← mkAppM ``Vector.push #[scopeE, v]) scopeE'
    let (t, hnext) ← evalBlock T next scope' m'
    let resT := mkApp (mkConst ``Res) transferTy
    let _ := resT
    let p ← app ``blockExec_letOp #[(`Label, T.label), (`signature, T.signature), (`results, T.results),
      (`n, n), (`arity, arity), (`op, op), (`operands, operands), (`next, next), (`scope, scopeE),
      (`m, mE), (`m', mkMem m'), (`args, argsE), (`v, v), (`scope', scopeE'),
      (`t, mkApp2 (mkConst ``Res.ok) transferTy t), (`hsel, hsel), (`h, h), (`hpush, hpush),
      (`hnext, hnext)]
    return (t, p)
  | Block.terminate _ _ _ _ n terminator =>
    let terminator ← headCtor terminator
    let evalLhs ← mkAppM ``Terminator.eval #[mkConst ``dialect, terminator, scopeE, mE]
    let (t, h) ← match_expr terminator with
      | Terminator.br _ _ _ _ edge =>
        let t := mkAppN (mkConst ``Transfer.jump) #[valTy, mkConst ``Mem, T.label, T.signature, T.results,
          ← edgeLoc T scope mE edge]
        pure (t, eqRefl transferTy evalLhs t)
      | Terminator.condBr _ _ _ _ condition onTrue onFalse =>
        let some k ← Eval.indexValue? condition | fail m!"a condition that is not literal{indentExpr condition}"
        let some cv := scope[k]? | fail m!"condition {k} is out of scope"
        let x ← edgeLoc T scope mE onTrue
        let y ← edgeLoc T scope mE onFalse
        let jump (l : Expr) := mkAppN (mkConst ``Transfer.jump) #[valTy, mkConst ``Mem, T.label, T.signature, T.results, l]
        let some (wc, cx) := word? cv | fail m!"a condition that is not a word{indentExpr cv}"
        let boolTy := mkConst ``Bool
        let (c, hc) ← if cx.isAppOfArity ``BitVec.ofBool 1 then
            pure (cx.appArg!, mkApp (mkConst ``Val.truth_ofBool) cx.appArg!)
          else match bvLit? cx with
            | some n => pure (boolLit (n != 0), refl boolTy (boolLit (n != 0)))
            | none =>
              let c ← mkAppM ``bne #[mkApp2 (mkConst ``BitVec.toNat) wc cx, mkNatLit 0]
              pure (c, refl boolTy c)
        match boolLit? c with
        | some b =>
          let t := jump (if b then x else y)
          pure (t, eqRefl transferTy evalLhs t)
        | none =>
          let t ← mkAppM ``ite #[← mkEq c (boolLit true), jump x, jump y]
          let locTy := mkAppN (mkConst ``Location) #[valTy, mkConst ``Mem, T.label, T.signature]
          let p ← app ``Uir.condBr_eval #[(`Label, T.label), (`signature, T.signature),
            (`results, T.results), (`n, n), (`condition, condition), (`onTrue, onTrue),
            (`onFalse, onFalse), (`scope, scopeE), (`m, mE), (`c, c), (`x, x), (`y, y), (`hc, hc),
            (`hx, refl locTy x), (`hy, refl locTy y)]
          pure (t, p)
      | Terminator.call _ _ _ _ callee cont =>
        let loc ← edgeLoc T scope mE callee
        let cont ← withDefault (whnf cont)
        let_expr Cont.mk _ _ _ _ size target kept arity guard := cont | fail m!"not a continuation{indentExpr cont}"
        unless (← whnfR guard).isAppOfArity ``Option.none 1 do fail m!"a call's guard is not handled"
        let keptVals ← selectOf scope kept
        let keptE ← Eval.mkVectorLiteral valTy (← normNat size) keptVals
        let target ← withDefault (whnf target)
        let frame := mkAppN (mkConst ``StackFrame.mk) #[valTy, T.label, T.signature, T.results, size,
          target, keptE, arity, mkApp (mkConst ``Option.none [Level.zero]) valTy]
        let t := mkAppN (mkConst ``Transfer.call) #[valTy, mkConst ``Mem, T.label, T.signature, T.results, loc, frame]
        pure (t, eqRefl transferTy evalLhs t)
      | Terminator.ret _ _ _ _ values tag =>
        unless (← whnfR tag).isAppOfArity ``Option.none 1 do fail m!"a return's tag is not handled"
        let vals ← selectOf scope values
        let valsE ← Eval.mkVectorLiteral valTy T.results vals
        let out := mkAppN (mkConst ``Output.mk) #[valTy, mkConst ``Mem, T.results, valsE,
          mkApp (mkConst ``Option.none [Level.zero]) valTy, mE]
        let t := mkAppN (mkConst ``Transfer.returned) #[valTy, mkConst ``Mem, T.label, T.signature, T.results, out]
        pure (t, eqRefl transferTy evalLhs t)
      | _ => fail m!"not a terminator{indentExpr terminator}"
    let p ← app ``blockExec_terminate #[(`Label, T.label), (`signature, T.signature),
      (`results, T.results), (`n, n), (`terminator, terminator), (`scope, scopeE), (`m, mE), (`t, t),
      (`h, h)]
    return (t, p)
  | _ => fail m!"not a block{indentExpr block}"

end

/-- What the evaluator did, for the report. -/
structure Stats where
  steps : Nat
  sides : Nat

/-- For `lhs = program.runBlock Uir.dialect ⟨label, args, mem⟩`: the transfer `t` of the block and
a proof of `lhs = t`. -/
def runBlock (lhs : Expr) (discharge : Expr → MetaM (Option Expr)) : MetaM (Expr × Expr × Stats) := do
  unless lhs.isAppOfArity ``Program.runBlock 9 do
    throwError "uir_eval: not a `Program.runBlock`{indentExpr lhs}"
  let args := lhs.getAppArgs
  let (labelTy, sig, results, program, loc) := (args[1]!, args[4]!, args[5]!, args[6]!, args[8]!)
  let loc ← whnfR loc
  unless loc.isAppOfArity ``Location.mk 7 do
    throwError "uir_eval: the location is not literal{indentExpr loc}"
  let (label, argsE, memE) := (loc.getArg! 4, loc.getArg! 5, loc.getArg! 6)
  -- the arguments as literals: a layout's field (`core.args lab p`, outside `uir_refine`, which
  -- reads it first) unfolded at its head
  let argVals ← match ← Eval.vectorElements? argsE with
    | some vs => pure vs
    | none =>
      match ← Eval.vectorElements? (← headUntil [``Vector.mk] argsE) with
      | some vs => pure vs
      | none => throwError "uir_eval: the arguments are not a literal vector{indentExpr argsE}"
  let scope ← argVals.mapM canonVal
  -- the memory as it is given: unfolded where an operation needs its objects (`literalMem`)
  let m ← memParts memE
  let block ← mkAppM ``Program.blocks #[program, label]
  let T : Types := { label := labelTy, signature := sig, results }
  let ((t, p), s) ← ((evalBlock T block scope m).run { discharge }).run {}
  let transferTy := mkAppN (mkConst ``Transfer) #[valTy, mkConst ``Mem, labelTy, sig, results]
  let (h, _) ← ((app ``runBlock_of_blockExec #[(`Label, labelTy), (`signature, sig), (`results, results),
    (`program, program), (`location, loc), (`transfer, t), (`h, p)]).run { discharge }).run {}
  let proof := mkApp2 (mkConst ``id [Level.zero]) (mkApp3 (mkConst ``Eq [Level.one]) transferTy lhs t) h
  return (t, proof, { steps := s.steps, sides := s.sides })

end X86Proofs.UirEval
